module

public import DegreeSix.Average

@[expose] public section

open Finset
namespace DegreeSix

abbrev Tail := Fin 16
def tailV (x : Tail) : V := ⟨x.val+4,by omega⟩
def config (x y : Tail) (i : Six) : V :=
  if i = 4 then tailV x else if i = 5 then tailV y else start i

theorem injConfig (x y : Tail) (h : y ≠ x) : Function.Injective (config x y) := by
  intro i j he
  have := congrArg (@Fin.val 20) he
  unfold config tailV start at this
  have hh (z : Six) : z = 4 ↔ z.val = 4 := Fin.ext_iff
  have hh2 (z : Six) : z = 5 ↔ z.val = 5 := Fin.ext_iff
  simp only [hh,hh2] at this
  apply Fin.ext
  have hxy : y.val ≠ x.val := fun he => h (Fin.ext he)
  split_ifs at this <;> simp only at this <;> omega

def evalRow (row : Row) (G : Graph Six) (x : Six) : ℤ :=
  tab row (root G 0 1 2 3) (linkCode G 0 1 2 3 x)

def term (row : Row) (G : Graph Six) : ℤ := kernel (evalRow row G 4) (evalRow row G 5)

def tailValue (W : Spectrum) (row : Row) (p : Orders) (x : Tail) : ℤ :=
  tab row (root (triples W) (p 0) (p 1) (p 2) (p 3))
    (linkCode (triples W) (p 0) (p 1) (p 2) (p 3) (p (tailV x)))

theorem symmetry (W : Spectrum) (row : Row) (x y : Tail) (hne : y ≠ x) :
    (∑ p : Orders, kernel (tailValue W row p x) (tailValue W row p y)) =
    agg W (term row) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair start (config x y) injstart (injConfig x y hne)
  unfold agg
  rw [← reindex σ (fun p => term row (look W p))]
  refine sum_congr rfl fun p _ => ?_
  have e : (p * σ : Orders) ∘ start = p ∘ config x y := funext fun i => by simp [hσ]
  unfold look
  rw [e]
  rfl

theorem square (f : Tail → ℤ) :
    (∑ x, ∑ y ∈ univ.erase x, kernel (f x) (f y)) = 15 * (∑ x, f x)^2 := by
  have e (x : Tail) : ∑ y ∈ univ.erase x, kernel (f x) (f y) = 15 * f x * ∑ y, f y := by
    rw [sum_erase_eq_sub (mem_univ x)]
    simp only [kernel,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
    norm_num
    ring
  simp only [e,← sum_mul,← mul_sum]
  ring

theorem agg_nonneg (W : Spectrum) (row : Row) : 0 ≤ agg W (term row) := by
  have h : (∑ x : Tail, ∑ y ∈ univ.erase x, ∑ p : Orders,
      kernel (tailValue W row p x) (tailValue W row p y)) = 240 * agg W (term row) := by
    have e (x : Tail) : (∑ y ∈ univ.erase x, ∑ p : Orders,
        kernel (tailValue W row p x) (tailValue W row p y)) = 15 * agg W (term row) := by
      rw [sum_eq_card_nsmul (b := agg W (term row)) (fun y hy =>
        symmetry W row x y (mem_erase.mp hy).1)]
      simp [card_erase_of_mem]
    simp only [e,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    ring
  conv_lhs at h =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm] at h
  have nn := sum_nonneg (s := (univ : Finset Orders)) (f := fun p =>
      ∑ x : Tail, ∑ y ∈ univ.erase x, kernel (tailValue W row p x) (tailValue W row p y))
      (fun p _ => by rw [square]; exact mul_nonneg (by decide) (sq_nonneg _))
  omega

def combination (rows : List Row) (G : Graph Six) : ℤ :=
  (rows.map (fun row => (row.w : ℤ) * term row G)).sum

theorem combo_nonneg (W : Spectrum) (rows : List Row) : 0 ≤ agg W (combination rows) := by
  induction rows with
  | nil => simp [agg, combination]
  | cons r rs ih =>
    have h : agg W (combination (r :: rs)) =
        (r.w : ℤ) * agg W (term r) + agg W (combination rs) := by
      simp only [agg,combination,List.map_cons,List.sum_cons,sum_add_distrib,mul_sum]
    rw [h]
    exact add_nonneg (mul_nonneg (by omega) (agg_nonneg W r)) ih

theorem flag_bound (hc : ∀ m < 2^20, good m) (W : Spectrum)
    (hd : 408 ≤ mass (edge W) 3) (hl : mass (deficit W) 4 ≤ 30) : False := by
  have e : agg W score = 48450000 * agg W bad4 +
      24304 * (408 * N - 1140 * agg W one) - 720 * agg W (combination cert) := by
    have eq (G : Graph Six) : score G = 48450000 * bad4 G +
        24304 * (408 - 1140 * one G) - 720 * combination cert G := rfl
    simp only [agg,eq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,N]
    ring
  have hN : 0 ≤ N := Int.natCast_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left hd hN
  have h₂ := mul_le_mul_of_nonneg_left hl hN
  rw [← sample_edges] at h₁
  rw [← sample_bad] at h₂
  have hp := positive hc W
  rw [e] at hp
  linarith only [h₁,h₂,hp,combo_nonneg W cert]

theorem no_spectrum (hc : ∀ m < 2^20, good m) (W : Spectrum)
    (hs : Short W) (h : Sensitive W) (hb : Signs W) : False :=
  flag_bound hc W (dense hs h hb) (sparse hs h hb)
end DegreeSix
