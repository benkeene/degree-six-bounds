module

public import DegreeSix.Rigidity

@[expose] public section

open Finset
namespace DegreeSix

def chi (s t : Point) : ℤ := ∏ i ∈ t, if i ∈ s then (-1 : ℤ) else 1
def value (W : Spectrum) (t : Point) := ∑ s, W s * chi s t

theorem chars (s t : Point) : chi s t = 1 ∨ chi s t = -1 := by
  unfold chi
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi]
    split <;> rcases ih with a|a <;> simp [a]

theorem orth (s u : Point) :
    (∑ t : Point, chi s t * chi u t) = if s = u then 1048576 else 0 := by
  let e (i : Fin 20) := (if i ∈ s then (-1 : ℤ) else 1) * (if i ∈ u then (-1 : ℤ) else 1)
  have h : (∑ t : Point, chi s t * chi u t) = ∏ i, (e i + 1) := by
    rw [prod_add e (fun _ => 1)]
    simp only [chi,e,prod_mul_distrib,powerset_univ,prod_const_one,mul_one]
  rw [h]
  split
  · subst u
    have he : ∀ i, e i + 1 = 2 := fun i => by unfold e; split <;> norm_num
    simp [he]
  · rename_i hne
    obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ u) := by
      by_contra! hh
      exact hne (Finset.ext hh)
    apply prod_eq_zero (mem_univ i)
    unfold e
    split_ifs <;> norm_num
    all_goals tauto

theorem recover (W : Spectrum) (s : Point) :
    (∑ t, value W t * chi s t) = 1048576 * W s := by
  simp only [value, sum_mul, mul_assoc]
  rw [sum_comm]
  simp [← mul_sum, orth, mul_ite, mul_comm]

theorem parseval {W : Spectrum} (h : ∀ t, value W t = 32 ∨ value W t = -32) :
    ∑ s, W s ^ 2 = 1024 := by
  have he : (∑ t, value W t * value W t) = 1048576 * (∑ s, W s ^ 2) := by
    calc
      _ = ∑ t, ∑ s, W s * (value W t * chi s t) := by
        refine sum_congr rfl fun t _ => ?_
        conv => lhs; rhs; unfold value
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [sum_comm]; simp only [← mul_sum, recover, sq]; ring_nf; rw [sum_mul]
  have hh : ∀ t, value W t * value W t = 1024 := fun t => by
    rcases h t with a|a <;> rw [a] <;> norm_num
  simp only [hh,sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul] at he
  norm_num at he
  linarith

theorem reflected (W : Spectrum) (t : Point) : value (rev W) t = value W (univ \ t) := by
  refine sum_congr rfl fun s _ => ?_
  have h : chi s univ = (-1 : ℤ)^s.card := by
    simp [chi]
  have h₂ : chi s (univ \ t) * chi s t = chi s univ := prod_sdiff (subset_univ t)
  unfold rev
  rw [← h,← h₂]
  rcases chars s t with he|he <;> rw [he] <;> ring

theorem even_of_small {W : Spectrum} (hs : Short W)
    (hb : ∀ t, value W t = 32 ∨ value W t = -32)
    (hodd : energy W 1 + energy W 3 + energy W 5 ≤ 12) :
    ∀ s : Point, s.card = 1 ∨ s.card = 3 ∨ s.card = 5 → W s = 0 := by
  have aux (t : Point) :
      value W t - value (rev W) t ≤ 24 := by
    let g : Spectrum := fun s => W s * chi s t - rev W s * chi s t
    have hg : Short g := fun s h => by simp [g, rev, hs s h]
    have bd (i : ℕ) (hi : i = 1 ∨ i = 3 ∨ i = 5) : mass g i ≤ 2 * energy W i := by
      unfold energy mass
      rw [mul_sum]
      refine sum_le_sum fun s hm => ?_
      have a := in_layer.mp hm
      have b := sq_abs (W s)
      simp only [g, rev, a]
      rcases hi with rfl|rfl|rfl <;> rcases chars s t with h|h <;> rw [h] <;> norm_num <;> linarith
    have z (i : ℕ) (hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6) : mass g i = 0 := by
      refine sum_eq_zero fun s hm => ?_
      simp only [g,rev,in_layer.mp hm]
      rcases hi with rfl|rfl|rfl|rfl <;> norm_num
    unfold value
    rw [← sum_sub_distrib]
    change ∑ s, g s ≤ 24
    rw [split_sum hg,z 0 (by decide),z 2 (by decide),z 4 (by decide),z 6 (by decide)]
    linarith [bd 1 (by decide),bd 3 (by decide),bd 5 (by decide)]
  have he : value W = value (rev W) := by
    funext t
    have ha := aux t
    have hc := aux (univ \ t)
    rw [reflected,Finset.sdiff_sdiff_eq_self (subset_univ t)] at hc
    rw [reflected] at ha ⊢
    have := hb t
    have := hb (univ \ t)
    omega
  intro s h
  have hh := recover W s
  rw [he,recover,rev] at hh
  rcases h with h|h|h <;> rw [h] at hh <;> norm_num at hh <;> omega

end DegreeSix
