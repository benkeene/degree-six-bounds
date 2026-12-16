module

public import DegreeSix.Squares
public import Mathlib.Basic.Real.Basic

@[expose] public section

open Finset
namespace DegreeSix

/-- Identify a bit vector with the set of coordinates that are 1.
The monomial indexed by s evaluates to 1 exactly when s ⊆ t. -/
def DegreeAtMostSix (f : Point → Bool) : Prop :=
  ∃ c : Point → ℝ, (∀ s, 6 < s.card → c s = 0) ∧
    ∀ t : Point, (bit (f t) : ℝ) = ∑ s ∈ t.powerset, c s

theorem integral {f : Point → Bool} (h : DegreeAtMostSix f) :
    ∃ c : Spectrum, Short c ∧ ∀ t : Point, (bit (f t) : ℤ) = ∑ s ∈ t.powerset, c s := by
  obtain ⟨a,ha,hf⟩ := h
  have hi (t : Point) : ∃ z : ℤ, (z : ℝ) = a t := by
    induction hn : t.card using Nat.strong_induction_on generalizing t with
    | _ n ih =>
      have sub (s : Point) (hs : s ∈ t.powerset.erase t) : ∃ z : ℤ, (z : ℝ) = a s := by
        obtain ⟨hne,hsub⟩ := mem_erase.mp hs
        have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hsub,hne⟩)
        exact ih s.card (by omega) s rfl
      have all (s : Point) : ∃ z : ℤ, s ∈ t.powerset.erase t → (z : ℝ) = a s := by
        by_cases h' : s ∈ t.powerset.erase t
        · exact ⟨_,fun _ => (sub s h').choose_spec⟩
        exact ⟨0, fun h'' => (h' h'').elim⟩
      let b := fun s => (all s).choose
      refine ⟨(bit (f t) : ℤ) - ∑ s ∈ t.powerset.erase t, b s,?_⟩
      rw [Int.cast_sub,Int.cast_natCast,hf,Int.cast_sum,
        sum_congr rfl (fun s hs => (all s).choose_spec hs),
        sum_erase_eq_sub (mem_powerset.mpr (Subset.refl t))]
      ring
  let c := fun s => (hi s).choose
  have e (s) : (c s : ℝ) = a s := (hi s).choose_spec
  refine ⟨c,fun s hs => ?_,fun t => ?_⟩
  · apply Int.cast_injective (α := ℝ)
    rw [e,ha s hs,Int.cast_zero]
  · apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_sum,e,Int.cast_natCast,hf]

theorem character_face (s t : Point) :
    (∑ u ∈ s.powerset, (-1:ℤ)^u.card * chi u t) =
      if s ⊆ t then 2^s.card else 0 := by
  let e (i : V) : ℤ := if i ∈ t then 1 else -1
  have he (u : Point) : (-1 : ℤ)^u.card * chi u t = ∏ i ∈ u, e i := by
    have hsym : chi u t = chi t u := by simp [chi,inter_comm]
    rw [hsym,← prod_const]
    unfold chi
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by unfold e; split <;> norm_num
  simp only [he]
  have eq := prod_add e (fun _ => (1:ℤ)) s
  simp only [prod_const_one,mul_one] at eq
  rw [← eq]
  split
  · rename_i h
    rw [prod_congr (s₂ := s) (g := fun _ => (2:ℤ)) rfl (fun i hi => by simp [e,h hi])]
    simp
  · rename_i h
    obtain ⟨i,hi,hn⟩ := not_subset.mp h
    exact prod_eq_zero hi (by simp [e,hn])

def walsh (c : Spectrum) (u : Point) : ℤ :=
  (if u = ∅ then 32 else 0) -
    ∑ s : Point, if u ⊆ s then c s * 2^(6-s.card) * (-1)^u.card else 0

theorem walsh_short {c : Spectrum} (h : Short c) : Short (walsh c) := by
  intro u hu
  have hn : u ≠ ∅ := by intro he; simp [he] at hu
  unfold walsh
  rw [ite_eq_right hn, sum_eq_zero]
  · rfl
  intro s _
  split
  · rename_i hsub
    have := card_le_card hsub
    rw [h s (by omega)]; ring
  · rfl

theorem walsh_value {c : Spectrum} (h : Short c) (t : Point) :
    value (walsh c) t = 32 - 64 * ∑ s ∈ t.powerset, c s := by
  unfold value walsh
  simp only [sub_mul,sum_sub_distrib,sum_mul,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  have e : chi ∅ t = 1 := by simp [chi]
  rw [e,mul_one,sum_comm]
  congr 1
  have ht : t.powerset = univ.filter (fun s : Point => s ⊆ t) := by ext; simp
  rw [ht,sum_filter,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have hs : s.powerset = univ.filter (fun u : Point => u ⊆ s) := by ext; simp
  simp only [← sum_filter,← hs,mul_assoc,← mul_sum,character_face]
  split
  · by_cases hl : 6 < s.card
    · rw [h s hl];ring
    · rw [← pow_add, Nat.sub_add_cancel (by omega : s.card ≤ 6)]
      ring
  · ring

theorem obstruction (hc : ∀ m < 2^20, good m) (f : Point → Bool) (hf : DegreeAtMostSix f)
    (h0 : f ∅ = false) (h1 : ∀ i, f {i} = true) : False := by
  obtain ⟨c,hs,he⟩ := integral hf
  have hv (t : Point) : value (walsh c) t = 32 - 64 * (bit (f t) : ℤ) := by
    rw [walsh_value hs,← he]
  refine no_spectrum hc _ (walsh_short hs) ⟨by simp [hv,h0,bit],?_⟩ ?_
  · intro t ht
    obtain ⟨i,rfl⟩ := card_eq_one.mp ht
    norm_num [hv,h1,bit]
  · intro t
    cases e : f t <;> norm_num [hv,e,bit]
end DegreeSix
