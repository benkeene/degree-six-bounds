module

public import DegreeSix.Structure

@[expose] public section

open Finset
namespace DegreeSix

def deficit (W : Spectrum) (s : Point) := max 0 (edges W s - 2)
def penalty (W : Spectrum) (s : Point) :=
  if s.card = 6 then W s ^ 2 - W s else 0

theorem dense {W : Spectrum} (hs : Short W) (h : Sensitive W) (hb : Signs W) :
    408 ≤ mass (edge W) 3 := by
  obtain ⟨_,ha,h2,ht,ho⟩ := rigid hs h hb
  have e (i) (hi : i = 1 ∨ i = 3 ∨ i = 5) : mass W i = 0 := by
    exact sum_eq_zero fun s hm => ho s (by rw [in_layer.mp hm]; exact hi)
  have h0 := (zero_eq W).trans h.1
  have h1 := first h
  have h3 : total W 3 = 9120 - 8 * mass (edge W) 3 := by
    unfold total mass
    rw [sum_congr rfl (fun s hm => triple hb h ht s (in_layer.mp hm)),sum_sub_distrib,
      sum_const,size,← mul_sum]
    norm_num [Nat.choose]
  rw [moment hs 0] at h0
  rw [moment hs 1] at h1
  rw [moment hs 2] at h2
  rw [moment hs 3] at h3
  norm_num [Nat.choose,e 1 (by decide),e 3 (by decide),e 5 (by decide)] at h0 h1 h2 h3
  linarith

theorem local_bound {W : Spectrum} (hs : Short W) (h : Sensitive W) (hb : Signs W)
    {t : Point} (hm : t ∈ layer 4) :
    6 * deficit W t ≤ W t ^ 2 + W t + link (penalty W) t := by
  obtain ⟨_,_,_,ht,ho⟩ := rigid hs h hb
  have he := in_layer.mp hm
  have hn : 0 ≤ link (penalty W) t := by
    refine sum_nonneg fun s _ => ?_
    unfold penalty
    have := sq_abs (W s)
    split_ifs <;> omega
  have hz : 0 ≤ W t ^ 2 + W t := by have := sq_abs (W t); omega
  have hw : -2 * link W t ≤ -2 * W t + link (penalty W) t := by
    have ht' : ∑ s : Point, (if s = t then -2 * W s else 0) = -2 * W t := by simp
    unfold link
    rw [mul_sum, ← ht', ← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    unfold penalty
    have := sq_abs (W s)
    by_cases heq : s = t
    · subst s; simp [he]
    rw [ite_eq_right heq]
    by_cases hsub : t ⊆ s
    · have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,Ne.symm heq⟩)
      rw [ite_eq_left hsub,ite_eq_left hsub]
      rcases lt_trichotomy s.card 6 with a|a|a
      · simp [ho s (by omega)]
      · rw [ite_eq_left a]; omega
      · simp [hs s a]
    · simp [hsub]
  have hx : -2 * W t ≤ W t ^ 2 + W t + 2 := by
    rcases le_or_gt (W t) (-2) with h'|h' <;> nlinarith
  have hf := four hb h ht t he
  unfold deficit
  omega

theorem sparse {W : Spectrum} (hs : Short W) (h : Sensitive W) (hb : Signs W) :
    mass (deficit W) 4 ≤ 30 := by
  have he : total (penalty W) 4 = 15 * (energy W 6 - mass W 6) := by
    rw [incidence,energy,layer_sum,layer_sum,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    unfold penalty
    split <;> simp_all [Nat.choose]
  have hc := (rigid hs h hb).1
  have hsum : 6 * mass (deficit W) 4 ≤ energy W 4 + mass W 4 + total (penalty W) 4 := by
    unfold energy total mass
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun _ hm => local_bound hs h hb hm
  unfold Cost at hc
  have b1 := energy_bound W 1
  have b2 := energy_bound W 2
  have b3 := energy_bound W 3
  have b4 := energy_bound W 4
  have b5 := energy_bound W 5
  omega

end DegreeSix
