module

public import DegreeSix.Cube
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

open Finset
namespace DegreeSix

def face (W : Spectrum) (t : Point) (k : ℕ) := ∑ u ∈ powersetCard k t, value W u

theorem transform (W : Spectrum) (t : Point) :
    (∑ j ∈ range (t.card+1), (-1:ℤ)^j * face W t j) = 2^t.card * link W t := by
  have aux (s : Point) :
      (∑ u ∈ t.powerset, (-1 : ℤ)^u.card * chi s u) = if t ⊆ s then 2^t.card else 0 := by
    let e := fun i => if i ∈ s then (1 : ℤ) else -1
    have key (u : Point) : (-1 : ℤ)^u.card * chi s u = ∏ i ∈ u, e i := by
      rw [← prod_const]
      unfold chi
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by unfold e; split <;> norm_num
    simp only [key]
    have eq := prod_add e (fun _ => (1:ℤ)) t
    simp only [prod_const_one,mul_one] at eq
    rw [← eq]
    split
    · rename_i h
      rw [prod_congr (s₂ := t) (g := fun _ => (2:ℤ)) rfl (fun i hi => by simp [e,h hi])]
      simp
    · rename_i h
      obtain ⟨i,hi,hn⟩ := not_subset.mp h
      exact prod_eq_zero hi (by simp [e,hn])
  calc
    _ = ∑ u ∈ t.powerset, (-1:ℤ)^u.card * value W u := by
      rw [sum_powerset]
      refine sum_congr rfl fun j _ => ?_
      rw [face,mul_sum]
      exact sum_congr rfl fun u hu => by simp only [(mem_powersetCard.mp hu).2]
    _ = ∑ s : Point, W s * (∑ u ∈ t.powerset, (-1 : ℤ)^u.card * chi s u) := by
      simp only [value,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [aux,link,mul_sum]
      exact sum_congr rfl fun s _ => by split <;> ring

theorem face_eq {W : Spectrum} {t : Point} {k : ℕ} {v : ℤ}
    (h : ∀ s : Point, s.card = k → value W s = v) :
    face W t k = (t.card.choose k : ℤ)*v := by
  unfold face
  rw [sum_eq_card_nsmul (b := v) (fun u hu => h u (mem_powersetCard.mp hu).2)]
  simp [card_powersetCard]

theorem top (W : Spectrum) (t : Point) : face W t t.card = value W t := by
  simp [face]

def Signs (W : Spectrum) := ∀ t, value W t = 32 ∨ value W t = -32
def Sensitive (W : Spectrum) := value W ∅ = 32 ∧ ∀ t : Point, t.card = 1 → value W t = -32

theorem zero_eq (W : Spectrum) : total W 0 = value W ∅ := by
  simp [total,mass_zero,link,value,chi]

theorem single (W : Spectrum) (t : Point) (ht : t.card = 1) :
    2 * link W t = value W ∅ - value W t := by
  have h := transform W t
  have e := top W t
  rw [ht] at h e
  norm_num [sum_range_succ,e,show face W t 0 = value W ∅ by simp [face]] at h
  linarith

theorem first {W : Spectrum} (h : Sensitive W) : total W 1 = 640 := by
  unfold total mass
  rw [sum_eq_card_nsmul (b := (32:ℤ)) (fun u hu => by
    have e := in_layer.mp hu
    linarith [single W u e,h.1,h.2 u e]),size]
  norm_num [Nat.choose]

theorem pair_eq {W : Spectrum} (h : Sensitive W) (u : Point) (hu : u.card = 2) :
    4 * link W u = 96 + value W u := by
  have ht := transform W u
  have e := top W u
  rw [hu] at ht e
  norm_num [sum_range_succ,e,show face W u 0 = 32 by simp [face,h.1],face_eq (t := u) h.2,hu,Nat.choose] at ht
  linarith

theorem gap {i : ℕ} (g : Spectrum) (lo step : ℤ)
    (h : ∀ s ∈ layer i, g s = lo ∨ lo + step ≤ g s) (hp : 0 ≤ step) :
    (∀ s ∈ layer i, g s = lo) ∨ (Nat.choose 20 i : ℤ)*lo + step ≤ mass g i := by
  by_cases ha : ∀ s ∈ layer i, g s = lo
  · exact .inl ha
  push Not at ha
  obtain ⟨s,hs,hne⟩ := ha
  right
  have e : (∑ _x ∈ layer i, lo) = (Nat.choose 20 i : ℤ)*lo := by simp [size]
  rw [← e,mass,← add_sum_erase _ _ hs,← add_sum_erase _ g hs]
  have hle : ∑ _x ∈ (layer i).erase s, lo ≤ ∑ x ∈ (layer i).erase s, g x :=
    sum_le_sum fun x hx => by have := h x (mem_erase.mp hx).2; omega
  have := h s hs
  omega

end DegreeSix
