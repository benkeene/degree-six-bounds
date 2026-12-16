module

public import DegreeSix.Faces

@[expose] public section

open Finset
namespace DegreeSix

theorem pairs {W : Spectrum} (h : Sensitive W) (hb : Signs W) :
    (total W 2 = 3040 ∧ ∀ t : Point, t.card = 2 → value W t = -32) ∨
    3056 ≤ total W 2 := by
  have hh : ∀ s ∈ layer 2, link W s = 16 ∨ 16 + 16 ≤ link W s := fun s hs => by
    have := pair_eq h s (in_layer.mp hs)
    have := hb s
    omega
  rcases gap (i := 2) _ _ _ hh (by decide) with e|e
  · left
    constructor
    · unfold total mass
      rw [sum_eq_card_nsmul e,size]
      norm_num [Nat.choose]
    · intro t ht
      linarith [pair_eq h t ht,e t (in_layer.mpr ht)]
  · right
    norm_num [Nat.choose] at e
    exact e

theorem rigid {W : Spectrum} (hs : Short W) (h : Sensitive W) (hb : Signs W) :
    Cost W ≤ 12 ∧ 0 ≤ mass W 0 ∧ total W 2 = 3040 ∧
    (∀ t : Point, t.card = 2 → value W t = -32) ∧
    (∀ t : Point, t.card = 1 ∨ t.card = 3 ∨ t.card = 5 → W t = 0) := by
  have hp := parseval hb
  have h0 : total W 0 = 32 := (zero_eq W).trans h.1
  have h1 := first h
  have p := pairs h hb
  have hb' : Signs (rev W) := fun t => by rw [reflected]; exact hb _
  have hr := hb' ∅
  rw [← zero_eq] at hr
  have ht : 2 * total (rev W) 1 ≤ 640 + 20 * total (rev W) 0 := by
    unfold total mass
    have he := sum_le_sum (s := layer 1) (f := fun s => 2 * link (rev W) s)
      (g := fun _ => 32 + value (rev W) ∅) fun s hm => by
        have := single (rev W) s (in_layer.mp hm)
        have := hb' s
        omega
    rw [← mul_sum,sum_const,size,nsmul_eq_mul,← zero_eq] at he
    norm_num [Nat.choose] at he
    unfold total mass at he
    linarith
  have ht' : total (rev W) 1 = 640 ∨ total (rev W) 1 ≤ 608 := by
    have hh : ∀ s ∈ layer 1, -link (rev W) s = -32 ∨ -32 + 32 ≤ -link (rev W) s := fun s hm => by
      have := single (rev W) s (in_layer.mp hm)
      have := hb' s
      rw [zero_eq] at hr
      omega
    rcases gap (i := 1) (fun s => -link (rev W) s) _ _ hh (by decide) with e|e
    · left
      unfold total mass
      rw [sum_eq_card_nsmul (b := (32:ℤ)) (fun s hm => by linarith [e s hm]),size]
      norm_num [Nat.choose]
    · right
      unfold mass at e
      rw [sum_neg_distrib] at e
      norm_num [Nat.choose] at e
      unfold total mass
      omega
  obtain ⟨r0,r1,h2⟩ := dual hs hp h0 h1 (by omega) hr ht ht'
  have h' : Sensitive (rev W) := by
    rw [zero_eq] at r0
    refine ⟨r0, fun s hm => ?_⟩
    have le : ∀ s ∈ layer 1, link (rev W) s ≤ 32 := fun s hs' => by
      have := single (rev W) s (in_layer.mp hs')
      have := hb' s
      omega
    have eq : ∑ s ∈ layer 1, link (rev W) s = ∑ _s ∈ layer 1, (32:ℤ) := by
      unfold total mass at r1
      rw [r1,sum_const,size]
      norm_num [Nat.choose]
    have := (sum_eq_sum_iff_of_le le).mp eq s (in_layer.mpr hm)
    linarith [single (rev W) s hm]
  have r2 := pairs h' hb'
  obtain ⟨hc,ho,ha⟩ := costs hs hp h0 h1 h2 r0 r1 (by omega)
  exact ⟨hc,ha,h2,(p.resolve_right (by omega)).2,even_of_small hs hb ho⟩

def edge (W : Spectrum) (s : Point) : ℤ := if value W s = 32 then 1 else 0
def edges (W : Spectrum) (t : Point) := ∑ s ∈ powersetCard 3 t, edge W s

theorem counts {W : Spectrum} (hb : Signs W) (t : Point) :
    face W t 3 = 64 * edges W t - 32 * (t.card.choose 3 : ℤ) := by
  have e : ∀ s, value W s = 64 * edge W s - 32 := fun s => by
    unfold edge
    rcases hb s with h|h <;> simp [h]
  unfold face edges
  simp only [e,sum_sub_distrib,mul_sum,sum_const,card_powersetCard,nsmul_eq_mul,show ∀ z : ℤ, z * 32 = 32 * z from fun z => mul_comm _ _]

theorem triple {W : Spectrum} (hb : Signs W) (h : Sensitive W)
    (ht : ∀ t : Point, t.card = 2 → value W t = -32)
    (t : Point) (he : t.card = 3) : link W t = 8 - 8 * edge W t := by
  have hh := transform W t
  have e := top W t
  rw [he] at hh e
  norm_num [sum_range_succ,e,show face W t 0 = 32 by simp [face,h.1],
    face_eq (t := t) h.2,face_eq (t := t) ht,he,Nat.choose] at hh
  unfold edge
  split <;> have := hb t <;> omega

theorem four {W : Spectrum} (hb : Signs W) (h : Sensitive W)
    (ht : ∀ t : Point, t.card = 2 → value W t = -32)
    (t : Point) (he : t.card = 4) : link W t ≤ 8 - 4 * edges W t := by
  have hh := transform W t
  have e := top W t
  rw [he] at hh e
  norm_num [sum_range_succ,e,show face W t 0 = 32 by simp [face,h.1],
    face_eq (t := t) h.2,face_eq (t := t) ht,counts hb t,he,Nat.choose] at hh
  have := hb t
  omega

end DegreeSix
