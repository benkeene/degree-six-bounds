module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

open Finset
namespace DegreeSix

abbrev Point := Finset (Fin 20)
abbrev Spectrum := Point → ℤ
def layer (i : ℕ) : Finset Point := powersetCard i univ
def mass (W : Spectrum) (i : ℕ) := ∑ s ∈ layer i, W s
def link (W : Spectrum) (t : Point) := ∑ s : Point, if t ⊆ s then W s else 0
def total (W : Spectrum) (i : ℕ) := mass (link W) i
def rev (W : Spectrum) : Spectrum := fun s => (-1)^s.card * W s

theorem in_layer {s : Point} {i : ℕ} : s ∈ layer i ↔ s.card = i := by
  simp [layer]

theorem size (i : ℕ) : (layer i).card = Nat.choose 20 i := by
  simp [layer]

theorem layer_sum (g : Spectrum) (i : ℕ) :
    mass g i = ∑ s : Point, if s.card = i then g s else 0 := by
  rw [← sum_filter]
  have h : layer i = univ.filter (fun s : Point => s.card = i) := by
    ext; simp [in_layer]
  rw [mass,h]

theorem incidence (W : Spectrum) (i : ℕ) :
    total W i = ∑ s : Point, (s.card.choose i : ℤ) * W s := by
  unfold total mass link
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter]
  have he : (layer i).filter (fun t => t ⊆ s) = powersetCard i s := by
    ext; simp [in_layer, and_comm]
  simp [he,card_powersetCard]

def Short (W : Spectrum) : Prop := ∀ s : Point, 6 < s.card → W s = 0
def energy (W : Spectrum) (i : ℕ) := mass (fun s => W s ^ 2) i

theorem split_sum {W : Spectrum} (hs : Short W) :
    ∑ s, W s = mass W 0 + mass W 1 + mass W 2 + mass W 3 + mass W 4 +
      mass W 5 + mass W 6 := by
  simp only [layer_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : 6 < s.card
  · simp [hs s h]
  have : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨
    s.card = 4 ∨ s.card = 5 ∨ s.card = 6 := by omega
  rcases this with h|h|h|h|h|h|h <;> simp [h]

theorem expand {W : Spectrum} (hs : Short W) (f : ℕ → ℤ) :
    (∑ s : Point, f s.card * W s) = f 0 * mass W 0 + f 1 * mass W 1 + f 2 * mass W 2 +
       f 3 * mass W 3 + f 4 * mass W 4 + f 5 * mass W 5 + f 6 * mass W 6 := by
  have h : Short (fun s => f s.card * W s) := fun s h => by simp [hs s h]
  have e (i) : mass (fun s => f s.card * W s) i = f i * mass W i := by
    unfold mass
    rw [mul_sum]
    exact sum_congr rfl fun s hm => by simp only [in_layer.mp hm]
  rw [split_sum h]
  simp only [e]

theorem moment {W : Spectrum} (hs : Short W) (i : ℕ) :
    total W i = (Nat.choose 0 i : ℤ) * mass W 0 + (Nat.choose 1 i : ℤ) * mass W 1 +
    (Nat.choose 2 i : ℤ) * mass W 2 + (Nat.choose 3 i : ℤ) * mass W 3 +
    (Nat.choose 4 i : ℤ) * mass W 4 + (Nat.choose 5 i : ℤ) * mass W 5 +
    (Nat.choose 6 i : ℤ) * mass W 6 := by
  rw [incidence]
  exact expand hs (fun j => j.choose i)

theorem reversed {W : Spectrum} (hs : Short W) (i : ℕ) :
    total (rev W) i = (Nat.choose 0 i : ℤ) * mass W 0 - (Nat.choose 1 i : ℤ) * mass W 1 +
    (Nat.choose 2 i : ℤ) * mass W 2 - (Nat.choose 3 i : ℤ) * mass W 3 +
    (Nat.choose 4 i : ℤ) * mass W 4 - (Nat.choose 5 i : ℤ) * mass W 5 +
    (Nat.choose 6 i : ℤ) * mass W 6 := by
  have hr : Short (rev W) := fun s h => by simp [rev, hs s h]
  have e (j) : mass (rev W) j = (-1)^j * mass W j := by
    unfold mass rev
    rw [mul_sum]
    exact sum_congr rfl fun s hm => by simp only [in_layer.mp hm]
  rw [moment hr]
  simp only [e]
  ring

theorem mass_zero (W : Spectrum) : mass W 0 = W ∅ := by simp [mass,layer]

theorem sq_abs (z : ℤ) : z ≤ z^2 ∧ -z ≤ z^2 := by
  rcases le_or_gt z 0 with h|h
  · by_cases h0 : z = 0
    · simp [h0]
    constructor <;> nlinarith
  constructor <;> nlinarith

theorem energy_bound (W : Spectrum) (i : ℕ) :
    mass W i ≤ energy W i ∧ -mass W i ≤ energy W i := by
  unfold energy mass
  rw [← sum_neg_distrib]
  exact ⟨sum_le_sum fun _ _ => (sq_abs _).1, sum_le_sum fun _ _ => (sq_abs _).2⟩

theorem parseval_levels {W : Spectrum} (hs : Short W) (hp : ∑ s, W s ^ 2 = 1024) :
    (mass W 0)^2 + energy W 1 + energy W 2 + energy W 3 + energy W 4 +
    energy W 5 + energy W 6 = 1024 := by
  rw [split_sum (W := fun s => W s ^ 2) (fun s h => by simp [hs s h]), mass_zero] at hp
  rw [mass_zero]
  exact hp

end DegreeSix
