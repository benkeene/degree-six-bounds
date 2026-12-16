module
public import DegreeSix.Tree
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace DegreeSix

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def imageAt (i : ℕ) (j : Six) : Six :=
  ⟨digit (record i) (20+j.val) % 6, Nat.mod_lt _ (by decide)⟩

def inverseAt (i : ℕ) (j : Six) : Six :=
  ⟨digit (record i) (26+j.val) % 6, Nat.mod_lt _ (by decide)⟩

/-- Lexicographic rank, computed from the inversion counts. -/
def orderRank (p : Six → Six) : ℕ :=
  120 * bit (decide (p 0 > p 1)) +
  120 * bit (decide (p 0 > p 2)) +
  120 * bit (decide (p 0 > p 3)) +
  120 * bit (decide (p 0 > p 4)) +
  120 * bit (decide (p 0 > p 5)) +
  24 * bit (decide (p 1 > p 2)) +
  24 * bit (decide (p 1 > p 3)) +
  24 * bit (decide (p 1 > p 4)) +
  24 * bit (decide (p 1 > p 5)) +
  6 * bit (decide (p 2 > p 3)) +
  6 * bit (decide (p 2 > p 4)) +
  6 * bit (decide (p 2 > p 5)) +
  2 * bit (decide (p 3 > p 4)) +
  2 * bit (decide (p 3 > p 5)) +
  1 * bit (decide (p 4 > p 5))

def valid (i : ℕ) : Bool :=
  let p := imageAt i
  let q := inverseAt i
  decide ((∀ j, q (p j) = j) ∧ (∀ j, p (q j) = j) ∧ orderRank p = i ∧
    digit (record i) 0 = idx (p 0) (p 1) (p 2) ∧
    digit (record i) 1 = idx (p 0) (p 1) (p 3) ∧
    digit (record i) 2 = idx (p 0) (p 2) (p 3) ∧
    digit (record i) 3 = idx (p 1) (p 2) (p 3) ∧
    digit (record i) 4 = idx (p 0) (p 1) (p 4) ∧
    digit (record i) 5 = idx (p 0) (p 2) (p 4) ∧
    digit (record i) 6 = idx (p 1) (p 2) (p 4) ∧
    digit (record i) 7 = idx (p 0) (p 3) (p 4) ∧
    digit (record i) 8 = idx (p 1) (p 3) (p 4) ∧
    digit (record i) 9 = idx (p 2) (p 3) (p 4) ∧
    digit (record i) 10 = idx (p 0) (p 1) (p 5) ∧
    digit (record i) 11 = idx (p 0) (p 2) (p 5) ∧
    digit (record i) 12 = idx (p 1) (p 2) (p 5) ∧
    digit (record i) 13 = idx (p 0) (p 3) (p 5) ∧
    digit (record i) 14 = idx (p 1) (p 3) (p 5) ∧
    digit (record i) 15 = idx (p 2) (p 3) (p 5) ∧
    digit (record i) 16 = idx (p 0) (p 4) (p 5) ∧
    digit (record i) 17 = idx (p 1) (p 4) (p 5) ∧
    digit (record i) 18 = idx (p 2) (p 4) (p 5) ∧
    digit (record i) 19 = idx (p 3) (p 4) (p 5))

theorem validRange : checkRange valid 720 = true := by decide +kernel

theorem valid_at (i : Fin 720) : valid i = true :=
  checkRange_sound valid 720 validRange i i.isLt

def perm (i : Fin 720) : Order6 where
  toFun := imageAt i
  invFun := inverseAt i
  left_inv := (of_decide_eq_true (valid_at i)).1
  right_inv := (of_decide_eq_true (valid_at i)).2.1

theorem perm_bij : Function.Bijective perm := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by norm_num [Fintype.card_perm, Nat.factorial]⟩
  have hr (i : Fin 720) : orderRank (perm i) = i.val :=
    (of_decide_eq_true (valid_at i)).2.2.1
  intro i j h
  apply Fin.ext
  rw [← hr, ← hr j, h]

theorem perm_zero : perm 0 = 1 := by
  apply Equiv.ext
  exact (show ∀ k : Six, imageAt 0 k = k from by decide +kernel)

theorem bit_extract (m j : ℕ) :
    Nat.mod (Nat.shiftRight m j) 2 = bit (m.testBit j) := by
  change (m >>> j) % 2 = _
  rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2^j) with h|h <;> simp [h,bit]

theorem extract (m : ℕ) (i : Fin 720) :
    let g := pull (graph m) (perm i)
    getBit m (record i) 0 = bit (g 0 1 2) ∧
    getBit m (record i) 1 = bit (g 0 1 3) ∧
    getBit m (record i) 2 = bit (g 0 2 3) ∧
    getBit m (record i) 3 = bit (g 1 2 3) ∧
    getBit m (record i) 4 = bit (g 0 1 4) ∧
    getBit m (record i) 5 = bit (g 0 2 4) ∧
    getBit m (record i) 6 = bit (g 1 2 4) ∧
    getBit m (record i) 7 = bit (g 0 3 4) ∧
    getBit m (record i) 8 = bit (g 1 3 4) ∧
    getBit m (record i) 9 = bit (g 2 3 4) ∧
    getBit m (record i) 10 = bit (g 0 1 5) ∧
    getBit m (record i) 11 = bit (g 0 2 5) ∧
    getBit m (record i) 12 = bit (g 1 2 5) ∧
    getBit m (record i) 13 = bit (g 0 3 5) ∧
    getBit m (record i) 14 = bit (g 1 3 5) ∧
    getBit m (record i) 15 = bit (g 2 3 5) ∧
    getBit m (record i) 16 = bit (g 0 4 5) ∧
    getBit m (record i) 17 = bit (g 1 4 5) ∧
    getBit m (record i) 18 = bit (g 2 4 5) ∧
    getBit m (record i) 19 = bit (g 3 4 5) := by
  have h := (of_decide_eq_true (valid_at i)).2.2.2
  simp only [getBit,bit_extract,pull,graph]
  exact ⟨congrArg (fun j => bit (m.testBit j)) h.1,congrArg (fun j => bit (m.testBit j)) h.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.2.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.2.2.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.2.2.2.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,congrArg (fun j => bit (m.testBit j)) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem rawKey_eq (m : ℕ) (i : Fin 720) :
    rawKey m (record i) = key (pull (graph m) (perm i)) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩ := extract m i
  simp only [rawKey,key,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]

end DegreeSix
