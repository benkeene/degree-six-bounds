module
public import DegreeSix.Score
@[expose] public section
namespace DegreeSix

theorem raw_mono (m n p : ℕ)
    (h : ∀ j, bit (m.testBit j) ≤ bit (n.testBit j)) :
    rawKey m p ≤ rawKey n p := by
  simp only [rawKey,getBit,bit_extract]
  repeat' first | apply Nat.add_le_add | apply Nat.mul_le_mul_left | exact h _

/-- A prefix fixes the low bits of the graph mask. The largest possible
relabeling key puts ones in every remaining position. -/
theorem prefix_bounds {s m d : ℕ} (hs : s < 2^20) (hm : s % 2^d = m) (p : ℕ) :
    rawKey m p ≤ rawKey s p ∧ rawKey s p ≤ rawKey (m + (2^20 - 2^d)) p := by
  constructor
  · apply raw_mono
    intro j
    rw [← hm,Nat.testBit_mod_two_pow]
    cases decide (j < d) <;> simp [bit]
  · by_cases h : 2^20 ≤ 2^d
    · rw [← hm,Nat.mod_eq_of_lt (hs.trans_le h),Nat.sub_eq_zero_of_le h,Nat.add_zero]
    have hm' : m < 2^d := hm ▸ Nat.mod_lt s (by positivity)
    let x := 2^d - (m+1)
    have hx : x < 2^d := by unfold x; omega
    have hx' : x < 2^20 := by omega
    have hu : m + (2^20 - 2^d) = 2^20 - (x+1) := by unfold x; omega
    have hl : 2^d - (x+1) = m := by unfold x; omega
    apply raw_mono
    intro j
    rw [hu,Nat.testBit_two_pow_sub_succ hx']
    by_cases hj : j < 20
    · simp only [hj,decide_true,Bool.true_and]
      by_cases hd : j < d
      · have e := Nat.testBit_two_pow_sub_succ hx j
        rw [hl,← hm,Nat.testBit_mod_two_pow] at e
        simp only [hd,decide_true,Bool.true_and] at e
        exact le_of_eq (congrArg bit e)
      · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega : d ≤ j)))]
        exact bit_le _
    · rw [Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 20 ≤ j)))]
      simp [bit]

theorem walk_sound (t : Tree) (m d : ℕ) (h : walk m d t = true)
    (s : ℕ) (hs : s < 2^20) (hm : s % 2^d = m) : good s := by
  induction t generalizing m d with
  | fork a b ha hb =>
    rw [walk,Bool.and_eq_true] at h
    rcases Nat.mod_two_eq_zero_or_one (s / 2^d) with e|e
    · apply ha m (d+1) h.1
      rw [pow_succ,Nat.mod_mul,e,hm,mul_zero,add_zero]
    · apply hb (m+2^d) (d+1) h.2
      rw [pow_succ,Nat.mod_mul,e,hm,mul_one]
  | discard j =>
    rw [walk,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
    let i : Fin 720 := ⟨j,h.1⟩
    have hl := (prefix_bounds hs hm (record 0)).1
    have hu := (prefix_bounds hs hm (record j)).2
    have e : rawKey s (record i) < rawKey s (record (0 : Fin 720)) :=
      lt_of_le_of_lt hu (lt_of_lt_of_le h.2 hl)
    rw [rawKey_eq,rawKey_eq,perm_zero] at e
    exact Or.inl ⟨perm i,e⟩
  | test =>
    rw [walk,Bool.and_eq_true] at h
    have hd := Nat.eq_of_beq_eq_true h.1
    rw [hd,Nat.mod_eq_of_lt hs] at hm
    exact hm.symm ▸ passes_sound m h.2

end DegreeSix
