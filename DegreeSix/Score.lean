module
public import DegreeSix.Validate
@[expose] public section

namespace DegreeSix
open Finset
set_option maxHeartbeats 2000000

theorem bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> decide

theorem linkCode_lt (G : Graph Six) (x : Six) : linkCode G 0 1 2 3 x < 64 := by
  unfold linkCode
  have := bit_le (G 0 1 x)
  have := bit_le (G 0 2 x)
  have := bit_le (G 0 3 x)
  have := bit_le (G 1 2 x)
  have := bit_le (G 1 3 x)
  have := bit_le (G 2 3 x)
  omega

/-- A constant offset and a sign change let the finite check use natural numbers. -/
theorem fee_eq (m : ℕ) (i : Fin 720) :
    (fee m (record i) : ℤ) = 2236080672 - score (pull (graph m) (perm i)) := by
  let G := pull (graph m) (perm i)
  have hcode := fastFlags_eq (root G 0 1 2 3) _ _ (linkCode_lt G 4) (linkCode_lt G 5)
  have ha := bit_le (G 1 2 3)
  have hb := bit_le (G 0 2 3)
  have hc := bit_le (G 0 1 3)
  have hd := bit_le (G 0 1 2)
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩ := extract m i
  simp only [fee,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
  change ((27706560 * bit (G 0 1 2) + 720 *
      fastFlags (root G 0 1 2 3) (linkCode G 0 1 2 3 4) (linkCode G 0 1 2 3 5) +
      48450000 * (2 - (bit (G 1 2 3) + bit (G 0 2 3) +
        bit (G 0 1 3) + bit (G 0 1 2) - 2)) : ℕ) : ℤ) = 2236080672 - score G
  unfold score excess
  omega

theorem accumulate_eq (m n : ℕ) :
    accumulate m n = ∑ i : Fin n, fee m (record i) := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,accumulate,ih]
    exact Nat.add_comm _ _

theorem passes_sound (m : ℕ) (hp : passes m = true) : good m := by
  refine Or.inr ?_
  let e := Equiv.ofBijective perm perm_bij
  have hs : (accumulate m 720 : ℤ) = ∑ p : Order6, (2236080672 - score (pull (graph m) p)) := by
    rw [accumulate_eq,Nat.cast_sum]
    exact Fintype.sum_equiv e _ _ (fee_eq m)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [passes,Nat.ble_eq] at hp
  norm_num [Nat.factorial] at hs
  omega

end DegreeSix
