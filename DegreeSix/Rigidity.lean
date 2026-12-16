module

public import DegreeSix.Moments

@[expose] public section

open Finset
namespace DegreeSix

def Cost (W : Spectrum) :=
  energy W 1 + energy W 2 - mass W 2 + energy W 3 + energy W 4 + mass W 4 +
    energy W 5 + energy W 6 - mass W 6

theorem saving (x : ℤ) : 7*x - x^2 ≤ 12 := by
  rcases le_or_gt x 3 with h|h <;> nlinarith

theorem dual {W : Spectrum} (hs : Short W) (hp : ∑ s, W s ^ 2 = 1024)
    (h0 : total W 0 = 32) (h1 : total W 1 = 640) (h2 : total W 2 = 3040 ∨ 3056 ≤ total W 2)
    (hr : total (rev W) 0 = 32 ∨ total (rev W) 0 = -32)
    (ht : 2 * total (rev W) 1 ≤ 640 + 20 * total (rev W) 0)
    (ht' : total (rev W) 1 = 640 ∨ total (rev W) 1 ≤ 608) :
    total (rev W) 0 = 32 ∧ total (rev W) 1 = 640 ∧ total W 2 = 3040 := by
  have key : 21 * total W 0 - 12 * total W 1 + 4 * total W 2 +
      7 * total (rev W) 0 - 2 * total (rev W) 1 =
      4 * (7 * mass W 0 + mass W 1 + mass W 2 - mass W 3 - mass W 4 +
        mass W 5 + mass W 6) := by
    rw [moment hs 0,moment hs 1,moment hs 2,reversed hs 0,reversed hs 1]
    norm_num [Nat.choose]; ring
  have h := parseval_levels hs hp
  have b1 := (energy_bound W 1).1
  have b2 := (energy_bound W 2).1
  have b3 := (energy_bound W 3).2
  have b4 := (energy_bound W 4).2
  have b5 := (energy_bound W 5).1
  have b6 := (energy_bound W 6).1
  have := saving (mass W 0)
  -- The gap of 48 rules out even one bad pair or reflected singleton.
  have bound : 21 * total W 0 - 12 * total W 1 + 4 * total W 2 +
      7 * total (rev W) 0 - 2 * total (rev W) 1 ≤ 4144 := by linarith
  clear key h b1 b2 b3 b4 b5 b6 this
  omega

theorem costs {W : Spectrum} (hs : Short W) (hp : ∑ s, W s ^ 2 = 1024)
    (h0 : total W 0 = 32) (h1 : total W 1 = 640) (h2 : total W 2 = 3040)
    (r0 : total (rev W) 0 = 32) (r1 : total (rev W) 1 = 640)
    (r2 : 3040 ≤ total (rev W) 2) :
    Cost W ≤ 12 ∧ energy W 1 + energy W 3 + energy W 5 ≤ 12 ∧ 0 ≤ mass W 0 := by
  have key : 2 * (7 * mass W 0 + mass W 2 - mass W 4 + mass W 6) =
      7 * (total W 0 + total (rev W) 0) - 7 * total W 1 + total W 2 + total (rev W) 2 := by
    rw [moment hs 1] at h1
    rw [reversed hs 1] at r1
    rw [moment hs 0,moment hs 1,moment hs 2,reversed hs 0,reversed hs 2]
    norm_num [Nat.choose] at h1 r1 ⊢
    linarith
  have h := parseval_levels hs hp
  have b1 := energy_bound W 1
  have b2 := energy_bound W 2
  have b3 := energy_bound W 3
  have b4 := energy_bound W 4
  have b5 := energy_bound W 5
  have b6 := energy_bound W 6
  have hle : Cost W ≤ 7 * mass W 0 - mass W 0 ^ 2 := by unfold Cost; linarith
  have := saving (mass W 0)
  unfold Cost at *
  have hn := sq_nonneg (mass W 0)
  clear key h
  omega

end DegreeSix
