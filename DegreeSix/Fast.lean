import DegreeSix.Local
namespace DegreeSix
/-- Precompute bit positions for a relabeling before scanning masks. -/
def relabelKey (p : Order6) : ℕ → ℕ :=
  let b0 := idx (p 0) (p 1) (p 2)
  let b1 := idx (p 0) (p 1) (p 3)
  let b2 := idx (p 0) (p 1) (p 4)
  let b3 := idx (p 0) (p 1) (p 5)
  let b4 := idx (p 0) (p 2) (p 3)
  let b5 := idx (p 0) (p 2) (p 4)
  let b6 := idx (p 0) (p 2) (p 5)
  let b7 := idx (p 0) (p 3) (p 4)
  let b8 := idx (p 0) (p 3) (p 5)
  let b9 := idx (p 0) (p 4) (p 5)
  let b10 := idx (p 1) (p 2) (p 3)
  let b11 := idx (p 1) (p 2) (p 4)
  let b12 := idx (p 1) (p 2) (p 5)
  let b13 := idx (p 1) (p 3) (p 4)
  let b14 := idx (p 1) (p 3) (p 5)
  let b15 := idx (p 1) (p 4) (p 5)
  let b16 := idx (p 2) (p 3) (p 4)
  let b17 := idx (p 2) (p 3) (p 5)
  let b18 := idx (p 2) (p 4) (p 5)
  let b19 := idx (p 3) (p 4) (p 5)
  fun m =>
    524288 * bit (m.testBit b0) +
    262144 * bit (m.testBit b1) +
    131072 * bit (m.testBit b2) +
    65536 * bit (m.testBit b3) +
    32768 * bit (m.testBit b4) +
    16384 * bit (m.testBit b5) +
    8192 * bit (m.testBit b6) +
    4096 * bit (m.testBit b7) +
    2048 * bit (m.testBit b8) +
    1024 * bit (m.testBit b9) +
    512 * bit (m.testBit b10) +
    256 * bit (m.testBit b11) +
    128 * bit (m.testBit b12) +
    64 * bit (m.testBit b13) +
    32 * bit (m.testBit b14) +
    16 * bit (m.testBit b15) +
    8 * bit (m.testBit b16) +
    4 * bit (m.testBit b17) +
    2 * bit (m.testBit b18) +
    1 * bit (m.testBit b19)

def orders : List Order6 :=
  let ps := (permsOfList (List.finRange 6)).toArray
  (List.range 720).map (fun i => ps[(i*271)%720]?.getD 1)
def keys : List (ℕ → ℕ) := orders.map relabelKey
def fast (m : ℕ) : Bool :=
  let k := key (graph m)
  keys.any (fun b => decide (b m < k)) ||
    decide (720 * 300000 < ∑ p : Order6, score (pull (graph m) p))

theorem sound (m : ℕ) (hm : fast m) : good m := by
  unfold fast at hm
  rcases Bool.or_eq_true_iff.mp hm with h|h
  · obtain ⟨b,hb,he⟩ := List.any_eq_true.mp h
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
    exact Or.inl ⟨p, of_decide_eq_true he⟩
  · exact Or.inr (of_decide_eq_true h)

end DegreeSix
