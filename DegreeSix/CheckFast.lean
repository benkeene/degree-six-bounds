module

public import DegreeSix.Coverage
public import DegreeSix.Cases

@[expose] public section

namespace DegreeSix

/-- Every labeling either has a strictly smaller relabeling or satisfies
the required strict score inequality. The empty prefix covers all masks. -/
theorem checked_good (m : ℕ) (hm : m < 2^20) : good m :=
  walk_sound _ 0 0 allCases m hm (Nat.mod_one m)

end DegreeSix
