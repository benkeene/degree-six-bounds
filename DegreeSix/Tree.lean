module

public import DegreeSix.Orders
@[expose] public section
namespace DegreeSix

/-- Branch on the next triple, discard a prefix by a strictly smaller
relabeling, or check the complete score for a representative. -/
inductive Tree
  | fork (left right : Tree)
  | discard (index : ℕ)
  | test

def rawKey (m p : ℕ) : ℕ :=
  524288 * getBit m p 0 +
  262144 * getBit m p 1 +
  131072 * getBit m p 2 +
  65536 * getBit m p 3 +
  32768 * getBit m p 4 +
  16384 * getBit m p 5 +
  8192 * getBit m p 6 +
  4096 * getBit m p 7 +
  2048 * getBit m p 8 +
  1024 * getBit m p 9 +
  512 * getBit m p 10 +
  256 * getBit m p 11 +
  128 * getBit m p 12 +
  64 * getBit m p 13 +
  32 * getBit m p 14 +
  16 * getBit m p 15 +
  8 * getBit m p 16 +
  4 * getBit m p 17 +
  2 * getBit m p 18 +
  1 * getBit m p 19

def walk (m d : ℕ) : Tree → Bool
  | .fork a b => walk m (d+1) a && walk (m + 2^d) (d+1) b
  | .discard i => Nat.ble (i+1) 720 &&
      Nat.ble (rawKey (m + (2^20 - 2^d)) (record i) + 1) (rawKey m (record 0))
  | .test => Nat.beq d 20 && passes m

end DegreeSix
