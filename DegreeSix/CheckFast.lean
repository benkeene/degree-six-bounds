import DegreeSix.Fast
namespace DegreeSix

set_option maxHeartbeats 0 in
theorem fast_checked : ∀ i j : Fin 1024, fast (1024*i.val + j.val) = true := by native_decide

theorem checked_good (m : ℕ) (hm : m < 2^20) : good m := by
  have hh := fast_checked ⟨m/1024,by omega⟩ ⟨m%1024,by omega⟩
  apply sound
  change fast (1024*(m/1024) + m%1024) = true at hh
  rwa [Nat.div_add_mod] at hh

end DegreeSix
