module

public import DegreeSix.Local

@[expose] public section

open Finset
namespace DegreeSix

def decode (i : ℕ) : Finset Six := match i with
  | 0 => {0,1,2}
  | 1 => {0,1,3}
  | 2 => {0,2,3}
  | 3 => {1,2,3}
  | 4 => {0,1,4}
  | 5 => {0,2,4}
  | 6 => {1,2,4}
  | 7 => {0,3,4}
  | 8 => {1,3,4}
  | 9 => {2,3,4}
  | 10 => {0,1,5}
  | 11 => {0,2,5}
  | 12 => {1,2,5}
  | 13 => {0,3,5}
  | 14 => {1,3,5}
  | 15 => {2,3,5}
  | 16 => {0,4,5}
  | 17 => {1,4,5}
  | 18 => {2,4,5}
  | 19 => {3,4,5}
  | _ => ∅

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem index_ok : ∀ i j k : Six, i ≠ j → i ≠ k → j ≠ k →
    idx i j k < 20 ∧ decode (idx i j k) = {i,j,k} := by decide +kernel

theorem pack (f : ℕ → Bool) (n : ℕ) :
    ∃ m : ℕ, m < 2^n ∧ ∀ i < n, m.testBit i = f i := by
  induction n generalizing f with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨m,hm,he⟩ := ih (fun i => f (i+1))
    refine ⟨Nat.bit (f 0) m,?_,?_⟩
    · rw [pow_succ]
      cases f 0 <;> simp [Nat.bit] <;> omega
    · rintro (_|i) hi
      · rw [Nat.testBit_bit_zero]
      · rw [Nat.testBit_bit_succ,he i (by omega)]

abbrev V := Fin 20
def triples (W : Spectrum) : Graph V := fun a b c => decide (value W {a,b,c} = 32)

def Agree (F G : Graph Six) := ∀ i j k, i ≠ j → i ≠ k → j ≠ k → F i j k = G i j k

theorem represent (W : Spectrum) (f : Six → V) :
    ∃ m < 2^20, Agree (pull (triples W) f) (graph m) := by
  obtain ⟨m,hm,h⟩ := pack (fun i => decide (value W ((decode i).image f) = 32)) 20
  refine ⟨m,hm,fun i j k a b c => ?_⟩
  obtain ⟨hl,he⟩ := index_ok i j k a b c
  unfold graph
  rw [h _ hl,he]
  simp [pull,triples]

theorem congr_local {F G : Graph Six} (h : Agree F G) (p : Order6) :
    key (pull F p) = key (pull G p) ∧ score (pull F p) = score (pull G p) := by
  have e (i j k : Six) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
      pull F p i j k = pull G p i j k :=
    h _ _ _ (p.injective.ne a) (p.injective.ne b) (p.injective.ne c)
  simp (disch := decide) only [key,score,excess,root,linkCode,e,and_self]

/-- The two ways to restrict a graph agree before forming any sums. -/
theorem pull_comp {α : Type} (G : Graph α) (f : Six → α) (p : Order6) :
    pull (pull G f) p = pull G (f ∘ p) := rfl

theorem pull_one (G : Graph Six) : pull G (1 : Order6) = G := rfl

theorem pull_mul {α : Type} (G : Graph α) (f : Six → α) (q p : Order6) :
    pull (pull G (f ∘ q)) p = pull (pull G f) (Equiv.mulLeft q p) := rfl

theorem orbit_bound (hc : ∀ m < 2^20, good m) (W : Spectrum) (f : Six → V) :
    720 * 300000 < ∑ p : Order6, score (pull (pull (triples W) f) p) := by
  obtain ⟨q,_,hmin⟩ := exists_min_image univ
    (fun q : Order6 => key (pull (triples W) (f ∘ q))) univ_nonempty
  obtain ⟨m,hm,h⟩ := represent W (f ∘ q)
  rcases hc m hm with ⟨p,hp⟩|hp
  · have ha := (congr_local h p).1
    have hb := (congr_local h 1).1
    rw [pull_one,pull_one] at hb
    have he : key (pull (graph m) p) < key (graph m) := hp
    rw [← ha,← hb,pull_comp] at he
    have e : (f ∘ q) ∘ p = f ∘ (q*p : Order6) := rfl
    rw [e] at he
    exact absurd he (not_lt_of_ge (hmin (q*p) (mem_univ _)))
  · have e (p : Order6) :
        score (pull (graph m) p) =
          score (pull (pull (triples W) f) (Equiv.mulLeft q p)) :=
      (congr_local h p).2.symm.trans (congrArg score (pull_mul (triples W) f q p))
    have hsum := Fintype.sum_equiv (Equiv.mulLeft q)
      (fun p => score (pull (graph m) p))
      (fun p => score (pull (pull (triples W) f) p)) e
    exact lt_of_lt_of_eq hp hsum
end DegreeSix
