module

public import DegreeSix.Polynomial

@[expose] public section

open Finset
namespace DegreeSix

/-- The degree of a multilinear polynomial is the largest size of a support
with nonzero coefficient. Here each input is a function on an arbitrary finite type. -/
def LowDegree {I : Type} [Fintype I] (f : (I → Bool) → Bool) : Prop :=
  ∃ c : Finset I → ℝ, (∀ s, 6 < s.card → c s = 0) ∧ ∀ x : I → Bool,
    (bit (f x) : ℝ) = ∑ s, c s * ∏ i ∈ s, (bit (x i) : ℝ)

/-- The blocks flipping x are pairwise disjoint. -/
def DisjointBlocks {I : Type} (b : Fin 20 → Set I) : Prop :=
  ∀ i j, i ≠ j → Disjoint (b i) (b j)

open scoped Classical in
noncomputable def flip {I : Type} (x : I → Bool) (S : Set I) (i : I) : Bool :=
  if i ∈ S then !(x i) else x i

def Poly (d : ℕ) (g : Point → ℝ) :=
  ∃ c : Point → ℝ, (∀ s, d < s.card → c s = 0) ∧ ∀ t : Point, g t = ∑ s ∈ t.powerset, c s

theorem pconst (d : ℕ) (a : ℝ) : Poly d (fun _ => a) := by
  refine ⟨fun s => if s = ∅ then a else 0,fun s h => ?_,fun t => by simp⟩
  have hn : s ≠ ∅ := fun he => by simp [he] at h
  simp [hn]

theorem psub {g h : Point → ℝ} {d : ℕ} (hg : Poly d g) (hh : Poly d h) :
    Poly d (fun t => g t - h t) := by
  obtain ⟨c,hc,ec⟩ := hg
  obtain ⟨b,hb,eb⟩ := hh
  exact ⟨fun s => c s - b s,fun s h => by simp [hc s h,hb s h],
    fun t => by simp only [sum_sub_distrib,ec,eb]⟩

theorem psum {α : Type} (S : Finset α) {g : α → Point → ℝ} {d : ℕ}
    (hg : ∀ i ∈ S, Poly d (g i)) : Poly d (fun t => ∑ i ∈ S, g i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using pconst d 0
  | @insert i S hi ih =>
    obtain ⟨c,hc,ec⟩ := hg i (mem_insert_self _ _)
    obtain ⟨b,hb,eb⟩ := ih (fun j hj => hg j (mem_insert_of_mem hj))
    exact ⟨fun s => c s + b s,fun s h => by simp [hc s h,hb s h],
      fun t => by simp only [sum_insert hi,ec,eb,sum_add_distrib]⟩

theorem pmono (s : Point) (v : ℝ) {d : ℕ} (h : s.card ≤ d) :
    Poly d (fun t => if s ⊆ t then v else 0) := by
  refine ⟨fun u => if s = u then v else 0,fun u hu => ?_,fun t => by simp⟩
  have : s ≠ u := fun e => by subst u; omega
  simp [this]

theorem pliteral {g : Point → ℝ} {d : ℕ} (hg : Poly d g)
    (i : V) (a : Bool) :
    Poly (d+1) (fun t => (bit (if i ∈ t then !a else a) : ℝ) * g t) := by
  have hv : Poly (d+1) (fun t => if i ∈ t then g t else 0) := by
    obtain ⟨c,hc,ec⟩ := hg
    have he : (fun t : Point => if i ∈ t then g t else 0) =
        (fun t => ∑ s : Point, if insert i s ⊆ t then c s else 0) := by
      funext t
      have ht : t.powerset = univ.filter (fun s : Point => s ⊆ t) := by ext; simp
      rw [ec,ht,sum_filter]
      by_cases h : i ∈ t <;> simp [insert_subset_iff,h]
    rw [he]
    refine psum univ (g := fun s t => if insert i s ⊆ t then c s else 0) (fun s _ => ?_)
    by_cases hs : d < s.card
    · simpa [hc s hs] using pconst (d+1) 0
    exact pmono _ _ (by have := card_insert_le i s; omega)
  have hu : Poly (d+1) g := by
    obtain ⟨c,hc,ec⟩ := hg
    exact ⟨c,fun s h => hc s (by omega),ec⟩
  cases a
  · convert hv using 1
    funext t
    by_cases ht : i ∈ t <;> simp [ht,bit]
  · convert psub hu hv using 1
    funext t
    by_cases ht : i ∈ t <;> simp [ht,bit]

theorem restrict_poly {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    (hf : LowDegree f) (x : I → Bool) (b : V → Set I) (hd : DisjointBlocks b) :
    DegreeAtMostSix (fun t => f (flip x (⋃ j ∈ t, b j))) := by
  classical
  obtain ⟨c,hc,ec⟩ := hf
  let y := fun t : Point => flip x (⋃ j ∈ t, b j)
  have hstep (s : Finset I) (v : ℝ) : Poly s.card (fun t => v * ∏ i ∈ s, (bit (y t i) : ℝ)) := by
    induction s using Finset.induction_on generalizing v with
    | empty => simpa using pconst 0 v
    | @insert i s hi ih =>
      simp only [card_insert_of_notMem hi,prod_insert hi]
      by_cases hex : ∃ j, i ∈ b j
      · obtain ⟨j,hj⟩ := hex
        have he (t : Point) : i ∈ (⋃ l ∈ t, b l) ↔ j ∈ t := by
          simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨l,hl,hil⟩
            obtain rfl : j = l := by
              by_contra hn
              exact Set.disjoint_left.mp (hd j l hn) hj hil
            exact hl
          exact fun h => ⟨j,h,hj⟩
        convert pliteral (ih v) j (x i) using 1
        funext t
        simp only [y,flip,he]
        ring
      · have he (t : Point) : i ∉ (⋃ l ∈ t, b l) := by
          simp only [Set.mem_iUnion]
          exact fun ⟨l,_,hl⟩ => hex ⟨l,hl⟩
        obtain ⟨a,ha,ea⟩ := ih (v * (bit (x i) : ℝ))
        refine ⟨a,fun s h => ha s (by omega), fun t => ?_⟩
        simp only [← ea,show y t i = x i by simp [y,flip,he t],mul_assoc]
  change Poly 6 (fun t => (bit (f (y t)) : ℝ))
  simp only [ec]
  refine psum _ (g := fun s t => c s * ∏ i ∈ s, (bit (y t i) : ℝ)) fun s _ => ?_
  by_cases h : 6 < s.card
  · simpa [hc s h] using pconst 6 0
  obtain ⟨a,ha,ea⟩ := hstep s (c s)
  exact ⟨a,fun u hu => ha u (by omega),ea⟩

theorem block_bound (hc : ∀ m < 2^20, good m)
    {I : Type} [Fintype I] {f : (I → Bool) → Bool} (hf : LowDegree f)
    (x : I → Bool) (b : V → Set I) (hd : DisjointBlocks b) :
    ∃ j, f (flip x (b j)) = f x := by
  classical
  by_contra! h
  let g := fun t : Point => f (flip x (⋃ j ∈ t, b j))
  have hg : DegreeAtMostSix g := restrict_poly hf x b hd
  have he : g ∅ = f x := by simp [g,show flip x ∅ = x by funext i; simp [flip]]
  have hne (j : V) : g {j} ≠ f x := by simpa [g] using h j
  cases hu : f x with
  | false =>
    exact obstruction hc g hg (he.trans hu) (fun j => by have := hne j; simp_all)
  | true =>
    have hm : DegreeAtMostSix (fun t => !g t) := by
      change Poly 6 (fun t => (bit (!g t) : ℝ))
      have hg' : Poly 6 (fun t => (bit (g t) : ℝ)) := hg
      convert psub (pconst 6 1) hg' using 1
      funext t
      cases g t <;> simp [bit]
    exact obstruction hc _ hm (by simp [he,hu]) (fun j => by have := hne j; simp_all)
end DegreeSix
