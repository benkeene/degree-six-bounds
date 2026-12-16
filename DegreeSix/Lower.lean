module

public import DegreeSix.Blocks
public import Mathlib.Data.Fintype.Prod

@[expose] public section

open Finset
namespace DegreeSix.Lower

/- Integer polynomial calculus on a Boolean cube. Multiplying monomials
unites their supports because x² = x on each input bit. -/
variable {I : Type} [Fintype I]
def mon (s : Finset I) (x : I → Bool) : ℤ := ∏ i ∈ s, (bit (x i) : ℤ)
def P (d : ℕ) (g : (I → Bool) → ℤ) :=
  ∃ c : Finset I → ℤ, (∀ s, d < s.card → c s = 0) ∧ ∀ x, g x = ∑ s, c s * mon s x

variable {d e : ℕ} {g h : (I → Bool) → ℤ}
theorem atom (i : I) : P 1 (fun x => (bit (x i) : ℤ)) := by
  classical
  refine ⟨fun s => if s = {i} then 1 else 0, fun s hs => ?_,fun x => ?_⟩
  · have hn : s ≠ {i} := by rintro rfl; simp at hs
    simp [hn]
  · simp [ite_mul,mon]

theorem plus (a : P d g) (b : P d h) : P d (fun x => g x + h x) := by
  obtain ⟨c,hc,ec⟩ := a
  obtain ⟨v,hv,ev⟩ := b
  exact ⟨fun s => c s + v s,fun s hs => by simp [hc s hs,hv s hs],
    fun x => by simp only [ec,ev,add_mul,sum_add_distrib]⟩

theorem minus (a : P d g) (b : P d h) : P d (fun x => g x - h x) := by
  obtain ⟨c,hc,ec⟩ := a
  obtain ⟨v,hv,ev⟩ := b
  exact ⟨fun s => c s - v s,fun s hs => by simp [hc s hs,hv s hs],
    fun x => by simp only [ec,ev,sub_mul,sum_sub_distrib]⟩

theorem widen (a : P d g) (hd : d ≤ e) : P e g := by
  obtain ⟨c,hc,ec⟩ := a
  exact ⟨c,fun s hs => hc s (by omega),ec⟩

theorem times (a : P d g) (b : P e h) : P (d+e) (fun x => g x * h x) := by
  classical
  obtain ⟨c,hc,ec⟩ := a
  obtain ⟨v,hv,ev⟩ := b
  refine ⟨fun u => ∑ s, ∑ t, if s ∪ t = u then c s * v t else 0,fun u hu => ?_,fun x => ?_⟩
  · refine sum_eq_zero fun s _ => sum_eq_zero fun t _ => ?_
    split
    · subst u
      have := card_union_le s t
      by_cases hl : d < s.card
      · simp [hc s hl]
      · simp [hv t (by omega)]
    · rfl
  have hm (s t : Finset I) : mon (s ∪ t) x = mon s x * mon t x := by
    have eval (u : Finset I) : mon u x = if ∀ i ∈ u, x i = true then 1 else 0 := by
      unfold mon
      split
      · rename_i hu
        exact prod_eq_one fun i hi => by simp [hu i hi,bit]
      · rename_i hu
        push Not at hu
        obtain ⟨i,hi,he⟩ := hu
        exact prod_eq_zero hi (by simp [he,bit])
    have eq : (∀ i ∈ s ∪ t, x i = true) ↔
        (∀ i ∈ s, x i = true) ∧ (∀ i ∈ t, x i = true) := by simp [or_imp,forall_and]
    simp only [eval,eq]
    split_ifs <;> first | norm_num; done | tauto
  simp only [ec,ev]
  simp only [sum_mul,mul_sum,ite_mul,zero_mul]
  conv => rhs; rw [sum_comm]
  conv => lhs; rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,hm]
  exact sum_congr rfl fun t _ => by ring

abbrev Coord := Fin 3 × Fin 6

/-- Kushilevitz's cubic, as displayed in the degree–sensitivity table. -/
def cubic (a b c d e f : ℤ) : ℤ :=
  (a+b+c+d+e+f) -
  (a*b+a*c+a*d+a*e+a*f+b*c+b*d+b*e+b*f+c*d+c*e+c*f+d*e+d*f+e*f) +
  (a*c*d+a*b*e+a*d*e+b*c*d+b*c*e+a*b*f+a*c*f+b*d*f+c*e*f+d*e*f)

def gate (a b c d e f : Bool) : Bool :=
  decide (cubic (bit a) (bit b) (bit c) (bit d) (bit e) (bit f) = 1)

theorem gate_eq : ∀ a b c d e f : Bool, (bit (gate a b c d e f) : ℤ) =
    cubic (bit a) (bit b) (bit c) (bit d) (bit e) (bit f) := by decide +kernel

def inner (i : Fin 3) (x : Coord → Bool) :=
  gate (x (i,0)) (x (i,1)) (x (i,2)) (x (i,3)) (x (i,4)) (x (i,5))

theorem inner_deg (i : Fin 3) : P 3 (fun x => (bit (inner i x) : ℤ)) := by
  simp only [inner,gate_eq,cubic]
  apply plus
  · apply minus
    · apply widen (d := 1) _ (by decide)
      repeat' first | apply plus | apply atom
    · apply widen (d := 2) _ (by decide)
      repeat' first | apply plus | apply times (d := 1) (e := 1) | apply atom
  · repeat' first | apply plus | apply times (d := 2) (e := 1) |
      apply times (d := 1) (e := 1) | apply atom

def nae (a b c : Bool) : Bool := !(a == b && b == c)
theorem nae_eq : ∀ a b c : Bool, (bit (nae a b c) : ℤ) =
    ((bit a : ℤ)+bit b+bit c) -
    ((bit a : ℤ)*bit b+(bit a : ℤ)*bit c+(bit b : ℤ)*bit c) := by decide

def witness (x : Coord → Bool) := nae (inner 0 x) (inner 1 x) (inner 2 x)

theorem low : LowDegree witness := by
  have hp : P 6 (fun x => (bit (witness x) : ℤ)) := by
    simp only [witness,nae_eq]
    apply minus
    · exact widen (plus (plus (inner_deg 0) (inner_deg 1)) (inner_deg 2)) (by decide)
    · repeat' first | apply plus | apply times (d := 3) (e := 3) | apply inner_deg
  obtain ⟨c,hc,ec⟩ := hp
  refine ⟨fun s => (c s : ℝ),fun s h => by simp [hc s h],fun x => ?_⟩
  have he := congrArg (fun z : ℤ => (z : ℝ)) (ec x)
  simpa [mon] using he

theorem eighteen : Fintype.card Coord = 18 ∧ ∃ f : (Coord → Bool) → Bool,
    LowDegree f ∧ ∀ i : Coord, f (flip (fun _ => false) {i}) ≠ f (fun _ => false) := by
  refine ⟨by simp [Fintype.card_prod],witness,low,?_⟩
  have he (i : Coord) : flip (fun _ => false) {i} = (fun j => decide (j = i)) := by
    funext j
    by_cases h : j = i <;> simp [flip,h]
  simp only [he]
  decide +kernel

end DegreeSix.Lower
