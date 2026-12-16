module

public import DegreeSix.Relabel

@[expose] public section

open Finset
namespace DegreeSix
abbrev Orders := Equiv.Perm V
def N : ℤ := Fintype.card Orders
def start (i : Six) : V := ⟨i.val,by omega⟩
theorem injstart : Function.Injective start := fun _ _ he => Fin.ext (congrArg (@Fin.val 20) he)
def look (W : Spectrum) (p : Orders) : Graph Six :=
  pull (triples W) (p ∘ start)
def agg (W : Spectrum) (f : Graph Six → ℤ) := ∑ p : Orders, f (look W p)

theorem reindex (q : Orders) (f : Orders → ℤ) : ∑ p, f (p*q) = ∑ p, f p :=
  Equiv.sum_comp (Equiv.mulRight q) f

theorem positive (hc : ∀ m < 2^20, good m) (W : Spectrum) :
    300000 * N < agg W score := by
  have b := sum_lt_sum_of_nonempty (s := (univ : Finset Orders)) univ_nonempty
    (fun p _ => orbit_bound hc W (p ∘ start))
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at b
  have e (q : Order6) : (∑ p : Orders, score (pull (look W p) q)) = agg W score := by
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair start (start ∘ q) injstart
      (injstart.comp q.injective)
    unfold agg
    rw [← reindex σ (fun p => score (look W p))]
    refine sum_congr rfl fun p _ => ?_
    have hh : (p * σ : Orders) ∘ start = p ∘ start ∘ q :=
      funext fun i => by simp [hσ]
    unfold look
    rw [hh]
    rfl
  change (Fintype.card Orders : ℤ)*(720*300000) <
    ∑ q : Order6, ∑ p : Orders, score (pull (look W p) q) at b
  simp only [e,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at b
  unfold N
  rw [Fintype.card_perm,Fintype.card_fin]
  norm_num [Nat.factorial] at b ⊢
  linarith

theorem uniform (f : Spectrum) {i : ℕ} {s : Point} (hs : s.card = i) :
    (Nat.choose 20 i : ℤ) * ∑ p : Orders, f (s.map p.toEmbedding) = N * mass f i := by
  have e (t : Point) (ht : t ∈ layer i) :
      (∑ p : Orders, f (t.map p.toEmbedding)) = ∑ p : Orders, f (s.map p.toEmbedding) := by
    obtain ⟨q,rfl⟩ := Equiv.Perm.exists_map_finset_eq s t (hs.trans (in_layer.mp ht).symm)
    simp only [map_map]
    exact reindex q (fun p => f (s.map p.toEmbedding))
  have j (p : Orders) : ∑ t ∈ layer i, f (t.map p.toEmbedding) = mass f i := by
    unfold mass
    refine sum_bij' (fun t _ => t.map p.toEmbedding) (fun t _ => t.map p.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
    · simp [in_layer]
    · simp [in_layer]
    · intro t _; ext x; simp
    · intro t _; ext x; simp
    · intros; rfl
  have a := sum_congr (s₁ := layer i) rfl e
  rw [sum_comm] at a
  simp only [j,sum_const,card_univ,size,nsmul_eq_mul] at a
  exact a.symm

def first3 : Point := {0,1,2}
def first4 : Point := {0,1,2,3}
def one (G : Graph Six) : ℤ := bit (G 0 1 2)
def bad4 (G : Graph Six) : ℤ := excess G 0 1 2 3

theorem sample_edges (W : Spectrum) : 1140 * agg W one = N * mass (edge W) 3 := by
  have h := uniform (edge W) (i := 3) (s := first3) (by decide)
  rw [show Nat.choose 20 3 = 1140 by decide, Nat.cast_ofNat] at h
  rw [← h]
  refine congrArg (fun z : ℤ => 1140 * z) ?_
  refine sum_congr rfl fun p _ => ?_
  simp only [first3,map_insert,map_singleton,Equiv.coe_toEmbedding]
  change (bit (decide (value W {p 0,p 1,p 2} = 32)) : ℤ) = _
  simp [bit,edge]

theorem sample_bad (W : Spectrum) : 4845 * agg W bad4 = N * mass (deficit W) 4 := by
  have h := uniform (deficit W) (i := 4) (s := first4) (by decide)
  rw [show Nat.choose 20 4 = 4845 by decide,Nat.cast_ofNat] at h
  rw [← h]
  refine congrArg (fun z : ℤ => 4845 * z) ?_
  refine sum_congr rfl fun p _ => ?_
  have e : powersetCard 3 first4 = ({({1,2,3} : Point),{0,2,3},{0,1,3},{0,1,2}} : Finset Point) :=
    by decide
  have a (i j k : Six) :
      (bit (look W p i j k) : ℤ) = edge W {p (start i), p (start j), p (start k)} := by
    simp [look,pull,triples,bit,edge]
  unfold bad4 excess deficit edges
  rw [powersetCard_map,e,sum_map]
  have mapE (s : Point) : (mapEmbedding p.toEmbedding).toEmbedding s = s.map p.toEmbedding := rfl
  simp (disch := decide) only [sum_insert,sum_singleton,mapE,
    map_insert,map_singleton,Equiv.coe_toEmbedding,a]
  change max 0 (edge W {p 1,p 2,p 3} + edge W {p 0,p 2,p 3} + edge W {p 0,p 1,p 3} +
    edge W {p 0,p 1,p 2} - 2) = _
  congr 1
  ring
end DegreeSix
