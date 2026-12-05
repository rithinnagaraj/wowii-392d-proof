import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Sym.Sym2

/-!
# Definitions for Written on the Wall II Conjecture 392d

We define `k`-dominating sets, the `k`-domination number `γ_k(G)`, matchings,
the matching number `m(G)`, open and closed neighborhoods `N(S)` and `N[S]`,
pendant vertices `P`, and minimum-degree vertices `A_δ`.
-/

namespace WowII392d

open SimpleGraph Finset

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex set `D` is `k`-dominating in `G` if every vertex outside `D` has
at least `k` neighbors in `D`. -/
def IsKDominating (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (D : Finset V) : Prop :=
  ∀ v : V, v ∉ D → k ≤ (G.neighborFinset v ∩ D).card

/-- The `k`-domination number `γ_k(G)` is the minimum cardinality of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ D : Finset V, D.card = m ∧ IsKDominating G k D}

/-- A finite set of edges `M` is a matching in `G` if every edge lies in `G.edgeSet`
and distinct edges share no vertex. -/
def IsMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂

/-- The matching number `m(G)` is the maximum cardinality of a matching in `G`. -/
noncomputable def matchingNumber (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ M : Finset (Sym2 V), M.card = m ∧ IsMatching G M}

/-- The open neighborhood `N(S)` of a vertex set `S`. -/
def openNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.biUnion (fun v => G.neighborFinset v)

/-- The closed neighborhood `N[S] = S ∪ N(S)` of a vertex set `S`. -/
def closedNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S ∪ openNeighborhood G S

/-- The set `P` of pendant (degree-1) vertices of `G`. -/
def pendants (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v => G.degree v = 1)

/-- The set `A_δ` of minimum-degree vertices of `G`. -/
def minDegreeVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v => G.degree v = G.minDegree)

end Definitions

section BasicLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma kDominationNumber_le_of_isKDominating (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {D : Finset V} (hD : IsKDominating G k D) :
    kDominationNumber G k ≤ D.card :=
  Nat.sInf_le ⟨D, rfl, hD⟩

omit [Fintype V] [DecidableEq V] in
lemma isMatching_empty (G : SimpleGraph V) : IsMatching G ∅ := by
  constructor <;> simp

omit [DecidableEq V] in
lemma matchingSet_bddAbove (G : SimpleGraph V) :
    BddAbove {m : ℕ | ∃ M : Finset (Sym2 V), M.card = m ∧ IsMatching G M} := by
  refine ⟨Fintype.card (Sym2 V), ?_⟩
  rintro m ⟨M, rfl, _⟩
  exact Finset.card_le_univ M

omit [DecidableEq V] in
lemma card_le_matchingNumber (G : SimpleGraph V) {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    M.card ≤ matchingNumber G :=
  le_csSup (matchingSet_bddAbove G) ⟨M, rfl, hM⟩

omit [DecidableEq V] in
lemma exists_max_matching (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), IsMatching G M ∧ M.card = matchingNumber G := by
  have hne : {m : ℕ | ∃ M : Finset (Sym2 V), M.card = m ∧ IsMatching G M}.Nonempty :=
    ⟨0, ∅, rfl, isMatching_empty G⟩
  have hmem := Nat.sSup_mem hne (matchingSet_bddAbove G)
  rcases hmem with ⟨M, hcard, hM⟩
  exact ⟨M, hM, hcard⟩

lemma mem_openNeighborhood {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u : V} :
    u ∈ openNeighborhood G S ↔ ∃ v ∈ S, G.Adj v u := by
  simp [openNeighborhood, SimpleGraph.mem_neighborFinset]

lemma mem_closedNeighborhood {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u : V} :
    u ∈ closedNeighborhood G S ↔ u ∈ S ∨ ∃ v ∈ S, G.Adj v u := by
  simp [closedNeighborhood, mem_openNeighborhood]

lemma openNeighborhood_subset_closedNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : openNeighborhood G S ⊆ closedNeighborhood G S :=
  Finset.subset_union_right

lemma openNeighborhood_mono (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V}
    (h : S ⊆ T) : openNeighborhood G S ⊆ openNeighborhood G T := by
  intro u hu
  rw [mem_openNeighborhood] at hu ⊢
  rcases hu with ⟨v, hv, hadj⟩
  exact ⟨v, h hv, hadj⟩

omit [Fintype V] [DecidableEq V] in
/-- Induced-subgraph matching monotonicity: if `A ⊆ B`, then `m(G[A]) ≤ m(G[B])`. -/
lemma matchingNumber_induce_mono (G : SimpleGraph V) {A B : Finset V} (hAB : A ⊆ B) :
    matchingNumber (G.induce (A : Set V)) ≤ matchingNumber (G.induce (B : Set V)) := by
  classical
  rcases exists_max_matching (G.induce (A : Set V)) with ⟨M, hM, hcard⟩
  let incl : {v : V // v ∈ (A : Set V)} ↪ {v : V // v ∈ (B : Set V)} :=
    ⟨fun x => ⟨x.1, hAB x.2⟩, fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let f : Sym2 {v : V // v ∈ (A : Set V)} ↪ Sym2 {v : V // v ∈ (B : Set V)} :=
    ⟨Sym2.map incl, Sym2.map.injective incl.injective⟩
  have hM' : IsMatching (G.induce (B : Set V)) (M.map f) := by
    constructor
    · intro e he
      rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
      have hEdge := hM.1 e₀ he₀
      induction e₀ using Sym2.ind with
      | _ x y =>
        simpa [f, incl] using hEdge
    · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
      rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
      have ha_ne : a₁ ≠ a₂ := fun h => hne (by rw [h])
      rcases Sym2.mem_map.mp hv₁ with ⟨u₁, hu₁, hu₁_eq⟩
      rcases Sym2.mem_map.mp hv₂ with ⟨u₂, hu₂, hu₂_eq⟩
      have hu_eq : u₁ = u₂ := incl.injective (hu₁_eq.trans hu₂_eq.symm)
      subst hu_eq
      exact hM.2 a₁ ha₁ a₂ ha₂ ha_ne u₁ hu₁ hu₂
  rw [← hcard, ← Finset.card_map f]
  exact card_le_matchingNumber (G.induce (B : Set V)) hM'

end BasicLemmas

end WowII392d
