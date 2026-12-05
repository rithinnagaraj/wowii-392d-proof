import WowII392d.KeyLemma

/-!
# Proof of Written on the Wall II (Graffiti.pc) Conjecture 392d

We prove both:
1. `wowii_392d_strong`: For every finite simple connected graph `G` on `n > 2` vertices,
   `γ₂(G) ≤ m(G) + m(G[V \ N[N[P]]]) + |A_δ|`.
2. `wowii_392d` (**Written on the Wall II Conjecture 392d**, DeLaViña, Jan. 2010):
   For every finite simple connected graph `G` on `n > 2` vertices,
   `γ₂(G) ≤ m(G) + m(G[V \ N(N(P))]) + |A_δ|`.
-/

namespace WowII392d

open SimpleGraph Finset

section ReductionHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every matching `M` covers at most `2 * |M|` vertices. -/
lemma card_matchedVerts_le (M : Finset (Sym2 V)) :
    (matchedVerts M).card ≤ 2 * M.card := by
  induction M using Finset.induction_on with
  | empty =>
    simp [matchedVerts]
  | @insert e M he ih =>
    have hsub : matchedVerts (insert e M) ⊆ e.toFinset ∪ matchedVerts M := by
      intro v hv
      rcases mem_matchedVerts.mp hv with ⟨e', he', hve'⟩
      rw [Finset.mem_insert] at he'
      rcases he' with rfl | he'
      · exact Finset.mem_union_left _ (Sym2.mem_toFinset.mpr hve')
      · exact Finset.mem_union_right _ (mem_matchedVerts.mpr ⟨e', he', hve'⟩)
    have he_card : e.toFinset.card ≤ 2 := by
      induction e using Sym2.ind with
      | _ a b =>
        have hs : s(a, b).toFinset ⊆ {a, b} := by
          intro v hv
          rw [Sym2.mem_toFinset, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> simp
        exact le_trans (Finset.card_le_card hs) Finset.card_le_two
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le e.toFinset (matchedVerts M)
    rw [Finset.card_insert_of_notMem he]
    omega

/-- Union of two matchings with disjoint matched vertex sets is a matching of summed cardinality. -/
lemma isMatching_union_disjoint {G : SimpleGraph V} {M₁ M₂ : Finset (Sym2 V)}
    (hM₁ : IsMatching G M₁) (hM₂ : IsMatching G M₂)
    (hdisj : Disjoint (matchedVerts M₁) (matchedVerts M₂)) :
    IsMatching G (M₁ ∪ M₂) ∧ (M₁ ∪ M₂).card = M₁.card + M₂.card ∧
    matchedVerts (M₁ ∪ M₂) = matchedVerts M₁ ∪ matchedVerts M₂ := by
  have hM_disj : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with
    | _ a b =>
      have ha₁ : a ∈ matchedVerts M₁ := mem_matchedVerts.mpr ⟨s(a, b), he₁, Sym2.mem_mk_left a b⟩
      have ha₂ : a ∈ matchedVerts M₂ := mem_matchedVerts.mpr ⟨s(a, b), he₂, Sym2.mem_mk_left a b⟩
      exact Finset.disjoint_left.mp hdisj ha₁ ha₂
  refine ⟨⟨?_, ?_⟩, Finset.card_union_of_disjoint hM_disj, ?_⟩
  · intro e he
    rw [Finset.mem_union] at he
    rcases he with he | he
    · exact hM₁.1 e he
    · exact hM₂.1 e he
  · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
    rw [Finset.mem_union] at he₁ he₂
    rcases he₁ with he₁ | he₁ <;> rcases he₂ with he₂ | he₂
    · exact hM₁.2 e₁ he₁ e₂ he₂ hne v hv₁ hv₂
    · exact Finset.disjoint_left.mp hdisj
        (mem_matchedVerts.mpr ⟨e₁, he₁, hv₁⟩)
        (mem_matchedVerts.mpr ⟨e₂, he₂, hv₂⟩)
    · exact Finset.disjoint_left.mp hdisj
        (mem_matchedVerts.mpr ⟨e₂, he₂, hv₂⟩)
        (mem_matchedVerts.mpr ⟨e₁, he₁, hv₁⟩)
    · exact hM₂.2 e₁ he₁ e₂ he₂ hne v hv₁ hv₂
  · ext v
    simp only [mem_matchedVerts, Finset.mem_union]
    constructor
    · rintro ⟨e, he | he, hv⟩
      · exact Or.inl ⟨e, he, hv⟩
      · exact Or.inr ⟨e, he, hv⟩
    · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
      · exact ⟨e, Or.inl he, hv⟩
      · exact ⟨e, Or.inr he, hv⟩

/-- Lifting a matching from an induced subgraph `G.induce (A : Set V)` to `G`. -/
lemma lift_induce_matching {G : SimpleGraph V} {A : Finset V}
    {M_sub : Finset (Sym2 {v : V // v ∈ (A : Set V)})}
    (hM : IsMatching (G.induce (A : Set V)) M_sub) :
    ∃ M : Finset (Sym2 V), IsMatching G M ∧ M.card = M_sub.card ∧ matchedVerts M ⊆ A := by
  let f : Sym2 {v : V // v ∈ (A : Set V)} ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  refine ⟨M_sub.map f, ⟨?_, ?_⟩, Finset.card_map f, ?_⟩
  · intro e he
    rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    have hEdge := hM.1 e₀ he₀
    induction e₀ using Sym2.ind with
    | _ x y => simpa [f] using hEdge
  · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
    rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
    have ha_ne : a₁ ≠ a₂ := fun h => hne (by rw [h])
    rcases Sym2.mem_map.mp hv₁ with ⟨u₁, hu₁, hu₁_eq⟩
    rcases Sym2.mem_map.mp hv₂ with ⟨u₂, hu₂, hu₂_eq⟩
    have hu_eq : u₁ = u₂ := Subtype.ext (hu₁_eq.trans hu₂_eq.symm)
    subst hu_eq
    exact hM.2 a₁ ha₁ a₂ ha₂ ha_ne u₁ hu₁ hu₂
  · intro v hv
    rcases mem_matchedVerts.mp hv with ⟨e, he, hve⟩
    rcases Finset.mem_map.mp he with ⟨e₀, _, rfl⟩
    rcases Sym2.mem_map.mp hve with ⟨u, _, rfl⟩
    exact u.2

/-- Matching number of `G.induce (Finset.univ : Set V)` equals `matchingNumber G`. -/
lemma matchingNumber_induce_univ (G : SimpleGraph V) :
    matchingNumber (G.induce ((Finset.univ : Finset V) : Set V)) = matchingNumber G := by
  apply le_antisymm
  · rcases exists_max_matching (G.induce ((Finset.univ : Finset V) : Set V)) with ⟨M_sub, hM, hcard⟩
    rcases lift_induce_matching hM with ⟨M, hMG, hMcard, _⟩
    rw [← hcard, ← hMcard]
    exact card_le_matchingNumber G hMG
  · rcases exists_max_matching G with ⟨M, hM, hcard⟩
    let toSub : V ↪ {v : V // v ∈ ((Finset.univ : Finset V) : Set V)} :=
      ⟨fun v => ⟨v, Finset.mem_univ v⟩, fun _ _ h => congrArg Subtype.val h⟩
    let f : Sym2 V ↪ Sym2 {v : V // v ∈ ((Finset.univ : Finset V) : Set V)} :=
      ⟨Sym2.map toSub, Sym2.map.injective toSub.injective⟩
    have hM' : IsMatching (G.induce ((Finset.univ : Finset V) : Set V)) (M.map f) := by
      constructor
      · intro e he
        rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
        have hEdge := hM.1 e₀ he₀
        induction e₀ using Sym2.ind with
        | _ x y =>
          change G.Adj x y
          simpa using hEdge
      · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
        rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
        have ha_ne : a₁ ≠ a₂ := fun h => hne (by rw [h])
        rcases Sym2.mem_map.mp hv₁ with ⟨u₁, hu₁, hu₁_eq⟩
        rcases Sym2.mem_map.mp hv₂ with ⟨u₂, hu₂, hu₂_eq⟩
        have hu_eq : u₁ = u₂ := toSub.injective (hu₁_eq.trans hu₂_eq.symm)
        subst hu_eq
        exact hM.2 a₁ ha₁ a₂ ha₂ ha_ne u₁ hu₁ hu₂
    rw [← hcard, ← Finset.card_map f]
    exact card_le_matchingNumber _ hM'

/-- In a connected graph on `n > 2` vertices, every vertex has degree at least 1. -/
lemma one_le_degree_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 < Fintype.card V) (v : V) :
    1 ≤ G.degree v := by
  have hex_ne : ∃ w : V, w ≠ v := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset V) ⊆ {v} := fun w _ => Finset.mem_singleton.mpr (h w)
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  rcases hex_ne with ⟨w, hne⟩
  rcases hconn v w with ⟨p⟩
  cases p with
  | nil => exact False.elim (hne rfl)
  | cons hadj _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨_, (SimpleGraph.mem_neighborFinset G v _).mpr hadj⟩

/-- In a connected graph on `n > 2` vertices, no two degree-1 vertices are adjacent. -/
lemma not_adj_pendants_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 < Fintype.card V)
    {p q : V} (hp : G.degree p = 1) (hq : G.degree q = 1) :
    ¬ G.Adj p q := by
  intro hadj
  have huniq : ∀ x y : V, G.degree x = 1 → G.Adj x y → ∀ z, G.Adj x z → z = y := by
    intro x y hx hxy z hxz
    have hcard : (G.neighborFinset x).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hx
    rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
    have hy : y = a := Finset.mem_singleton.mp (ha ▸ (SimpleGraph.mem_neighborFinset G x y).mpr hxy)
    have hz : z = a := Finset.mem_singleton.mp (ha ▸ (SimpleGraph.mem_neighborFinset G x z).mpr hxz)
    rw [hz, hy]
  -- Every vertex reachable from `p` by a walk is either `p` or `q`.
  have hwalk : ∀ {u w : V}, G.Walk u w → (u = p ∨ u = q) → (w = p ∨ w = q) := by
    intro u w walk
    induction walk with
    | nil => exact id
    | cons hstep _ ih =>
      intro hu
      apply ih
      rcases hu with hup | huq
      · rw [hup] at hstep; exact Or.inr (huniq p q hp hadj _ hstep)
      · rw [huq] at hstep; exact Or.inl (huniq q p hq (G.adj_symm hadj) _ hstep)
  have hsub : (Finset.univ : Finset V) ⊆ {p, q} := by
    intro w _
    rcases hconn p w with ⟨walk⟩
    rcases hwalk walk (Or.inl rfl) with hwp | hwq
    · simp [hwp]
    · simp [hwq]
  have hle : Fintype.card V ≤ 2 := by
    calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
      _ ≤ ({p, q} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  omega

end ReductionHelpers

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Stronger closed-neighborhood theorem**:
For every finite simple connected graph `G` on `n > 2` vertices,
`γ₂(G) ≤ m(G) + m(G[V \ N[N[P]]]) + |A_δ|`. -/
theorem wowii_392d_strong (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 < Fintype.card V) :
    kDominationNumber G 2 ≤
      matchingNumber G +
      matchingNumber (G.induce ((Finset.univ \ closedNeighborhood G (closedNeighborhood G (pendants G)) : Finset V) : Set V)) +
      (minDegreeVertices G).card := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg_pos : ∀ v : V, 1 ≤ G.degree v := one_le_degree_of_connected hconn hn
  have hmindeg_pos : 1 ≤ G.minDegree := by
    rcases G.exists_minimal_degree_vertex with ⟨v, hv⟩
    rw [hv]
    exact hdeg_pos v

  by_cases hδ : 2 ≤ G.minDegree
  · -- =======================================================================
    -- Case 1: `δ(G) ≥ 2`.
    -- =======================================================================
    rcases exists_max_matching G with ⟨M, hM, hM_card⟩
    let D := matchedVerts M
    have hD_dom : IsKDominating G 2 D := by
      intro v hvD
      have hsub : G.neighborFinset v ⊆ G.neighborFinset v ∩ D := by
        intro u hu
        refine Finset.mem_inter.mpr ⟨hu, ?_⟩
        by_contra huD
        have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
        have hM' : IsMatching G (insert s(v, u) M) := isMatching_insert hM hadj hvD huD
        have hnot : s(v, u) ∉ M := not_mem_of_not_mem_matchedVerts hvD
        have hle := card_le_matchingNumber G hM'
        rw [Finset.card_insert_of_notMem hnot, hM_card] at hle
        omega
      calc 2 ≤ G.minDegree := hδ
        _ ≤ G.degree v := G.minDegree_le_degree v
        _ = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree (v := v)).symm
        _ ≤ (G.neighborFinset v ∩ D).card := Finset.card_le_card hsub
    have hP_empty : pendants G = ∅ := by
      ext v
      simp only [pendants, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      have := G.minDegree_le_degree v
      omega
    have hNN_empty : closedNeighborhood G (closedNeighborhood G (pendants G)) = ∅ := by
      rw [hP_empty]
      simp [closedNeighborhood, openNeighborhood]
    have hW_univ : Finset.univ \ closedNeighborhood G (closedNeighborhood G (pendants G)) = Finset.univ := by
      rw [hNN_empty, Finset.sdiff_empty]
    rw [hW_univ, matchingNumber_induce_univ]
    calc kDominationNumber G 2
        ≤ D.card := kDominationNumber_le_of_isKDominating G hD_dom
      _ ≤ 2 * M.card := card_matchedVerts_le M
      _ = 2 * matchingNumber G := by rw [hM_card]
      _ ≤ matchingNumber G + matchingNumber G + (minDegreeVertices G).card := by omega

  · -- =======================================================================
    -- Case 2: `δ(G) = 1`.
    -- =======================================================================
    have hδ1 : G.minDegree = 1 := by omega
    let P := pendants G
    have hAd_eq_P : minDegreeVertices G = P := by
      ext v; simp [minDegreeVertices, P, pendants, hδ1]
    rw [hAd_eq_P]

    let S_P := openNeighborhood G P
    -- `P` and `S_P` are disjoint.
    have hP_disj_SP : Disjoint P S_P := by
      rw [Finset.disjoint_left]
      intro v hvP hvSP
      rw [mem_openNeighborhood] at hvSP
      rcases hvSP with ⟨p, hpP, hadj⟩
      have hp1 : G.degree p = 1 := (Finset.mem_filter.mp hpP).2
      have hv1 : G.degree v = 1 := (Finset.mem_filter.mp hvP).2
      exact not_adj_pendants_of_connected hconn hn hp1 hv1 hadj

    -- Build the pendant matching `M_P` of size `|S_P|` inside `P ∪ S_P`.
    have hex_p : ∀ s : V, s ∈ S_P → ∃ p ∈ P, G.Adj p s := by
      intro s hs
      exact mem_openNeighborhood.mp hs
    let pickP : V → V := fun s =>
      if h : s ∈ S_P then Classical.choose (hex_p s h) else s
    have pickP_mem : ∀ {s : V}, s ∈ S_P → pickP s ∈ P := by
      intro s hs; simp only [pickP, dif_pos hs]; exact (Classical.choose_spec (hex_p s hs)).1
    have pickP_adj : ∀ {s : V}, s ∈ S_P → G.Adj (pickP s) s := by
      intro s hs; simp only [pickP, dif_pos hs]; exact (Classical.choose_spec (hex_p s hs)).2
    have pickP_inj : ∀ {s₁ s₂ : V}, s₁ ∈ S_P → s₂ ∈ S_P → pickP s₁ = pickP s₂ → s₁ = s₂ := by
      intro s₁ s₂ hs₁ hs₂ heq
      let p := pickP s₁
      have hp1 : G.degree p = 1 := (Finset.mem_filter.mp (pickP_mem hs₁)).2
      have hcard : (G.neighborFinset p).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hp1
      rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
      have h1 : s₁ = a := Finset.mem_singleton.mp
        (ha ▸ (SimpleGraph.mem_neighborFinset G p s₁).mpr (pickP_adj hs₁))
      have h2 : s₂ = a := Finset.mem_singleton.mp
        (ha ▸ (SimpleGraph.mem_neighborFinset G p s₂).mpr
          (by change G.Adj (pickP s₁) s₂; rw [heq]; exact pickP_adj hs₂))
      rw [h1, h2]

    let M_P : Finset (Sym2 V) := S_P.image (fun s => s(s, pickP s))
    have hMP_match : IsMatching G M_P := by
      constructor
      · intro e he
        rcases Finset.mem_image.mp he with ⟨s, hs, rfl⟩
        simpa using G.adj_symm (pickP_adj hs)
      · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
        rcases Finset.mem_image.mp he₁ with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨s₂, hs₂, rfl⟩
        have hs_ne : s₁ ≠ s₂ := fun h => hne (by rw [h])
        rw [Sym2.mem_iff] at hv₁ hv₂
        rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
        · exact hs_ne h
        · exact Finset.disjoint_left.mp hP_disj_SP (h ▸ pickP_mem hs₂) hs₁
        · exact Finset.disjoint_left.mp hP_disj_SP (pickP_mem hs₁) (h ▸ hs₂)
        · exact hs_ne (pickP_inj hs₁ hs₂ h)
    have hMP_card : M_P.card = S_P.card := by
      apply Finset.card_image_of_injOn
      intro s₁ hs₁ s₂ hs₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact False.elim (Finset.disjoint_left.mp hP_disj_SP (h ▸ pickP_mem hs₂) hs₁)
    have hMP_verts : matchedVerts M_P ⊆ P ∪ S_P := by
      intro v hv
      rcases mem_matchedVerts.mp hv with ⟨e, he, hve⟩
      rcases Finset.mem_image.mp he with ⟨s, hs, rfl⟩
      rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact Finset.mem_union_right _ hs
      · exact Finset.mem_union_left _ (pickP_mem hs)

    -- Partition `V = P ⊔ S_P ⊔ L ⊔ W'`.
    let L := openNeighborhood G S_P \ (P ∪ S_P)
    let W' := Finset.univ \ closedNeighborhood G (closedNeighborhood G P)
    have hNN_eq : closedNeighborhood G (closedNeighborhood G P) = P ∪ S_P ∪ L := by
      ext v
      simp only [closedNeighborhood, L, S_P, Finset.mem_union, Finset.mem_sdiff,
        mem_openNeighborhood]
      constructor
      · rintro ((hvP | hvSP) | ⟨u, huP | huSP, huv⟩)
        · exact Or.inl (Or.inl hvP)
        · exact Or.inl (Or.inr hvSP)
        · exact Or.inl (Or.inr ⟨u, huP, huv⟩)
        · by_cases h : v ∈ P ∨ ∃ x ∈ P, G.Adj x v
          · exact Or.inl h
          · exact Or.inr ⟨⟨u, huSP, huv⟩, h⟩
      · rintro ((hvP | hvSP) | ⟨⟨u, huSP, huv⟩, _⟩)
        · exact Or.inl (Or.inl hvP)
        · exact Or.inl (Or.inr hvSP)
        · exact Or.inr ⟨u, Or.inr huSP, huv⟩

    have hW'_disj_PS : Disjoint W' (P ∪ S_P) := by
      rw [Finset.disjoint_left]
      intro v hvW hvPS
      have hnot := (Finset.mem_sdiff.mp hvW).2
      rw [hNN_eq] at hnot
      exact hnot (Finset.mem_union_left _ hvPS)
    have hW'_disj_L : Disjoint W' L := by
      rw [Finset.disjoint_left]
      intro v hvW hvL
      have hnot := (Finset.mem_sdiff.mp hvW).2
      rw [hNN_eq] at hnot
      exact hnot (Finset.mem_union_right _ hvL)
    have hL_disj_PS : Disjoint L (P ∪ S_P) := Finset.sdiff_disjoint

    -- Maximum matching `M_W_sub` in `G[W']`, lifted to `M_W` in `G`.
    rcases exists_max_matching (G.induce (W' : Set V)) with ⟨M_W_sub, hMW_sub, hMW_sub_card⟩
    let fW : Sym2 {v : V // v ∈ (W' : Set V)} ↪ Sym2 V :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    let M_W : Finset (Sym2 V) := M_W_sub.map fW
    have hMW_match : IsMatching G M_W := by
      constructor
      · intro e he
        rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
        have hEdge := hMW_sub.1 e₀ he₀
        induction e₀ using Sym2.ind with
        | _ x y => simpa [fW] using hEdge
      · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
        rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
        have ha_ne : a₁ ≠ a₂ := fun h => hne (by rw [h])
        rcases Sym2.mem_map.mp hv₁ with ⟨u₁, hu₁, hu₁_eq⟩
        rcases Sym2.mem_map.mp hv₂ with ⟨u₂, hu₂, hu₂_eq⟩
        have hu_eq : u₁ = u₂ := Subtype.ext (hu₁_eq.trans hu₂_eq.symm)
        subst hu_eq
        exact hMW_sub.2 a₁ ha₁ a₂ ha₂ ha_ne u₁ hu₁ hu₂
    have hMW_card : M_W.card = matchingNumber (G.induce (W' : Set V)) := by
      rw [Finset.card_map, hMW_sub_card]
    have hMW_verts : matchedVerts M_W ⊆ W' := by
      intro v hv
      rcases mem_matchedVerts.mp hv with ⟨e, he, hve⟩
      rcases Finset.mem_map.mp he with ⟨e₀, _, rfl⟩
      rcases Sym2.mem_map.mp hve with ⟨u, _, rfl⟩
      exact u.2

    -- `I_W = W' \ matchedVerts M_W` is an independent set of `G`!
    let I_W := W' \ matchedVerts M_W
    have hIW_ind : ∀ u ∈ I_W, ∀ v ∈ I_W, ¬ G.Adj u v := by
      intro u hu v hv hadj
      have huW : u ∈ W' := (Finset.mem_sdiff.mp hu).1
      have hvW : v ∈ W' := (Finset.mem_sdiff.mp hv).1
      have hu_notM : (⟨u, huW⟩ : {x : V // x ∈ (W' : Set V)}) ∉ matchedVerts M_W_sub := by
        intro hm
        rcases mem_matchedVerts.mp hm with ⟨e₀, he₀, hmem⟩
        exact (Finset.mem_sdiff.mp hu).2 (mem_matchedVerts.mpr
          ⟨fW e₀, Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩, Sym2.mem_map.mpr ⟨⟨u, huW⟩, hmem, rfl⟩⟩)
      have hv_notM : (⟨v, hvW⟩ : {x : V // x ∈ (W' : Set V)}) ∉ matchedVerts M_W_sub := by
        intro hm
        rcases mem_matchedVerts.mp hm with ⟨e₀, he₀, hmem⟩
        exact (Finset.mem_sdiff.mp hv).2 (mem_matchedVerts.mpr
          ⟨fW e₀, Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩, Sym2.mem_map.mpr ⟨⟨v, hvW⟩, hmem, rfl⟩⟩)
      have hM' : IsMatching (G.induce (W' : Set V))
          (insert s(⟨u, huW⟩, ⟨v, hvW⟩) M_W_sub) :=
        isMatching_insert hMW_sub hadj hu_notM hv_notM
      have hle := card_le_matchingNumber (G.induce (W' : Set V)) hM'
      rw [Finset.card_insert_of_notMem (not_mem_of_not_mem_matchedVerts hu_notM), hMW_sub_card] at hle
      omega

    -- Initial dominating set `D₀ = P ∪ S_P ∪ matchedVerts M_W`, remainder `R = L ∪ I_W`.
    let D₀ := P ∪ S_P ∪ matchedVerts M_W
    let R := L ∪ I_W
    have hD0_disj_R : Disjoint D₀ R := by
      rw [Finset.disjoint_left]
      intro v hvD hvR
      rw [Finset.mem_union] at hvR
      rw [Finset.mem_union] at hvD
      rcases hvD with hvPS | hvMW
      · rcases hvR with hvL | hvIW
        · exact Finset.disjoint_left.mp hL_disj_PS hvL hvPS
        · exact Finset.disjoint_left.mp hW'_disj_PS (Finset.mem_sdiff.mp hvIW).1 hvPS
      · rcases hvR with hvL | hvIW
        · exact Finset.disjoint_left.mp hW'_disj_L (hMW_verts hvMW) hvL
        · exact (Finset.mem_sdiff.mp hvIW).2 hvMW
    have hD0_union_R : ∀ v : V, v ∈ D₀ ∨ v ∈ R := by
      intro v
      by_cases hNN : v ∈ closedNeighborhood G (closedNeighborhood G P)
      · rw [hNN_eq, Finset.mem_union] at hNN
        rcases hNN with hvPS | hvL
        · exact Or.inl (Finset.mem_union_left _ hvPS)
        · exact Or.inr (Finset.mem_union_left _ hvL)
      · have hvW : v ∈ W' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hNN⟩
        by_cases hvMW : v ∈ matchedVerts M_W
        · exact Or.inl (Finset.mem_union_right _ hvMW)
        · exact Or.inr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvW, hvMW⟩))
    have hR_deg2 : ∀ v ∈ R, 2 ≤ G.degree v := by
      intro v hvR
      have hv_notP : v ∉ P := fun hvP =>
        Finset.disjoint_left.mp hD0_disj_R (Finset.mem_union_left _ (Finset.mem_union_left _ hvP)) hvR
      have hv_ne1 : G.degree v ≠ 1 := fun h1 =>
        hv_notP (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
      have := hdeg_pos v
      omega

    -- Non-isolated vertices of `G[R]`: `V'' = {v ∈ R | ∃ u ∈ R, G.Adj v u}`.
    let V'' : Finset V := R.filter (fun v => ∃ u ∈ R, G.Adj v u)
    let H'' := G.induce (V'' : Set V)
    have hH''_noIso : ∀ x : {v : V // v ∈ (V'' : Set V)}, ∃ y : {v : V // v ∈ (V'' : Set V)}, H''.Adj x y := by
      rintro ⟨v, hv⟩
      have hspec := Finset.mem_filter.mp hv
      rcases hspec.2 with ⟨u, huR, hadj⟩
      have huV'' : u ∈ V'' := Finset.mem_filter.mpr ⟨huR, v, hspec.1, G.adj_symm hadj⟩
      exact ⟨⟨u, huV''⟩, hadj⟩

    let I'' : Finset {v : V // v ∈ (V'' : Set V)} :=
      Finset.univ.filter (fun x => x.1 ∈ I_W ∧ ∀ d ∈ D₀, ¬ G.Adj x.1 d)
    have hI''_ind : ∀ x ∈ I'', ∀ y ∈ I'', ¬ H''.Adj x y := by
      intro x hx y hy hadj
      have hxIW : x.1 ∈ I_W := (Finset.mem_filter.mp hx).2.1
      have hyIW : y.1 ∈ I_W := (Finset.mem_filter.mp hy).2.1
      exact hIW_ind x.1 hxIW y.1 hyIW hadj
    have hI''_deg : ∀ x ∈ I'', 2 ≤ H''.degree x := by
      intro x hx
      have hx_spec := (Finset.mem_filter.mp hx).2
      have hxR : x.1 ∈ R := Finset.mem_union_right _ hx_spec.1
      have hcard_eq : (H''.neighborFinset x).card = (G.neighborFinset x.1).card := by
        apply Finset.card_bij (fun y _ => y.1)
        · intro y hy
          exact (SimpleGraph.mem_neighborFinset G x.1 y.1).mpr
            ((SimpleGraph.mem_neighborFinset H'' x y).mp hy)
        · intro y₁ _ y₂ _ h
          exact Subtype.ext h
        · intro u hu
          have hadj : G.Adj x.1 u := (SimpleGraph.mem_neighborFinset G x.1 u).mp hu
          have hu_notD0 : u ∉ D₀ := fun huD => hx_spec.2 u huD hadj
          have huR : u ∈ R := (hD0_union_R u).resolve_left hu_notD0
          have huV'' : u ∈ V'' := Finset.mem_filter.mpr ⟨huR, x.1, hxR, G.adj_symm hadj⟩
          exact ⟨⟨u, huV''⟩, (SimpleGraph.mem_neighborFinset H'' x ⟨u, huV''⟩).mpr hadj, rfl⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hcard_eq,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact hR_deg2 x.1 hxR

    -- Apply the Key Lemma to `(H'', I'')`!
    rcases key_lemma H'' I'' hH''_noIso hI''_ind hI''_deg with
      ⟨D''_sub, hD''_card, hD''_Sdom, hD''_Idom⟩
    let D'' : Finset V := D''_sub.image Subtype.val
    have hD''_sub_V'' : D'' ⊆ V'' := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
      exact x.2
    have hD''_sub_R : D'' ⊆ R := fun v hv => (Finset.mem_filter.mp (hD''_sub_V'' hv)).1
    have hD''_card_eq : D''.card = D''_sub.card :=
      Finset.card_image_of_injective D''_sub Subtype.val_injective

    -- Combine three vertex-disjoint matchings `M_P`, `M_W`, `M''` to bound `matchingNumber G`!
    rcases exists_max_matching H'' with ⟨M''_sub, hM''_sub, hM''_sub_card⟩
    rcases lift_induce_matching hM''_sub with ⟨M'', hM''_match, hM''_card, hM''_verts⟩
    have hM''_verts_R : matchedVerts M'' ⊆ R := fun v hv =>
      (Finset.mem_filter.mp (hM''_verts hv)).1
    have hMP_disj_MW : Disjoint (matchedVerts M_P) (matchedVerts M_W) :=
      Disjoint.mono hMP_verts hMW_verts hW'_disj_PS.symm
    have hMPW := isMatching_union_disjoint hMP_match hMW_match hMP_disj_MW
    have hMPW_verts : matchedVerts (M_P ∪ M_W) ⊆ D₀ := by
      rw [hMPW.2.2]
      intro v hv
      rw [Finset.mem_union] at hv
      rcases hv with hv | hv
      · exact Finset.mem_union_left _ (hMP_verts hv)
      · exact Finset.mem_union_right _ hv
    have hMPW_disj_M'' : Disjoint (matchedVerts (M_P ∪ M_W)) (matchedVerts M'') :=
      Disjoint.mono hMPW_verts hM''_verts_R hD0_disj_R
    have hAll := isMatching_union_disjoint hMPW.1 hM''_match hMPW_disj_M''
    have hmG_ge : S_P.card + M_W.card + matchingNumber H'' ≤ matchingNumber G := by
      have hle := card_le_matchingNumber G hAll.1
      rw [hAll.2.1, hMPW.2.1, hMP_card, hM''_card, hM''_sub_card] at hle
      exact hle

    -- Final 2-dominating set `D = D₀ ∪ D''`!
    let D := D₀ ∪ D''
    have hD_dom : IsKDominating G 2 D := by
      intro v hvD
      have hv_notD0 : v ∉ D₀ := fun h => hvD (Finset.mem_union_left _ h)
      have hv_notD'' : v ∉ D'' := fun h => hvD (Finset.mem_union_right _ h)
      have hvR : v ∈ R := (hD0_union_R v).resolve_left hv_notD0
      by_cases hvV'' : v ∈ V''
      · let vx : {x : V // x ∈ (V'' : Set V)} := ⟨v, hvV''⟩
        have hvx_notD'' : vx ∉ D''_sub := fun hm =>
          hv_notD'' (Finset.mem_image.mpr ⟨vx, hm, rfl⟩)
        by_cases hvxI : vx ∈ I''
        · -- `vx ∈ I''`: 2-dominated inside `D'' ⊆ D`!
          have h2 := hD''_Idom vx hvxI hvx_notD''
          have hcard_le : (H''.neighborFinset vx ∩ D''_sub).card ≤ (G.neighborFinset v ∩ D).card := by
            apply Finset.card_le_card_of_injOn Subtype.val
            · intro y hy
              rcases Finset.mem_inter.mp hy with ⟨hyn, hyD⟩
              refine Finset.mem_inter.mpr ⟨?_, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyD, rfl⟩)⟩
              exact (SimpleGraph.mem_neighborFinset G v y.1).mpr
                ((SimpleGraph.mem_neighborFinset H'' vx y).mp hyn)
            · intro y₁ _ y₂ _ h
              exact Subtype.ext h
          exact le_trans h2 hcard_le
        · -- `vx ∉ I''`: 1 neighbor `d₁ ∈ D₀` + 1 neighbor `d₂ ∈ D''` (disjoint!).
          have hex_d1 : ∃ d₁ ∈ D₀, G.Adj v d₁ := by
            rw [Finset.mem_union] at hvR
            rcases hvR with hvL | hvIW
            · have hvNS : v ∈ openNeighborhood G S_P := (Finset.mem_sdiff.mp hvL).1
              rcases mem_openNeighborhood.mp hvNS with ⟨s, hsSP, hadj⟩
              exact ⟨s, Finset.mem_union_left _ (Finset.mem_union_right _ hsSP), G.adj_symm hadj⟩
            · by_contra hno
              push Not at hno
              exact hvxI (Finset.mem_filter.mpr ⟨Finset.mem_univ vx, hvIW, hno⟩)
          have h1 := hD''_Sdom vx hvx_notD'' hvxI
          rcases Finset.card_pos.mp (by omega : 0 < (H''.neighborFinset vx ∩ D''_sub).card) with ⟨y, hy⟩
          rcases Finset.mem_inter.mp hy with ⟨hyn, hyD⟩
          have hd2_D'' : y.1 ∈ D'' := Finset.mem_image.mpr ⟨y, hyD, rfl⟩
          have hvd2 : G.Adj v y.1 := (SimpleGraph.mem_neighborFinset H'' vx y).mp hyn
          rcases hex_d1 with ⟨d₁, hd1_D0, hvd1⟩
          have hd1_ne_d2 : d₁ ≠ y.1 := fun h =>
            Finset.disjoint_left.mp hD0_disj_R hd1_D0 (hD''_sub_R (h ▸ hd2_D''))
          have hsub : ({d₁, y.1} : Finset V) ⊆ G.neighborFinset v ∩ D := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with hud1 | hud2
            · rw [hud1]; exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset G v d₁).mpr hvd1, Finset.mem_union_left _ hd1_D0⟩
            · rw [hud2]; exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset G v y.1).mpr hvd2, Finset.mem_union_right _ hd2_D''⟩
          calc 2 = ({d₁, y.1} : Finset V).card := (Finset.card_pair hd1_ne_d2).symm
            _ ≤ (G.neighborFinset v ∩ D).card := Finset.card_le_card hsub
      · -- `v ∉ V''`: isolated in `G[R]`, so ALL `G`-neighbors of `v` lie in `D₀ ⊆ D`!
        have hsub : G.neighborFinset v ⊆ G.neighborFinset v ∩ D := by
          intro u hu
          refine Finset.mem_inter.mpr ⟨hu, Finset.mem_union_left _ ?_⟩
          by_contra hu_notD0
          have huR : u ∈ R := (hD0_union_R u).resolve_left hu_notD0
          exact hvV'' (Finset.mem_filter.mpr ⟨hvR, u, huR,
            (SimpleGraph.mem_neighborFinset G v u).mp hu⟩)
        calc 2 ≤ G.degree v := hR_deg2 v hvR
          _ = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree (v := v)).symm
          _ ≤ (G.neighborFinset v ∩ D).card := Finset.card_le_card hsub

    -- Cardinality calculation!
    have hD0_card : D₀.card ≤ P.card + S_P.card + 2 * M_W.card := by
      calc D₀.card
          ≤ (P ∪ S_P).card + (matchedVerts M_W).card := Finset.card_union_le _ _
        _ ≤ (P.card + S_P.card) + 2 * M_W.card :=
            Nat.add_le_add (Finset.card_union_le _ _) (card_matchedVerts_le M_W)
    calc kDominationNumber G 2
        ≤ D.card := kDominationNumber_le_of_isKDominating G hD_dom
      _ ≤ D₀.card + D''.card := Finset.card_union_le _ _
      _ ≤ (P.card + S_P.card + 2 * M_W.card) + matchingNumber H'' := by
          rw [hD''_card_eq]
          exact Nat.add_le_add hD0_card hD''_card
      _ = (S_P.card + M_W.card + matchingNumber H'') + M_W.card + P.card := by omega
      _ ≤ matchingNumber G + matchingNumber (G.induce (W' : Set V)) + P.card := by
          rw [← hMW_card]
          omega

/-- **Written on the Wall II (Graffiti.pc) Conjecture 392d** (Ermelinda DeLaViña, Jan. 2010):
For every finite simple connected graph `G` on `n > 2` vertices,
`γ₂(G) ≤ m(G) + m(G[V \ N(N(P))]) + |A_δ|`. -/
theorem wowii_392d (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 < Fintype.card V) :
    kDominationNumber G 2 ≤
      matchingNumber G +
      matchingNumber (G.induce ((Finset.univ \ openNeighborhood G (openNeighborhood G (pendants G)) : Finset V) : Set V)) +
      (minDegreeVertices G).card := by
  have hsub_nbr :
      openNeighborhood G (openNeighborhood G (pendants G)) ⊆
      closedNeighborhood G (closedNeighborhood G (pendants G)) := by
    calc openNeighborhood G (openNeighborhood G (pendants G))
        ⊆ openNeighborhood G (closedNeighborhood G (pendants G)) :=
          openNeighborhood_mono G (openNeighborhood_subset_closedNeighborhood G (pendants G))
      _ ⊆ closedNeighborhood G (closedNeighborhood G (pendants G)) :=
          openNeighborhood_subset_closedNeighborhood G (closedNeighborhood G (pendants G))
  have hsub_sdiff :
      Finset.univ \ closedNeighborhood G (closedNeighborhood G (pendants G)) ⊆
      Finset.univ \ openNeighborhood G (openNeighborhood G (pendants G)) :=
    Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hsub_nbr
  have hm_le := matchingNumber_induce_mono G hsub_sdiff
  have hstrong := wowii_392d_strong G hconn hn
  omega

end MainTheorems

end WowII392d
