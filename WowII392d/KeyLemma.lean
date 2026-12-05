import WowII392d.Defs

/-!
# Key Lemma for Written on the Wall II Conjecture 392d

**Key Lemma**: Let `H` be a finite simple graph with no isolated vertices, and let `I` be an
independent set of `H` such that every `u ∈ I` has `deg_H(u) ≥ 2`. Then there exists a vertex
subset `D ⊆ V(H)` with `|D| ≤ m(H)` such that:
- every `v ∈ V(H) \ (D ∪ I)` has at least `1` neighbor in `D`, and
- every `u ∈ I \ D` has at least `2` neighbors in `D`.
-/

namespace WowII392d

open SimpleGraph Finset

section MatchingUtils

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of vertices incident to at least one edge in `M`. -/
def matchedVerts (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (fun v => ∃ e ∈ M, v ∈ e)

lemma mem_matchedVerts {M : Finset (Sym2 V)} {v : V} :
    v ∈ matchedVerts M ↔ ∃ e ∈ M, v ∈ e := by
  simp [matchedVerts]

lemma mem_matchedVerts_iff_exists_pair {M : Finset (Sym2 V)} {v : V} :
    v ∈ matchedVerts M ↔ ∃ w : V, s(v, w) ∈ M := by
  rw [mem_matchedVerts]
  constructor
  · rintro ⟨e, he, hv⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact ⟨b, he⟩
      · exact ⟨a, by rwa [Sym2.eq_swap]⟩
  · rintro ⟨w, hw⟩
    exact ⟨s(v, w), hw, Sym2.mem_mk_left v w⟩

omit [Fintype V] [DecidableEq V] in
lemma matching_adj {H : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching H M)
    {u v : V} (huv : s(u, v) ∈ M) : H.Adj u v := by
  have he := hM.1 s(u, v) huv
  simpa using he

omit [Fintype V] [DecidableEq V] in
lemma matching_ne {H : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching H M)
    {u v : V} (huv : s(u, v) ∈ M) : u ≠ v :=
  H.ne_of_adj (matching_adj hM huv)

omit [Fintype V] [DecidableEq V] in
lemma matching_partner_unique {H : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching H M)
    {v w₁ w₂ : V} (h₁ : s(v, w₁) ∈ M) (h₂ : s(v, w₂) ∈ M) : w₁ = w₂ := by
  by_contra hne
  have he_ne : s(v, w₁) ≠ s(v, w₂) := by
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
    · exact hne h
    · exact matching_ne hM h₂ h1
  exact hM.2 s(v, w₁) h₁ s(v, w₂) h₂ he_ne v (Sym2.mem_mk_left v w₁) (Sym2.mem_mk_left v w₂)

omit [Fintype V] in
lemma isMatching_erase {H : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching H M)
    (e : Sym2 V) : IsMatching H (M.erase e) := by
  refine ⟨fun e' he' => hM.1 e' (Finset.mem_of_mem_erase he'), ?_⟩
  intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
  exact hM.2 e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂) hne v hv₁ hv₂

lemma matchedVerts_erase {H : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching H M)
    {u v : V} (huv : s(u, v) ∈ M) :
    matchedVerts (M.erase s(u, v)) = ((matchedVerts M).erase u).erase v := by
  ext w
  simp only [mem_matchedVerts, Finset.mem_erase]
  constructor
  · rintro ⟨e, ⟨hne, heM⟩, hw⟩
    have hnot : w ∉ s(u, v) := fun hmem => hM.2 e heM s(u, v) huv hne w hw hmem
    rw [Sym2.mem_iff] at hnot
    push Not at hnot
    exact ⟨hnot.2, hnot.1, e, heM, hw⟩
  · rintro ⟨hwv, hwu, e, he, hw⟩
    refine ⟨e, ⟨?_, he⟩, hw⟩
    intro heq
    subst heq
    rw [Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · exact hwu rfl
    · exact hwv rfl

lemma isMatching_insert {H : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching H M)
    {u v : V} (hadj : H.Adj u v) (hu : u ∉ matchedVerts M) (hv : v ∉ matchedVerts M) :
    IsMatching H (insert s(u, v) M) := by
  constructor
  · intro e he
    rw [Finset.mem_insert] at he
    rcases he with rfl | he
    · simpa using hadj
    · exact hM.1 e he
  · intro e₁ he₁ e₂ he₂ hne w hw₁ hw₂
    rw [Finset.mem_insert] at he₁ he₂
    rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
    · exact hne rfl
    · rw [Sym2.mem_iff] at hw₁
      rcases hw₁ with rfl | rfl
      · exact hu (mem_matchedVerts.mpr ⟨e₂, he₂, hw₂⟩)
      · exact hv (mem_matchedVerts.mpr ⟨e₂, he₂, hw₂⟩)
    · rw [Sym2.mem_iff] at hw₂
      rcases hw₂ with rfl | rfl
      · exact hu (mem_matchedVerts.mpr ⟨e₁, he₁, hw₁⟩)
      · exact hv (mem_matchedVerts.mpr ⟨e₁, he₁, hw₁⟩)
    · exact hM.2 e₁ he₁ e₂ he₂ hne w hw₁ hw₂

lemma not_mem_of_not_mem_matchedVerts {M : Finset (Sym2 V)} {u v : V}
    (hu : u ∉ matchedVerts M) : s(u, v) ∉ M := by
  intro h
  exact hu (mem_matchedVerts.mpr ⟨s(u, v), h, Sym2.mem_mk_left u v⟩)

lemma matchedVerts_insert {M : Finset (Sym2 V)} {u v : V} :
    matchedVerts (insert s(u, v) M) = insert u (insert v (matchedVerts M)) := by
  ext w
  simp only [mem_matchedVerts, Finset.mem_insert]
  constructor
  · rintro ⟨e, rfl | he, hw⟩
    · rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨e, he, hw⟩)
  · rintro (hwu | hwv | ⟨e, he, hw⟩)
    · rw [hwu]; exact ⟨s(u, v), Or.inl rfl, Sym2.mem_mk_left u v⟩
    · rw [hwv]; exact ⟨s(u, v), Or.inl rfl, Sym2.mem_mk_right u v⟩
    · exact ⟨e, Or.inr he, hw⟩

end MatchingUtils

section AlternatingPaths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All intermediate vertices in an alternating path `p = [(x₁, y₁), ..., (x_t, y_t)]`. -/
def pathVerts (p : List (V × V)) : List V :=
  p.flatMap (fun xy => [xy.1, xy.2])

omit [Fintype V] [DecidableEq V] in
@[simp] lemma pathVerts_nil : pathVerts ([] : List (V × V)) = [] := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] lemma pathVerts_cons (x y : V) (rest : List (V × V)) :
    pathVerts ((x, y) :: rest) = x :: y :: pathVerts rest := rfl

omit [Fintype V] [DecidableEq V] in
lemma pathVerts_append (p q : List (V × V)) :
    pathVerts (p ++ q) = pathVerts p ++ pathVerts q := by
  simp [pathVerts]

omit [Fintype V] [DecidableEq V] in
lemma mem_pathVerts {p : List (V × V)} {v : V} :
    v ∈ pathVerts p ↔ ∃ xy ∈ p, v = xy.1 ∨ v = xy.2 := by
  simp [pathVerts]

/-- Consecutive graph adjacencies along an alternating path from `u` through `p` to `z`. -/
def AltAdj (H : SimpleGraph V) : V → List (V × V) → V → Prop
  | u, [], z => H.Adj u z
  | u, (x, y) :: rest, z => H.Adj u x ∧ AltAdj H y rest z

/-- Recursive definition of a simple `M`-alternating path from `u` through `p` to `z`. -/
def IsAltPath (H : SimpleGraph V) : Finset (Sym2 V) → V → List (V × V) → V → Prop
  | _, u, [], z => H.Adj u z
  | M, u, (x, y) :: rest, z =>
      H.Adj u x ∧ s(x, y) ∈ M ∧
      u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ u ∉ pathVerts rest ∧
      x ≠ z ∧ x ∉ pathVerts rest ∧
      IsAltPath H (M.erase s(x, y)) y rest z

omit [Fintype V] in
/-- Any simple alternating path with `Nodup (u :: pathVerts p ++ [z])` satisfies `IsAltPath`. -/
lemma isAltPath_of_nodup {H : SimpleGraph V} {M : Finset (Sym2 V)}
    {u z : V} {p : List (V × V)}
    (hadj : AltAdj H u p z)
    (hmem : ∀ xy ∈ p, s(xy.1, xy.2) ∈ M)
    (hnodup : (u :: pathVerts p ++ [z]).Nodup) :
    IsAltPath H M u p z := by
  induction p generalizing M u with
  | nil =>
    exact hadj
  | cons xy rest ih =>
    rcases xy with ⟨x, y⟩
    simp only [AltAdj] at hadj
    simp only [pathVerts_cons, List.cons_append, List.nodup_cons, List.mem_cons,
      List.mem_append, not_or] at hnodup
    rcases hnodup with ⟨⟨hux, huy, hu_rest, huz⟩, ⟨hxy, hx_rest, hxz⟩, hnodup_y⟩
    refine ⟨hadj.1, hmem (x, y) (by simp), hux, huy, huz.1, hu_rest, hxz.1, hx_rest, ?_⟩
    apply ih hadj.2
    · intro ab hab
      refine Finset.mem_erase.mpr ⟨?_, hmem ab (by simp [hab])⟩
      intro heq
      have hxin : x ∈ s(ab.1, ab.2) := by rw [heq]; exact Sym2.mem_mk_left x y
      rw [Sym2.mem_iff] at hxin
      exact hx_rest (mem_pathVerts.mpr ⟨ab, hab, hxin⟩)
    · simpa [List.cons_append] using hnodup_y

/-- Core augmenting-path lemma: flipping `M` along a simple alternating path between
two unmatched vertices `u` and `z` yields a matching `M'` of size `|M| + 1` with
`matchedVerts M' = insert u (insert z (matchedVerts M))`. -/
lemma exists_augment_matching {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching H M) {u z : V} {p : List (V × V)}
    (hu : u ∉ matchedVerts M) (hz : z ∉ matchedVerts M)
    (hp : IsAltPath H M u p z) :
    ∃ M' : Finset (Sym2 V), IsMatching H M' ∧ M'.card = M.card + 1 ∧
      matchedVerts M' = insert u (insert z (matchedVerts M)) := by
  induction p generalizing M u with
  | nil =>
    have hadj : H.Adj u z := hp
    refine ⟨insert s(u, z) M, isMatching_insert hM hadj hu hz, ?_, matchedVerts_insert⟩
    rw [Finset.card_insert_of_notMem (not_mem_of_not_mem_matchedVerts hu)]
  | cons xy rest ih =>
    rcases xy with ⟨x, y⟩
    rcases hp with ⟨hux_adj, hxy_M, hux, huy, huz, _hu_rest, hxz, _hx_rest, hrest⟩
    let M₁ := M.erase s(x, y)
    have hM₁ : IsMatching H M₁ := isMatching_erase hM s(x, y)
    have hmv₁ : matchedVerts M₁ = ((matchedVerts M).erase x).erase y :=
      matchedVerts_erase hM hxy_M
    have hy₁ : y ∉ matchedVerts M₁ := by rw [hmv₁]; simp
    have hz₁ : z ∉ matchedVerts M₁ := by
      rw [hmv₁]
      intro h
      exact hz (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    rcases ih hM₁ hy₁ hz₁ hrest with ⟨M₂, hM₂, hcard₂, hmv₂⟩
    have hxy_ne : x ≠ y := matching_ne hM hxy_M
    have hu₂ : u ∉ matchedVerts M₂ := by
      rw [hmv₂, hmv₁]
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨huy, huz, fun h => hu h.2.2⟩
    have hx₂ : x ∉ matchedVerts M₂ := by
      rw [hmv₂, hmv₁]
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨hxy_ne, hxz, fun h => h.2.1 rfl⟩
    refine ⟨insert s(u, x) M₂, isMatching_insert hM₂ hux_adj hu₂ hx₂, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (not_mem_of_not_mem_matchedVerts hu₂), hcard₂]
      have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨s(x, y), hxy_M⟩
      have hcard₁ : M₁.card = M.card - 1 := Finset.card_erase_of_mem hxy_M
      omega
    · rw [matchedVerts_insert, hmv₂, hmv₁]
      have hxM : x ∈ matchedVerts M := mem_matchedVerts.mpr ⟨s(x, y), hxy_M, Sym2.mem_mk_left x y⟩
      have hyM : y ∈ matchedVerts M := mem_matchedVerts.mpr ⟨s(x, y), hxy_M, Sym2.mem_mk_right x y⟩
      ext w
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hwu : w = u
      · subst hwu; simp
      by_cases hwz : w = z
      · subst hwz; simp
      by_cases hwx : w = x
      · subst hwx; simp [hxM]
      by_cases hwy : w = y
      · subst hwy; simp [hyM]
      simp [hwu, hwz, hwx, hwy]

lemma no_augmenting_path {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatching H M) (hM_max : M.card = matchingNumber H)
    {u z : V} {p : List (V × V)}
    (hu : u ∉ matchedVerts M) (hz : z ∉ matchedVerts M)
    (hp : IsAltPath H M u p z) : False := by
  rcases exists_augment_matching hM hu hz hp with ⟨M', hM', hcard', _⟩
  have hle := card_le_matchingNumber H hM'
  omega

omit [Fintype V] [DecidableEq V] in
/-- Reversing `AltAdj`. -/
lemma altAdj_reverse {H : SimpleGraph V} {u z : V} {p : List (V × V)}
    (h : AltAdj H u p z) : AltAdj H z (p.reverse.map Prod.swap) u := by
  induction p generalizing u with
  | nil => exact H.adj_symm h
  | cons xy rest ih =>
    rcases xy with ⟨x, y⟩
    rcases h with ⟨hux, hrest⟩
    have hrev := ih hrest
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, Prod.swap_prod_mk]
    have go : ∀ (a : V) (q : List (V × V)),
        AltAdj H a q y → AltAdj H a (q ++ [(y, x)]) u := by
      intro a q
      induction q generalizing a with
      | nil =>
        intro hay
        exact ⟨hay, H.adj_symm hux⟩
      | cons ab qs ihq =>
        rcases ab with ⟨a₁, b₁⟩
        intro hq
        exact ⟨hq.1, ihq b₁ hq.2⟩
    exact go z (rest.reverse.map Prod.swap) hrev

omit [Fintype V] [DecidableEq V] in
lemma altAdj_append {H : SimpleGraph V} {u z : V} {p q : List (V × V)}
    {a b : V} (hp : AltAdj H u p a) (hq : AltAdj H b q z) :
    AltAdj H u (p ++ (a, b) :: q) z := by
  induction p generalizing u with
  | nil => exact ⟨hp, hq⟩
  | cons xy rest ih =>
    rcases xy with ⟨x, y⟩
    exact ⟨hp.1, ih hp.2⟩

omit [Fintype V] [DecidableEq V] in
lemma mem_pathVerts_reverse_swap {p : List (V × V)} {v : V} :
    v ∈ pathVerts (p.reverse.map Prod.swap) ↔ v ∈ pathVerts p := by
  simp only [mem_pathVerts, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, h | h⟩
    · exact ⟨(a, b), hab, Or.inr h⟩
    · exact ⟨(a, b), hab, Or.inl h⟩
  · rintro ⟨⟨a, b⟩, hab, h | h⟩
    · exact ⟨(b, a), ⟨(a, b), hab, rfl⟩, Or.inr h⟩
    · exact ⟨(b, a), ⟨(a, b), hab, rfl⟩, Or.inl h⟩

omit [Fintype V] [DecidableEq V] in
lemma nodup_pathVerts_reverse_swap {p : List (V × V)} (h : (pathVerts p).Nodup) :
    (pathVerts (p.reverse.map Prod.swap)).Nodup := by
  induction p with
  | nil => simp
  | cons xy rest ih =>
    rcases xy with ⟨x, y⟩
    simp only [pathVerts_cons, List.nodup_cons, List.mem_cons, not_or] at h
    rcases h with ⟨⟨hxy, hx_rest⟩, hy_rest, hnodup_rest⟩
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      Prod.swap_prod_mk, pathVerts_append, pathVerts_cons, pathVerts_nil]
    rw [List.nodup_append]
    refine ⟨ih hnodup_rest, ?_, ?_⟩
    · simp [Ne.symm hxy]
    · intro a ha b hb hab
      subst hab
      rw [mem_pathVerts_reverse_swap] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hy_rest ha
      · exact hx_rest ha

end AlternatingPaths

section KeyLemmaProof

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Key Lemma**: If `H` has no isolated vertices and `I` is an independent set whose
vertices all have degree `≥ 2`, then there exists `D` with `|D| ≤ m(H)` 1-dominating `V \ I`
and 2-dominating `I`. -/
theorem key_lemma (H : SimpleGraph V) [DecidableRel H.Adj]
    (I : Finset V)
    (hNoIso : ∀ v : V, ∃ w : V, H.Adj v w)
    (hI_ind : ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v)
    (hI_deg : ∀ u ∈ I, 2 ≤ H.degree u) :
    ∃ D : Finset V, D.card ≤ matchingNumber H ∧
      (∀ v : V, v ∉ D → v ∉ I → 1 ≤ (H.neighborFinset v ∩ D).card) ∧
      (∀ u ∈ I, u ∉ D → 2 ≤ (H.neighborFinset u ∩ D).card) := by
  classical
  -- Step 1: Choose a maximum matching `M` maximizing `|matchedVerts M ∩ I|`.
  let maxMatchings : Finset (Finset (Sym2 V)) :=
    Finset.univ.filter (fun M => IsMatching H M ∧ M.card = matchingNumber H)
  have hmax_ne : maxMatchings.Nonempty := by
    rcases exists_max_matching H with ⟨M₀, hM₀, hcard₀⟩
    exact ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM₀, hcard₀⟩⟩
  rcases Finset.exists_max_image maxMatchings (fun M => (matchedVerts M ∩ I).card) hmax_ne with
    ⟨M, hM_mem, hM_Imax⟩
  have hM_spec := Finset.mem_filter.mp hM_mem
  have hM : IsMatching H M := hM_spec.2.1
  have hM_max : M.card = matchingNumber H := hM_spec.2.2
  have hM_Iopt : ∀ M' : Finset (Sym2 V), IsMatching H M' → M'.card = matchingNumber H →
      (matchedVerts M' ∩ I).card ≤ (matchedVerts M ∩ I).card := by
    intro M' hM' hcard'
    exact hM_Imax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM', hcard'⟩)

  -- Matching partner function.
  let partner : V → V := fun v =>
    if h : ∃ w, s(v, w) ∈ M then Classical.choose h else v
  have partner_mem : ∀ {v : V}, v ∈ matchedVerts M → s(v, partner v) ∈ M := by
    intro v hv
    have hex : ∃ w, s(v, w) ∈ M := mem_matchedVerts_iff_exists_pair.mp hv
    simp only [partner, dif_pos hex]
    exact Classical.choose_spec hex
  have partner_eq : ∀ {v w : V}, s(v, w) ∈ M → partner v = w := by
    intro v w hvw
    have hv : v ∈ matchedVerts M := mem_matchedVerts_iff_exists_pair.mpr ⟨w, hvw⟩
    exact matching_partner_unique hM (partner_mem hv) hvw
  have partner_partner : ∀ {v : V}, v ∈ matchedVerts M → partner (partner v) = v := by
    intro v hv
    have h1 : s(v, partner v) ∈ M := partner_mem hv
    have h2 : s(partner v, v) ∈ M := by rwa [Sym2.eq_swap]
    exact partner_eq h2
  have partner_matched : ∀ {v : V}, v ∈ matchedVerts M → partner v ∈ matchedVerts M := by
    intro v hv
    exact mem_matchedVerts.mpr ⟨s(v, partner v), partner_mem hv, Sym2.mem_mk_right v _⟩
  have partner_adj : ∀ {v : V}, v ∈ matchedVerts M → H.Adj v (partner v) := by
    intro v hv
    exact matching_adj hM (partner_mem hv)
  have partner_ne : ∀ {v : V}, v ∈ matchedVerts M → partner v ≠ v := by
    intro v hv
    exact (matching_ne hM (partner_mem hv)).symm
  have partner_not_I : ∀ {v : V}, v ∈ matchedVerts M → v ∈ I → partner v ∉ I := by
    intro v hv hvI hpI
    exact hI_ind v hvI (partner v) hpI (partner_adj hv)

  -- Helper: transversal of M has cardinality `M.card`.
  have card_transversal : ∀ D : Finset V, D ⊆ matchedVerts M →
      (∀ v ∈ matchedVerts M, v ∈ D ↔ partner v ∉ D) → D.card = M.card := by
    intro D hD_sub hD_ex
    apply Finset.card_bij (fun v _ => s(v, partner v))
    · intro v hv
      exact partner_mem (hD_sub hv)
    · intro v₁ hv₁ v₂ hv₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exfalso
        have hpv₂ : partner v₂ ∉ D := (hD_ex v₂ (hD_sub hv₂)).mp hv₂
        exact hpv₂ (h1 ▸ hv₁)
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have haM : a ∈ matchedVerts M := mem_matchedVerts_iff_exists_pair.mpr ⟨b, he⟩
        have hpa : partner a = b := partner_eq he
        by_cases haD : a ∈ D
        · exact ⟨a, haD, by rw [hpa]⟩
        · have hbD : b ∈ D := by
            rw [← hpa]
            by_contra hbnot
            exact haD ((hD_ex a haM).mpr hbnot)
          have hpb : partner b = a := by rw [← hpa]; exact partner_partner haM
          exact ⟨b, hbD, by rw [hpb, Sym2.eq_swap]⟩

  -- Unmatched sets.
  let U : Finset V := Finset.univ \ matchedVerts M
  let U_I : Finset V := U ∩ I
  let U_S : Finset V := U \ I

  -- Helper: no I-shifting path.
  have no_I_shift : ∀ {u z : V} {p : List (V × V)},
      u ∈ U_I → z ∈ matchedVerts M → partner z ∉ I →
      z ∉ pathVerts p → partner z ∉ pathVerts p →
      IsAltPath H M u p z → False := by
    intro u z p huI hzM hpwI hz_np hpw_np hp
    have hu_notM : u ∉ matchedVerts M := (Finset.mem_sdiff.mp (Finset.mem_inter.mp huI).1).2
    have hu_I : u ∈ I := (Finset.mem_inter.mp huI).2
    let w := partner z
    have hzw : s(z, w) ∈ M := partner_mem hzM
    -- Show `IsAltPath H (M.erase s(z, w)) u p z`.
    have hp_erase : ∀ (M₀ : Finset (Sym2 V)) (a : V) (q : List (V × V)),
        IsAltPath H M₀ a q z → z ∉ pathVerts q → w ∉ pathVerts q →
        IsAltPath H (M₀.erase s(z, w)) a q z := by
      intro M₀ a q
      induction q generalizing M₀ a with
      | nil =>
        intro h _ _
        exact h
      | cons xy rest ih =>
        rcases xy with ⟨x, y⟩
        rintro ⟨hax, hxyM₀, hax_ne, hay_ne, haz_ne, ha_rest, hxz_ne, hx_rest, hrest⟩ hz_q hw_q
        simp only [pathVerts_cons, List.mem_cons, not_or] at hz_q hw_q
        have hxy_ne_zw : s(x, y) ≠ s(z, w) := by
          intro heq
          have hzin : z ∈ s(x, y) := by rw [heq]; exact Sym2.mem_mk_left z w
          rw [Sym2.mem_iff] at hzin
          rcases hzin with rfl | rfl
          · exact hz_q.1 rfl
          · exact hz_q.2.1 rfl
        refine ⟨hax, Finset.mem_erase.mpr ⟨hxy_ne_zw, hxyM₀⟩, hax_ne, hay_ne, haz_ne, ha_rest,
          hxz_ne, hx_rest, ?_⟩
        rw [Finset.erase_right_comm]
        exact ih (M₀.erase s(x, y)) y hrest hz_q.2.2 hw_q.2.2
    have hp' := hp_erase M u p hp hz_np hpw_np
    let M₁ := M.erase s(z, w)
    have hM₁ : IsMatching H M₁ := isMatching_erase hM s(z, w)
    have hmv₁ : matchedVerts M₁ = ((matchedVerts M).erase z).erase w :=
      matchedVerts_erase hM hzw
    have hu₁ : u ∉ matchedVerts M₁ := by
      rw [hmv₁]; intro h; exact hu_notM (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hz₁ : z ∉ matchedVerts M₁ := by rw [hmv₁]; simp
    rcases exists_augment_matching hM₁ hu₁ hz₁ hp' with ⟨M', hM', hcard', hmv'⟩
    have hM'_card : M'.card = matchingNumber H := by
      have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨s(z, w), hzw⟩
      have h1 : M₁.card = M.card - 1 := Finset.card_erase_of_mem hzw
      omega
    have hI_eq : matchedVerts M' ∩ I = insert u (matchedVerts M ∩ I) := by
      ext v
      simp only [Finset.mem_inter, hmv', hmv₁, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | rfl | ⟨_, _, hvM⟩, hvI⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzM, hvI⟩
        · exact Or.inr ⟨hvM, hvI⟩
      · rintro (rfl | ⟨hvM, hvI⟩)
        · exact ⟨Or.inl rfl, hu_I⟩
        · by_cases hvz : v = z
          · subst hvz; exact ⟨Or.inr (Or.inl rfl), hvI⟩
          · have hvw : v ≠ w := fun h => hpwI (by change w ∈ I; rw [← h]; exact hvI)
            exact ⟨Or.inr (Or.inr ⟨hvw, hvz, hvM⟩), hvI⟩
    have hu_not_in : u ∉ matchedVerts M ∩ I := fun h => hu_notM (Finset.mem_inter.mp h).1
    have hcard_inc : (matchedVerts M' ∩ I).card = (matchedVerts M ∩ I).card + 1 := by
      rw [hI_eq, Finset.card_insert_of_notMem hu_not_in]
    have hopt := hM_Iopt M' hM' hM'_card
    omega

  -- =========================================================================
  -- Step 2: Pass 1 — alternating walks from U_I.
  -- =========================================================================
  -- Define `IsP1Walk u₀ p z`: a walk from `u₀ ∈ U_I` through `M_SI`-pairs to `z`.
  let IsP1Walk : V → List (V × V) → V → Prop := fun u₀ p z =>
    u₀ ∈ U_I ∧ AltAdj H u₀ p z ∧
    ∀ xy ∈ p, xy.1 ∈ matchedVerts M ∧ xy.2 = partner xy.1 ∧ xy.2 ∈ I

  let ReachI : V → Prop := fun z => ∃ u₀ p, IsP1Walk u₀ p z

  -- Shortest walk from `U_I` to `z` is simple!
  have exists_simple_P1 : ∀ {z : V}, ReachI z →
      ∃ u₀ p, IsP1Walk u₀ p z ∧ (u₀ :: pathVerts p ++ [z]).Nodup ∧
        ∀ xy ∈ p, ReachI xy.1 := by
    intro z hz
    have hex_len : ∃ k : ℕ, ∃ u₀ p, p.length = k ∧ IsP1Walk u₀ p z := by
      rcases hz with ⟨u₀, p, hp⟩
      exact ⟨p.length, u₀, p, rfl, hp⟩
    let k := Nat.find hex_len
    have hk_spec : ∃ u₀ p, p.length = k ∧ IsP1Walk u₀ p z := Nat.find_spec hex_len
    have hk_min : ∀ k' < k, ¬ ∃ u₀ p, p.length = k' ∧ IsP1Walk u₀ p z :=
      fun k' hk' => Nat.find_min hex_len hk'
    rcases hk_spec with ⟨u₀, p, hplen, hu₀_UI, hadj_p, hpairs_p⟩

    -- Helper: prefix/subpath extraction for AltAdj.
    have altAdj_split : ∀ {a c : V} {p₁ p₂ : List (V × V)} {x y : V},
        AltAdj H a (p₁ ++ (x, y) :: p₂) c → AltAdj H a p₁ x ∧ AltAdj H y p₂ c := by
      intro a c p₁ p₂ x y
      induction p₁ generalizing a with
      | nil => intro h; exact h
      | cons ab rest ih =>
        rcases ab with ⟨a₁, b₁⟩
        intro h
        rcases ih h.2 with ⟨h1, h2⟩
        exact ⟨⟨h.1, h1⟩, h2⟩
    have altAdj_glue : ∀ {a c : V} {p₁ p₂ : List (V × V)} {x y : V},
        AltAdj H a p₁ x → AltAdj H y p₂ c → AltAdj H a (p₁ ++ (x, y) :: p₂) c :=
      fun h1 h2 => altAdj_append h1 h2

    -- Every `x` in `p` is `ReachI x` (by prefix).
    have hreach_p : ∀ xy ∈ p, ReachI xy.1 := by
      intro xy hxy
      rcases List.append_of_mem hxy with ⟨p₁, p₂, rfl⟩
      rcases xy with ⟨x, y⟩
      have hsp := altAdj_split hadj_p
      refine ⟨u₀, p₁, hu₀_UI, hsp.1, ?_⟩
      intro ab hab
      exact hpairs_p ab (by simp [hab])

    -- In any `IsP1Walk`, the endpoint `z` is NOT in `I` (adjacent to an `I`-vertex!).
    have end_not_I : ∀ {a c : V} {q : List (V × V)},
        a ∈ I → AltAdj H a q c → (∀ xy ∈ q, xy.2 ∈ I) → c ∉ I := by
      intro a c q
      induction q generalizing a with
      | nil =>
        intro haI hac _ hcI
        exact hI_ind a haI c hcI hac
      | cons xy rest ih =>
        intro _ hq hqI
        exact ih (hqI xy (by simp)) hq.2 (fun ab hab => hqI ab (by simp [hab]))

    have hu₀_I : u₀ ∈ I := (Finset.mem_inter.mp hu₀_UI).2
    have hu₀_notM : u₀ ∉ matchedVerts M := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu₀_UI).1).2
    have hz_notI : z ∉ I := end_not_I hu₀_I hadj_p (fun xy h => (hpairs_p xy h).2.2)

    -- Every `xy ∈ p` has `xy.1 ∉ I` (since `xy.2 = partner xy.1 ∈ I` and `I` independent!).
    have hx_notI : ∀ xy ∈ p, xy.1 ∉ I := by
      intro xy hxy hxI
      have h1 := hpairs_p xy hxy
      exact partner_not_I h1.1 hxI (h1.2.1 ▸ h1.2.2)

    -- Show `(u₀ :: pathVerts p ++ [z]).Nodup` by ruling out any duplicate via `hk_min`.
    have hnodup : (u₀ :: pathVerts p ++ [z]).Nodup := by
      -- First show `(pathVerts p).Nodup`, `u₀ ∉ pathVerts p`, `z ∉ pathVerts p`, `u₀ ≠ z`.
      have hu₀_ne_z : u₀ ≠ z := fun h => hz_notI (h ▸ hu₀_I)
      have hu₀_np : u₀ ∉ pathVerts p := by
        intro hmem
        rcases mem_pathVerts.mp hmem with ⟨xy, hxy, rfl | rfl⟩
        · exact hu₀_notM (hpairs_p xy hxy).1
        · exact hu₀_notM ((hpairs_p xy hxy).2.1 ▸ partner_matched (hpairs_p xy hxy).1)
      have hz_np : z ∉ pathVerts p := by
        intro hmem
        rcases mem_pathVerts.mp hmem with ⟨xy, hxy, hzx | hzy⟩
        · rcases List.append_of_mem hxy with ⟨p₁, p₂, hp_eq⟩
          rw [hp_eq] at hadj_p hplen hpairs_p
          rcases xy with ⟨x, y⟩
          dsimp at hzx; subst hzx
          have hsp := altAdj_split hadj_p
          have hlt : p₁.length < k := by rw [← hplen]; simp
          exact hk_min p₁.length hlt ⟨u₀, p₁, rfl, hu₀_UI, hsp.1,
            fun ab hab => hpairs_p ab (by simp [hab])⟩
        · exact hz_notI (hzy ▸ (hpairs_p xy hxy).2.2)
      have hp_nodup : (pathVerts p).Nodup := by
        -- Prove no repeated vertex in `pathVerts p`.
        -- Split at any duplicate!
        by_contra hdup
        have hnot_pair : ∃ p₁ p₂ p₃ : List (V × V), ∃ a b : V × V,
            p = p₁ ++ a :: p₂ ++ b :: p₃ ∧ (a.1 = b.1 ∨ a.2 = b.2) := by
          -- Induction on p to find the repeated vertex between two pairs.
          have go : ∀ (q : List (V × V)),
              (∀ xy ∈ q, xy.1 ∉ I ∧ xy.2 ∈ I) →
              ¬ (pathVerts q).Nodup →
              ∃ q₁ q₂ q₃ a b, q = q₁ ++ a :: q₂ ++ b :: q₃ ∧ (a.1 = b.1 ∨ a.2 = b.2) := by
            intro q
            induction q with
            | nil => intro _ h; exact False.elim (h List.nodup_nil)
            | cons xy rest ih =>
              intro hI_q hnd
              rcases xy with ⟨x, y⟩
              have hxy_I := hI_q (x, y) (by simp)
              have hxy_ne : x ≠ y := fun h => hxy_I.1 (h ▸ hxy_I.2)
              simp only [pathVerts_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
              by_cases hx_in : x ∈ pathVerts rest
              · rcases mem_pathVerts.mp hx_in with ⟨ab, hab, hxab | hxab⟩
                · rcases List.append_of_mem hab with ⟨q₂, q₃, rfl⟩
                  exact ⟨[], q₂, q₃, (x, y), ab, by simp, Or.inl hxab⟩
                · exact False.elim (hxy_I.1 (hxab ▸ (hI_q ab (by simp [hab])).2))
              · by_cases hy_in : y ∈ pathVerts rest
                · rcases mem_pathVerts.mp hy_in with ⟨ab, hab, hyab | hyab⟩
                  · exact False.elim ((hI_q ab (by simp [hab])).1 (hyab ▸ hxy_I.2))
                  · rcases List.append_of_mem hab with ⟨q₂, q₃, rfl⟩
                    exact ⟨[], q₂, q₃, (x, y), ab, by simp, Or.inr hyab⟩
                · have hrest_nd : ¬ (pathVerts rest).Nodup := by
                    intro hr
                    exact hnd ⟨⟨hxy_ne, hx_in⟩, hy_in, hr⟩
                  rcases ih (fun ab hab => hI_q ab (by simp [hab])) hrest_nd with
                    ⟨q₁, q₂, q₃, a, b, hq, heq⟩
                  exact ⟨(x, y) :: q₁, q₂, q₃, a, b, by simp [hq], heq⟩
          exact go p (fun xy hxy => ⟨hx_notI xy hxy, (hpairs_p xy hxy).2.2⟩) hdup
        rcases hnot_pair with ⟨p₁, p₂, p₃, ⟨a₁, a₂⟩, ⟨b₁, b₂⟩, hp_eq, hab⟩
        have ha_mem : (a₁, a₂) ∈ p := by rw [hp_eq]; simp
        have hb_mem : (b₁, b₂) ∈ p := by rw [hp_eq]; simp
        have ha_spec := hpairs_p (a₁, a₂) ha_mem
        have hb_spec := hpairs_p (b₁, b₂) hb_mem
        dsimp only at ha_spec hb_spec hab
        have ha1_eq_b1 : a₁ = b₁ ∧ a₂ = b₂ := by
          rcases hab with h1 | h2
          · exact ⟨h1, by rw [ha_spec.2.1, hb_spec.2.1, h1]⟩
          · have h1 : a₁ = b₁ := by
              have hpa : partner a₂ = a₁ := by rw [ha_spec.2.1]; exact partner_partner ha_spec.1
              have hpb : partner b₂ = b₁ := by rw [hb_spec.2.1]; exact partner_partner hb_spec.1
              rw [← hpa, ← hpb, h2]
            exact ⟨h1, h2⟩
        rcases ha1_eq_b1 with ⟨rfl, rfl⟩
        -- Short-circuit: `p₁ ++ (a₁, a₂) :: p₃` is strictly shorter!
        rw [hp_eq] at hadj_p hplen hpairs_p
        have hadj_p' : AltAdj H u₀ (p₁ ++ (a₁, a₂) :: (p₂ ++ (a₁, a₂) :: p₃)) z := by
          simpa [List.append_assoc] using hadj_p
        have hsp1 := altAdj_split hadj_p'
        have hsp2 := altAdj_split hsp1.2
        have hadj_short : AltAdj H u₀ (p₁ ++ (a₁, a₂) :: p₃) z :=
          altAdj_glue hsp1.1 hsp2.2
        have hlt : (p₁ ++ (a₁, a₂) :: p₃).length < k := by
          rw [← hplen]; simp; omega
        exact hk_min (p₁ ++ (a₁, a₂) :: p₃).length hlt
          ⟨u₀, p₁ ++ (a₁, a₂) :: p₃, rfl, hu₀_UI, hadj_short, by
            intro xy hxy
            apply hpairs_p xy
            simp only [List.mem_append, List.mem_cons] at hxy ⊢
            rcases hxy with h | rfl | h
            · simp [h]
            · simp
            · simp [h]⟩
      rw [List.cons_append, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp [hu₀_np, hu₀_ne_z]
      · rw [List.nodup_append]
        refine ⟨hp_nodup, List.nodup_singleton z, ?_⟩
        intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        subst hb; subst hab
        exact hz_np ha

    exact ⟨u₀, p, ⟨hu₀_UI, hadj_p, hpairs_p⟩, hnodup, hreach_p⟩

  -- Define `P₁ = {z | ReachI z}` and prove its key properties!
  let P₁ : Finset V := Finset.univ.filter ReachI

  have P1_props : ∀ z ∈ P₁, z ∉ I ∧ z ∈ matchedVerts M ∧ partner z ∈ I := by
    intro z hzP
    have hzR : ReachI z := (Finset.mem_filter.mp hzP).2
    rcases exists_simple_P1 hzR with ⟨u₀, p, ⟨hu₀_UI, hadj_p, hpairs_p⟩, hnodup, _⟩
    have hu₀_notM : u₀ ∉ matchedVerts M := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu₀_UI).1).2
    have hu₀_I : u₀ ∈ I := (Finset.mem_inter.mp hu₀_UI).2
    have hp_mem : ∀ xy ∈ p, s(xy.1, xy.2) ∈ M := fun xy hxy => by
      have h := hpairs_p xy hxy
      rw [h.2.1]; exact partner_mem h.1
    have hp_alt : IsAltPath H M u₀ p z := isAltPath_of_nodup hadj_p hp_mem hnodup
    have hz_notI : z ∉ I := by
      have go : ∀ {a c : V} {q : List (V × V)},
          a ∈ I → AltAdj H a q c → (∀ xy ∈ q, xy.2 ∈ I) → c ∉ I := by
        intro a c q
        induction q generalizing a with
        | nil => intro haI hac _ hcI; exact hI_ind a haI c hcI hac
        | cons xy rest ih =>
          intro _ hq hqI
          exact ih (hqI xy (by simp)) hq.2 (fun ab hab => hqI ab (by simp [hab]))
      exact go hu₀_I hadj_p (fun xy h => (hpairs_p xy h).2.2)
    have hz_M : z ∈ matchedVerts M := by
      by_contra hz_notM
      exact no_augmenting_path hM hM_max hu₀_notM hz_notM hp_alt
    have hpz_I : partner z ∈ I := by
      by_contra hpz_notI
      have hz_np : z ∉ pathVerts p := by
        rw [List.cons_append, List.nodup_cons, List.nodup_append] at hnodup
        intro hmem
        exact hnodup.2.2.2 z hmem z (by simp) rfl
      have hpz_np : partner z ∉ pathVerts p := by
        intro hmem
        rcases mem_pathVerts.mp hmem with ⟨xy, hxy, h1 | h2⟩
        · have h := hpairs_p xy hxy
          have hzeq : z = xy.2 := by rw [h.2.1, ← h1]; exact (partner_partner hz_M).symm
          exact hz_notI (hzeq ▸ h.2.2)
        · exact hpz_notI (h2 ▸ (hpairs_p xy hxy).2.2)
      exact no_I_shift hu₀_UI hz_M hpz_notI hz_np hpz_np hp_alt
    exact ⟨hz_notI, hz_M, hpz_I⟩

  have P1_of_UI : ∀ u ∈ U_I, ∀ z, H.Adj u z → z ∈ P₁ := by
    intro u hu z hadj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, [], hu, hadj, by simp⟩

  have P1_of_partner : ∀ x ∈ P₁, ∀ z, H.Adj (partner x) z → z ∈ P₁ := by
    intro x hxP z hadj
    have hxR : ReachI x := (Finset.mem_filter.mp hxP).2
    have hxp := P1_props x hxP
    rcases hxR with ⟨u₀, p, hu₀_UI, hadj_p, hpairs_p⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, p ++ [(x, partner x)], hu₀_UI, ?_, ?_⟩
    · exact altAdj_append hadj_p hadj
    · intro xy hxy
      simp only [List.mem_append, List.mem_singleton] at hxy
      rcases hxy with h | rfl
      · exact hpairs_p xy h
      · exact ⟨hxp.2.1, rfl, hxp.2.2⟩

  -- =========================================================================
  -- Step 3: Pass 2 — ValidState, Initialization, and Step Lemma.
  -- =========================================================================
  -- A valid alternating path certificate for a locked vertex `z ∈ L`.
  let HasPath (L : Finset V) (z : V) : Prop :=
    ∃ u₀ : V, ∃ p : List (V × V),
      u₀ ∉ matchedVerts M ∧
      (u₀ ∉ I → ∃ d ∈ L, H.Adj u₀ d) ∧
      AltAdj H u₀ p z ∧
      (u₀ :: pathVerts p ++ [z]).Nodup ∧
      ∀ xy ∈ p, xy.1 ∈ L ∧ xy.2 = partner xy.1 ∧ xy.2 ∈ I

  -- Monotonicity of `HasPath` when `L ⊆ L'`.
  have hasPath_mono : ∀ {L L' : Finset V}, L ⊆ L' → ∀ {z : V}, HasPath L z → HasPath L' z := by
    intro L L' hsub z ⟨u₀, p, hu₀, hdom, hadj, hnd, hpairs⟩
    refine ⟨u₀, p, hu₀, ?_, hadj, hnd, ?_⟩
    · intro hu₀_notI
      rcases hdom hu₀_notI with ⟨d, hdL, hd_adj⟩
      exact ⟨d, hsub hdL, hd_adj⟩
    · intro xy hxy
      have h := hpairs xy hxy
      exact ⟨hsub h.1, h.2.1, h.2.2⟩

  -- The Pass-2 maintained invariant `ValidState D L`.
  let ValidState (D L : Finset V) : Prop :=
    D ⊆ matchedVerts M ∧
    (∀ v ∈ matchedVerts M, v ∈ D ↔ partner v ∉ D) ∧
    L ⊆ D \ I ∧
    (∀ x ∈ D, x ∉ I → partner x ∈ I → x ∈ L) ∧
    (∀ u ∈ U_I, ∀ z, H.Adj u z → z ∈ L) ∧
    (∀ y ∈ I, y ∈ matchedVerts M → y ∉ D → 2 ≤ (H.neighborFinset y ∩ L).card) ∧
    (∀ v ∈ matchedVerts M, v ∉ I → partner v ∉ I →
      (∃ s ∈ U_S, H.Adj s v) → v ∈ L ∨ partner v ∈ L) ∧
    (∀ z ∈ L, HasPath L z)

  -- Construct the initial valid state `(D₀, L₀)`.
  -- For each `e ∈ M_SS` where at least one endpoint touches `U_S`, we pick a canonical
  -- touching endpoint; otherwise we pick a canonical endpoint of `e`.
  -- Even simpler: use an arbitrary linear order on `V` via `Fintype.equivFin V`!
  let ord : V → ℕ := fun v => (Fintype.equivFin V v).val
  have ord_inj : Function.Injective ord := fun a b h =>
    (Fintype.equivFin V).injective (Fin.ext h)
  let touchesUS : V → Prop := fun v => ∃ s ∈ U_S, H.Adj s v

  let chosenSS : V → Prop := fun v =>
    v ∈ matchedVerts M ∧ v ∉ I ∧ partner v ∉ I ∧
    ((touchesUS v ∧ (¬ touchesUS (partner v) ∨ ord v < ord (partner v))) ∨
     (¬ touchesUS v ∧ ¬ touchesUS (partner v) ∧ ord v < ord (partner v)))

  let D₀ : Finset V :=
    Finset.univ.filter (fun v =>
      v ∈ matchedVerts M ∧
      ((v ∈ I ∧ partner v ∉ P₁) ∨
       (v ∉ I ∧ partner v ∈ I ∧ v ∈ P₁) ∨
       chosenSS v))

  let L₀ : Finset V :=
    P₁ ∪ Finset.univ.filter (fun v => chosenSS v ∧ touchesUS v)

  have hInit : ValidState D₀ L₀ := by
    have hSS_exact : ∀ v ∈ matchedVerts M, v ∉ I → partner v ∉ I →
        (chosenSS v ↔ ¬ chosenSS (partner v)) := by
      intro v hvM hvI hpvI
      have hne : ord v ≠ ord (partner v) := fun h => partner_ne hvM (ord_inj h).symm
      have hpp := partner_partner hvM
      have hpM := partner_matched hvM
      simp only [chosenSS, hvM, hpM, hvI, hpvI, hpp, true_and, not_false_eq_true]
      by_cases h1 : touchesUS v <;> by_cases h2 : touchesUS (partner v) <;>
        simp [h1, h2] <;> omega
    have hD0_sub : D₀ ⊆ matchedVerts M := by
      intro v hv
      exact (Finset.mem_filter.mp hv).2.1
    have hD0_exact : ∀ v ∈ matchedVerts M, v ∈ D₀ ↔ partner v ∉ D₀ := by
      intro v hvM
      have hpM := partner_matched hvM
      have hpp := partner_partner hvM
      simp only [D₀, Finset.mem_filter, Finset.mem_univ, true_and, hvM, hpM, hpp]
      by_cases hvI : v ∈ I
      · have hpvI : partner v ∉ I := partner_not_I hvM hvI
        simp [hvI, hpvI, hpp, chosenSS]
      · by_cases hpvI : partner v ∈ I
        · simp [hvI, hpvI, hpp, chosenSS]
        · have hss := hSS_exact v hvM hvI hpvI
          simp [hvI, hpvI, hss]
    have hL0_sub : L₀ ⊆ D₀ \ I := by
      intro v hv
      rw [Finset.mem_sdiff]
      rw [Finset.mem_union] at hv
      rcases hv with hvP | hvSS
      · have hp := P1_props v hvP
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1,
          Or.inr (Or.inl ⟨hp.1, hp.2.2, hvP⟩)⟩, hp.1⟩
      · have h := (Finset.mem_filter.mp hvSS).2
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.1,
          Or.inr (Or.inr h.1)⟩, h.1.2.1⟩
    have hSI_lock0 : ∀ x ∈ D₀, x ∉ I → partner x ∈ I → x ∈ L₀ := by
      intro x hxD hxI hpxI
      have h := (Finset.mem_filter.mp hxD).2.2
      rcases h with ⟨hI, _⟩ | ⟨_, _, hxP⟩ | hss
      · exact False.elim (hxI hI)
      · exact Finset.mem_union_left _ hxP
      · exact False.elim (hss.2.2.1 hpxI)
    have hUI_dom0 : ∀ u ∈ U_I, ∀ z, H.Adj u z → z ∈ L₀ := by
      intro u hu z hadj
      exact Finset.mem_union_left _ (P1_of_UI u hu z hadj)
    have hI_dom0 : ∀ y ∈ I, y ∈ matchedVerts M → y ∉ D₀ →
        2 ≤ (H.neighborFinset y ∩ L₀).card := by
      intro y hyI hyM hy_notD
      have hpy_D : partner y ∈ D₀ := by
        by_contra h
        exact hy_notD ((hD0_exact y hyM).mpr h)
      have hpy_notI : partner y ∉ I := partner_not_I hyM hyI
      have hpy_P : partner y ∈ P₁ := by
        have h := (Finset.mem_filter.mp hpy_D).2.2
        rcases h with ⟨hI, _⟩ | ⟨_, _, hP⟩ | hss
        · exact False.elim (hpy_notI hI)
        · exact hP
        · exact False.elim (hss.2.2.1 (by rw [partner_partner hyM]; exact hyI))
      -- Every neighbor of `y = partner (partner y)` lies in `P₁ ⊆ L₀`!
      have hsub : H.neighborFinset y ⊆ H.neighborFinset y ∩ L₀ := by
        intro z hz
        refine Finset.mem_inter.mpr ⟨hz, Finset.mem_union_left _ ?_⟩
        have hadj : H.Adj (partner (partner y)) z := by
          rw [partner_partner hyM]
          exact (SimpleGraph.mem_neighborFinset H y z).mp hz
        exact P1_of_partner (partner y) hpy_P z hadj
      calc 2 ≤ H.degree y := hI_deg y hyI
        _ = (H.neighborFinset y).card := (H.card_neighborFinset_eq_degree (v := y)).symm
        _ ≤ (H.neighborFinset y ∩ L₀).card := Finset.card_le_card hsub
    have hSS_lock0 : ∀ v ∈ matchedVerts M, v ∉ I → partner v ∉ I →
        (∃ s ∈ U_S, H.Adj s v) → v ∈ L₀ ∨ partner v ∈ L₀ := by
      intro v hvM hvI hpvI ht
      by_cases hcv : chosenSS v
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv, ht⟩))
      · have hcp : chosenSS (partner v) := (hSS_exact v hvM hvI hpvI).not.mp hcv |> not_not.mp
        -- Since `touchesUS v` and `¬ chosenSS v`, `touchesUS (partner v)` MUST hold!
        have htp : touchesUS (partner v) := by
          by_contra hntp
          exact hcv ⟨hvM, hvI, hpvI, Or.inl ⟨ht, Or.inl hntp⟩⟩
        exact Or.inr (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp, htp⟩))
    have hL0_path : ∀ z ∈ L₀, HasPath L₀ z := by
      intro z hzL
      rw [Finset.mem_union] at hzL
      rcases hzL with hzP | hzSS
      · have hzR : ReachI z := (Finset.mem_filter.mp hzP).2
        rcases exists_simple_P1 hzR with ⟨u₀, p, ⟨hu₀_UI, hadj_p, hpairs_p⟩, hnodup, hreach_p⟩
        refine ⟨u₀, p, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu₀_UI).1).2, ?_, hadj_p, hnodup, ?_⟩
        · intro hu₀_notI
          exact False.elim (hu₀_notI (Finset.mem_inter.mp hu₀_UI).2)
        · intro xy hxy
          have h := hpairs_p xy hxy
          exact ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_p xy hxy⟩),
            h.2.1, h.2.2⟩
      · have h := (Finset.mem_filter.mp hzSS).2
        rcases h.2 with ⟨s, hsUS, hs_adj⟩
        have hs_notM : s ∉ matchedVerts M := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hsUS).1).2
        have hsz_ne : s ≠ z := fun heq => hs_notM (heq ▸ h.1.1)
        refine ⟨s, [], hs_notM, ?_, hs_adj, ?_, by simp⟩
        · intro _
          exact ⟨z, Finset.mem_union_right _ hzSS, hs_adj⟩
        · simp [hsz_ne]
    exact ⟨hD0_sub, hD0_exact, hL0_sub, hSI_lock0, hUI_dom0, hI_dom0, hSS_lock0, hL0_path⟩

  -- =========================================================================
  -- Step 4: Pass 2 Step Lemma — given a ValidState `(D_old, L_old)` and an
  -- undominated `s ∈ U_S`, produce a new ValidState `(D', L')` with `L_old.card < L'.card`.
  -- =========================================================================
  have pass2_step : ∀ D_old L_old : Finset V, ValidState D_old L_old →
      ∀ s ∈ U_S, (∀ d ∈ D_old, ¬ H.Adj s d) →
      ∃ D' L' : Finset V, ValidState D' L' ∧ L_old.card < L'.card := by
    intro D_old L_old hSt s hsUS hs_undom
    rcases hSt with ⟨hDo_sub, hDo_exact, hLo_sub, hSIo, hUIo, hIo, hSSo, hPatho⟩
    have hs_notM : s ∉ matchedVerts M := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hsUS).1).2
    have hs_notI : s ∉ I := (Finset.mem_sdiff.mp hsUS).2
    have hLo_D : L_old ⊆ D_old := fun v hv => (Finset.mem_sdiff.mp (hLo_sub hv)).1
    have hLo_notI : ∀ v ∈ L_old, v ∉ I := fun v hv => (Finset.mem_sdiff.mp (hLo_sub hv)).2

    -- Helper: any path `HasPath L_old w` has `u₀ ≠ s`.
    have path_u0_ne_s : ∀ {w u₀ : V}, (u₀ ∉ I → ∃ d ∈ L_old, H.Adj u₀ d) → u₀ ≠ s := by
      intro w u₀ hdom heq
      subst heq
      rcases hdom hs_notI with ⟨d, hdL, hd_adj⟩
      exact hs_undom d (hLo_D hdL) hd_adj

    -- Step 4a: Pick a neighbor `x₁` of `s`; show `x₁ ∈ matchedVerts M \ D_old`, `x₁ ∉ I`, `partner x₁ ∈ I`.
    rcases hNoIso s with ⟨x₁, hsx₁⟩
    have hx₁_M : x₁ ∈ matchedVerts M := by
      by_contra hx₁_notM
      exact no_augmenting_path hM hM_max (p := []) hs_notM hx₁_notM hsx₁
    have hx₁_notD : x₁ ∉ D_old := fun h => hs_undom x₁ h hsx₁
    have hx₁_notI : x₁ ∉ I := by
      intro hx₁_I
      have hpx₁_D : partner x₁ ∈ D_old := by
        by_contra h; exact hx₁_notD ((hDo_exact x₁ hx₁_M).mpr h)
      have hpx₁_notI : partner x₁ ∉ I := partner_not_I hx₁_M hx₁_I
      have hpx₁_L : partner x₁ ∈ L_old :=
        hSIo (partner x₁) hpx₁_D hpx₁_notI (by rw [partner_partner hx₁_M]; exact hx₁_I)
      rcases hPatho (partner x₁) hpx₁_L with ⟨u₀, pw, hu₀_notM, hu₀_dom, hpw_adj, hpw_nd, hpw_pairs⟩
      have hu₀_ne_s : u₀ ≠ s := path_u0_ne_s (w := partner x₁) hu₀_dom
      -- Augmenting path `u₀ - pw - partner x₁ = x₁ - s`!
      have hadj_aug : AltAdj H u₀ (pw ++ [(partner x₁, x₁)]) s :=
        altAdj_append hpw_adj (q := []) (H.adj_symm hsx₁)
      have hmem_aug : ∀ xy ∈ pw ++ [(partner x₁, x₁)], s(xy.1, xy.2) ∈ M := by
        intro xy hxy
        simp only [List.mem_append, List.mem_singleton] at hxy
        rcases hxy with h | rfl
        · have hp := hpw_pairs xy h
          rw [hp.2.1]; exact partner_mem (hDo_sub (hLo_D hp.1))
        · rw [Sym2.eq_swap]; exact partner_mem hx₁_M
      have hnd_aug : (u₀ :: pathVerts (pw ++ [(partner x₁, x₁)]) ++ [s]).Nodup := by
        have hpx₁_ne_x₁ : partner x₁ ≠ x₁ := partner_ne hx₁_M
        have hx₁_npw : x₁ ∉ pathVerts pw := by
          intro hm
          rcases mem_pathVerts.mp hm with ⟨ab, hab, h1 | h2⟩
          · exact hLo_notI ab.1 (hpw_pairs ab hab).1 (h1 ▸ hx₁_I)
          · have hab_eq : ab.1 = partner x₁ := by
              have h := hpw_pairs ab hab
              have haM : ab.1 ∈ matchedVerts M := hDo_sub (hLo_D h.1)
              rw [h2, h.2.1, partner_partner haM]
            rw [List.cons_append, List.nodup_cons, List.nodup_append] at hpw_nd
            exact hpw_nd.2.2.2 ab.1 (mem_pathVerts.mpr ⟨ab, hab, Or.inl rfl⟩)
              (partner x₁) (by simp) hab_eq
        have hs_npw : s ∉ pathVerts pw := by
          intro hm
          rcases mem_pathVerts.mp hm with ⟨ab, hab, rfl | rfl⟩
          · exact hs_notM (hDo_sub (hLo_D (hpw_pairs ab hab).1))
          · exact hs_notI (hpw_pairs ab hab).2.2
        have hu₀_ne_x₁ : u₀ ≠ x₁ := fun h => hu₀_notM (h ▸ hx₁_M)
        have hpx₁_ne_s : partner x₁ ≠ s := fun h => hs_notM (h ▸ partner_matched hx₁_M)
        have hx₁_ne_s : x₁ ≠ s := fun h => hs_notM (h ▸ hx₁_M)
        -- Split `hpw_nd : (u₀ :: pathVerts pw ++ [partner x₁]).Nodup`
        rw [List.cons_append, List.nodup_cons, List.nodup_append] at hpw_nd
        rcases hpw_nd with ⟨hu₀_n, hpw_nd', _, hpw_disj⟩
        have hpx₁_npw : partner x₁ ∉ pathVerts pw := fun hm =>
          hpw_disj (partner x₁) hm (partner x₁) (by simp) rfl
        have hu₀_ne_px₁ : u₀ ≠ partner x₁ := fun h => hu₀_notM (h ▸ partner_matched hx₁_M)
        have hu₀_npw : u₀ ∉ pathVerts pw := fun hm => hu₀_n (List.mem_append_left _ hm)
        rw [pathVerts_append, pathVerts_cons, pathVerts_nil, List.cons_append, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · simp [hu₀_npw, hu₀_ne_px₁, hu₀_ne_x₁, hu₀_ne_s]
        · rw [List.append_assoc, List.nodup_append]
          refine ⟨hpw_nd', ?_, ?_⟩
          · simp [hpx₁_ne_x₁, hpx₁_ne_s, hx₁_ne_s]
          · intro a ha b hb heq; subst heq
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with (rfl | rfl) | rfl
            · exact hpx₁_npw ha
            · exact hx₁_npw ha
            · exact hs_npw ha
      exact no_augmenting_path hM hM_max hu₀_notM hs_notM
        (isAltPath_of_nodup hadj_aug hmem_aug hnd_aug)

    have hpx₁_I : partner x₁ ∈ I := by
      by_contra hpx₁_notI
      have hlock := hSSo x₁ hx₁_M hx₁_notI hpx₁_notI ⟨s, hsUS, hsx₁⟩
      have hx₁_notL : x₁ ∉ L_old := fun h => hx₁_notD (hLo_D h)
      have hpx₁_L : partner x₁ ∈ L_old := hlock.resolve_left hx₁_notL
      rcases hPatho (partner x₁) hpx₁_L with ⟨u₀, pw, hu₀_notM, hu₀_dom, hpw_adj, hpw_nd, hpw_pairs⟩
      have hu₀_ne_s : u₀ ≠ s := path_u0_ne_s (w := partner x₁) hu₀_dom
      have hadj_aug : AltAdj H u₀ (pw ++ [(partner x₁, x₁)]) s :=
        altAdj_append hpw_adj (q := []) (H.adj_symm hsx₁)
      have hmem_aug : ∀ xy ∈ pw ++ [(partner x₁, x₁)], s(xy.1, xy.2) ∈ M := by
        intro xy hxy
        simp only [List.mem_append, List.mem_singleton] at hxy
        rcases hxy with h | rfl
        · have hp := hpw_pairs xy h
          rw [hp.2.1]; exact partner_mem (hDo_sub (hLo_D hp.1))
        · rw [Sym2.eq_swap]; exact partner_mem hx₁_M
      have hnd_aug : (u₀ :: pathVerts (pw ++ [(partner x₁, x₁)]) ++ [s]).Nodup := by
        have hpx₁_ne_x₁ : partner x₁ ≠ x₁ := partner_ne hx₁_M
        have hx₁_npw : x₁ ∉ pathVerts pw := by
          intro hm
          rcases mem_pathVerts.mp hm with ⟨ab, hab, h1 | h2⟩
          · exact hx₁_notD (hLo_D (h1 ▸ (hpw_pairs ab hab).1))
          · exact hx₁_notI (h2 ▸ (hpw_pairs ab hab).2.2)
        have hs_npw : s ∉ pathVerts pw := by
          intro hm
          rcases mem_pathVerts.mp hm with ⟨ab, hab, rfl | rfl⟩
          · exact hs_notM (hDo_sub (hLo_D (hpw_pairs ab hab).1))
          · exact hs_notI (hpw_pairs ab hab).2.2
        have hu₀_ne_x₁ : u₀ ≠ x₁ := fun h => hu₀_notM (h ▸ hx₁_M)
        have hpx₁_ne_s : partner x₁ ≠ s := fun h => hs_notM (h ▸ partner_matched hx₁_M)
        have hx₁_ne_s : x₁ ≠ s := fun h => hs_notM (h ▸ hx₁_M)
        rw [List.cons_append, List.nodup_cons, List.nodup_append] at hpw_nd
        rcases hpw_nd with ⟨hu₀_n, hpw_nd', _, hpw_disj⟩
        have hpx₁_npw : partner x₁ ∉ pathVerts pw := fun hm =>
          hpw_disj (partner x₁) hm (partner x₁) (by simp) rfl
        have hu₀_ne_px₁ : u₀ ≠ partner x₁ := fun h => hu₀_notM (h ▸ partner_matched hx₁_M)
        have hu₀_npw : u₀ ∉ pathVerts pw := fun hm => hu₀_n (List.mem_append_left _ hm)
        rw [pathVerts_append, pathVerts_cons, pathVerts_nil, List.cons_append, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · simp [hu₀_npw, hu₀_ne_px₁, hu₀_ne_x₁, hu₀_ne_s]
        · rw [List.append_assoc, List.nodup_append]
          refine ⟨hpw_nd', ?_, ?_⟩
          · simp [hpx₁_ne_x₁, hpx₁_ne_s, hx₁_ne_s]
          · intro a ha b hb heq; subst heq
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with (rfl | rfl) | rfl
            · exact hpx₁_npw ha
            · exact hx₁_npw ha
            · exact hs_npw ha
      exact no_augmenting_path hM hM_max hu₀_notM hs_notM
        (isAltPath_of_nodup hadj_aug hmem_aug hnd_aug)

    -- Step 4b: Grow the unbranched alternating path by strong induction on `Fintype.card V - L.card`.
    -- Define the active-path invariant `Active D L p x_t y_t`.
    let Active (D L : Finset V) (p : List (V × V)) (x_t y_t : V) : Prop :=
      D ⊆ matchedVerts M ∧
      (∀ v ∈ matchedVerts M, v ∈ D ↔ partner v ∉ D) ∧
      L_old ⊆ L ∧ L_old.card < L.card ∧ L ⊆ D \ I ∧
      (∀ x ∈ D, x ∉ I → partner x ∈ I → x ∈ L) ∧
      (∀ y ∈ I, y ∈ matchedVerts M → y ∉ D → y ≠ y_t → 2 ≤ (H.neighborFinset y ∩ L).card) ∧
      (∀ v ∈ L, HasPath L v) ∧
      (∃ d ∈ L, H.Adj s d) ∧
      -- `p` is the prefix before `(x_t, y_t)`; the full active path is `p ++ [(x_t, y_t)]`.
      (∀ xy ∈ p ++ [(x_t, y_t)],
        xy.1 ∈ L ∧ xy.1 ∉ D_old ∧ xy.1 ∉ I ∧
        xy.2 = partner xy.1 ∧ xy.2 ∈ I ∧ xy.2 ∈ D_old ∧ xy.2 ∉ D) ∧
      (∀ v ∈ L, v ∈ L_old ∨ ∃ xy ∈ p ++ [(x_t, y_t)], v = xy.1) ∧
      (∀ v, v ∉ I → v ∉ D → v ∉ D_old) ∧
      (∀ v, v ∈ D → v ∉ D_old → v ∈ L) ∧
      AltAdj H s p x_t ∧
      (s :: pathVerts (p ++ [(x_t, y_t)])).Nodup

    -- Inner recursion lemma: from any `Active D L p x_t y_t`, finish to a `ValidState`.
    have grow : ∀ (n : ℕ) (D L : Finset V) (p : List (V × V)) (x_t y_t : V),
        Fintype.card V - L.card ≤ n →
        Active D L p x_t y_t →
        ∃ D' L' : Finset V, ValidState D' L' ∧ L_old.card < L'.card := by
      intro n
      induction n with
      | zero =>
        intro D L p x_t y_t hle hAct
        -- `L.card = Fintype.card V`, impossible since `y_t ∈ I` and `L ⊆ D \ I`!
        have hyt_I : y_t ∈ I := (hAct.2.2.2.2.2.2.2.2.2.1 (x_t, y_t) (by simp)).2.2.2.2.1
        have hyt_notL : y_t ∉ L := fun h => (Finset.mem_sdiff.mp (hAct.2.2.2.2.1 h)).2 hyt_I
        have hlt : L.card < Fintype.card V := by
          have h := Finset.card_lt_card ((Finset.ssubset_univ_iff (s := L)).mpr (by
            intro heq; exact hyt_notL (by rw [heq]; exact Finset.mem_univ y_t)))
          simpa using h
        omega
      | succ n ih =>
        intro D L p x_t y_t hle hAct
        rcases hAct with ⟨hD_sub, hD_exact, hLo_L, hLo_lt, hL_sub, hSI_L, hI_dom,
          hL_path, hs_domL, hP_props, hL_cases, hS_notD, hD_new, hAdj_p, hNd_p⟩
        have hxt_spec := hP_props (x_t, y_t) (by simp)
        dsimp only at hxt_spec
        rcases hxt_spec with ⟨hxt_L, hxt_notDo, hxt_notI, hyt_eq, hyt_I, hyt_Do, hyt_notD⟩
        have hxt_M : x_t ∈ matchedVerts M := hD_sub (Finset.mem_sdiff.mp (hL_sub hxt_L)).1
        have hyt_M : y_t ∈ matchedVerts M := hyt_eq.symm ▸ partner_matched hxt_M
        have hL_D : L ⊆ D := fun v hv => (Finset.mem_sdiff.mp (hL_sub hv)).1
        have hL_notI : ∀ v ∈ L, v ∉ I := fun v hv => (Finset.mem_sdiff.mp (hL_sub hv)).2

        -- Since `y_t ∈ I`, `H.degree y_t ≥ 2`, so pick a neighbor `z ≠ x_t` of `y_t`.
        have hdeg_yt : 2 ≤ (H.neighborFinset y_t).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact hI_deg y_t hyt_I
        have hex_z : ∃ z ∈ H.neighborFinset y_t, z ≠ x_t := by
          have hsub_ne : ((H.neighborFinset y_t).erase x_t).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hc2 : (H.neighborFinset y_t).card - 1 ≤ ((H.neighborFinset y_t).erase x_t).card :=
              Finset.pred_card_le_card_erase
            rw [hemp, Finset.card_empty] at hc2
            omega
          rcases hsub_ne with ⟨z, hz⟩
          exact ⟨z, Finset.mem_of_mem_erase hz, Finset.ne_of_mem_erase hz⟩
        rcases hex_z with ⟨z, hz_nbr, hz_ne_xt⟩
        have hytz : H.Adj y_t z := (SimpleGraph.mem_neighborFinset H y_t z).mp hz_nbr
        have hz_notI : z ∉ I := fun hzI => hI_ind y_t hyt_I z hzI hytz
        have hyt_adj_xt : H.Adj y_t x_t := by
          rw [hyt_eq]; exact H.adj_symm (partner_adj hxt_M)

        -- Helper: building a `HasPath L' z` from `p ++ [(x_t, y_t)]` when `z ∉ pathVerts (p ++ [(x_t, y_t)])` and `z ≠ s`.
        have mk_path_z : ∀ {L' : Finset V}, L ⊆ L' →
            z ∉ pathVerts (p ++ [(x_t, y_t)]) → z ≠ s → HasPath L' z := by
          intro L' hLL' hz_np hz_ne_s
          refine ⟨s, p ++ [(x_t, y_t)], hs_notM, ?_, altAdj_append hAdj_p (q := []) hytz, ?_, ?_⟩
          · intro _
            rcases hs_domL with ⟨d, hdL, hsd⟩
            exact ⟨d, hLL' hdL, hsd⟩
          · rw [List.cons_append, List.nodup_cons]
            rw [List.nodup_cons] at hNd_p
            refine ⟨?_, ?_⟩
            · simp [hNd_p.1, hz_ne_s.symm]
            · rw [List.nodup_append]
              refine ⟨hNd_p.2, List.nodup_singleton z, ?_⟩
              intro a ha b hb heq
              simp only [List.mem_singleton] at hb
              subst hb; subst heq
              exact hz_np ha
          · intro xy hxy
            have h := hP_props xy hxy
            exact ⟨hLL' h.1, h.2.2.2.1, h.2.2.2.2.1⟩

        by_cases hzD : z ∈ D
        · -- Case A: `z ∈ D`. Add `z` to `L` and STOP!
          let L' := insert z L
          have hLL' : L ⊆ L' := Finset.subset_insert z L
          have hLo_L' : L_old ⊆ L' := hLo_L.trans hLL'
          have hLo_lt' : L_old.card < L'.card := lt_of_lt_of_le hLo_lt (Finset.card_le_card hLL')
          have hL'_sub : L' ⊆ D \ I := by
            intro v hv
            rw [Finset.mem_insert] at hv
            rcases hv with hvz | hv
            · rw [hvz]; exact Finset.mem_sdiff.mpr ⟨hzD, hz_notI⟩
            · exact hL_sub hv
          have hyt_dom2 : 2 ≤ (H.neighborFinset y_t ∩ L').card := by
            have hsub : ({x_t, z} : Finset V) ⊆ H.neighborFinset y_t ∩ L' := by
              intro v hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with hvx | hvz
              · rw [hvx]; exact Finset.mem_inter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset H y_t x_t).mpr hyt_adj_xt, hLL' hxt_L⟩
              · rw [hvz]; exact Finset.mem_inter.mpr ⟨hz_nbr, Finset.mem_insert_self z L⟩
            calc 2 = ({x_t, z} : Finset V).card := (Finset.card_pair hz_ne_xt.symm).symm
              _ ≤ (H.neighborFinset y_t ∩ L').card := Finset.card_le_card hsub
          refine ⟨D, L', ?_, hLo_lt'⟩
          refine ⟨hD_sub, hD_exact, hL'_sub,
            fun x hxD hxI hpxI => hLL' (hSI_L x hxD hxI hpxI),
            fun u hu v huv => hLo_L' (hUIo u hu v huv),
            ?_,
            fun v hvM hvI hpvI ht => (hSSo v hvM hvI hpvI ht).imp (fun h => hLo_L' h) (fun h => hLo_L' h),
            ?_⟩
          · intro y hyI hyM hy_notD
            by_cases hyeq : y = y_t
            · subst hyeq; exact hyt_dom2
            · exact le_trans (hI_dom y hyI hyM hy_notD hyeq)
                (Finset.card_le_card (Finset.inter_subset_inter_left hLL'))
          · intro v hvL'
            rw [Finset.mem_insert] at hvL'
            rcases hvL' with hvz | hvL
            · rw [hvz]
              by_cases hzL : z ∈ L
              · exact hasPath_mono hLL' (hL_path z hzL)
              · have hz_np : z ∉ pathVerts (p ++ [(x_t, y_t)]) := by
                  intro hm
                  rcases mem_pathVerts.mp hm with ⟨ab, hab, h1 | h2⟩
                  · exact hzL (h1 ▸ (hP_props ab hab).1)
                  · exact hz_notI (h2 ▸ (hP_props ab hab).2.2.2.2.1)
                have hz_ne_s : z ≠ s := fun h => hs_notM (h ▸ hD_sub hzD)
                exact mk_path_z hLL' hz_np hz_ne_s
            · exact hasPath_mono hLL' (hL_path v hvL)

        · -- Case B: `z ∉ D`.
          have hz_np : z ∉ pathVerts (p ++ [(x_t, y_t)]) := by
            intro hm
            rcases mem_pathVerts.mp hm with ⟨ab, hab, h1 | h2⟩
            · exact hzD (hL_D (h1 ▸ (hP_props ab hab).1))
            · exact hz_notI (h2 ▸ (hP_props ab hab).2.2.2.2.1)
          have hz_ne_s : z ≠ s := by
            intro heq
            subst heq
            exact hs_undom y_t hyt_Do (H.adj_symm hytz)
          have hz_M : z ∈ matchedVerts M := by
            by_contra hz_notM
            have hmem_p : ∀ xy ∈ p ++ [(x_t, y_t)], s(xy.1, xy.2) ∈ M := by
              intro xy hxy
              have h := hP_props xy hxy
              rw [h.2.2.2.1]; exact partner_mem (hD_sub (hL_D h.1))
            have hnd_z : (s :: pathVerts (p ++ [(x_t, y_t)]) ++ [z]).Nodup := by
              rw [List.cons_append, List.nodup_cons]
              rw [List.nodup_cons] at hNd_p
              refine ⟨by simp [hNd_p.1, hz_ne_s.symm], ?_⟩
              rw [List.nodup_append]
              refine ⟨hNd_p.2, List.nodup_singleton z, ?_⟩
              intro a ha b hb heq
              simp only [List.mem_singleton] at hb
              subst hb; subst heq
              exact hz_np ha
            exact no_augmenting_path hM hM_max hs_notM hz_notM
              (isAltPath_of_nodup (altAdj_append hAdj_p (q := []) hytz) hmem_p hnd_z)
          have hz_notDo : z ∉ D_old := hS_notD z hz_notI hzD
          let w := partner z
          have hw_M : w ∈ matchedVerts M := partner_matched hz_M
          have hw_D : w ∈ D := by
            by_contra hw_notD
            exact hzD ((hD_exact z hz_M).mpr hw_notD)
          have hpw_eq : partner w = z := partner_partner hz_M
          have hw_ne_z : w ≠ z := partner_ne hz_M

          -- Show `w ∉ L_old` by concatenating `(s, p ++ [(x_t, y_t)], z)` with `rev(Π_w)`!
          have hw_notLo : w ∉ L_old := by
            intro hw_Lo
            rcases hPatho w hw_Lo with ⟨u₀, pw, hu₀_notM, hu₀_dom, hpw_adj, hpw_nd, hpw_pairs⟩
            have hu₀_ne_s : u₀ ≠ s := path_u0_ne_s (w := w) hu₀_dom
            let pFull := p ++ [(x_t, y_t)]
            let comb := pFull ++ (z, w) :: (pw.reverse.map Prod.swap)
            have hcomb_adj : AltAdj H s comb u₀ :=
              altAdj_append (altAdj_append hAdj_p hytz) (altAdj_reverse hpw_adj)
            have hcomb_mem : ∀ xy ∈ comb, s(xy.1, xy.2) ∈ M := by
              intro xy hxy
              simp only [comb, List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse] at hxy
              rcases hxy with h | rfl | ⟨⟨a, b⟩, hab, rfl⟩
              · have hp := hP_props xy h
                rw [hp.2.2.2.1]; exact partner_mem (hD_sub (hL_D hp.1))
              · exact partner_mem hz_M
              · have hp := hpw_pairs (a, b) hab
                dsimp only [Prod.swap] at *
                rw [Sym2.eq_swap, hp.2.1]
                exact partner_mem (hDo_sub (hLo_D hp.1))
            have hA_disj_B : ∀ v, v ∈ (s :: pathVerts pFull ++ [z]) →
                v ∉ (w :: pathVerts (pw.reverse.map Prod.swap) ++ [u₀]) := by
              intro v hvA hvB
              simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
                or_false, mem_pathVerts_reverse_swap] at hvA hvB
              have hvB_cases : v = u₀ ∨ (v ∈ D_old ∧ v ∉ I) ∨ (v ∈ I ∧ v ∉ D_old) := by
                rcases hvB with hvw | hm | hvu
                · rw [hvw]; exact Or.inr (Or.inl ⟨hLo_D hw_Lo, hLo_notI w hw_Lo⟩)
                · rcases mem_pathVerts.mp hm with ⟨ab, hab, rfl | rfl⟩
                  · have hp := hpw_pairs ab hab
                    exact Or.inr (Or.inl ⟨hLo_D hp.1, hLo_notI ab.1 hp.1⟩)
                  · have hp := hpw_pairs ab hab
                    have haM : ab.1 ∈ matchedVerts M := hDo_sub (hLo_D hp.1)
                    have hb_notDo : ab.2 ∉ D_old := by
                      rw [hp.2.1]; exact (hDo_exact ab.1 haM).mp (hLo_D hp.1)
                    exact Or.inr (Or.inr ⟨hp.2.2, hb_notDo⟩)
                · exact Or.inl hvu
              rcases hvA with hvs | hm | hvz
              · rw [hvs] at hvB_cases
                rcases hvB_cases with h | ⟨hD, _⟩ | ⟨hI, _⟩
                · exact hu₀_ne_s h.symm
                · exact hs_notM (hDo_sub hD)
                · exact hs_notI hI
              · rcases mem_pathVerts.mp hm with ⟨ab, hab, rfl | rfl⟩
                · have hp := hP_props ab hab
                  rcases hvB_cases with rfl | ⟨hD, _⟩ | ⟨hI, _⟩
                  · exact hu₀_notM (hD_sub (hL_D hp.1))
                  · exact hp.2.1 hD
                  · exact hp.2.2.1 hI
                · have hp := hP_props ab hab
                  rcases hvB_cases with rfl | ⟨_, hnI⟩ | ⟨_, hnD⟩
                  · exact hu₀_notM (hp.2.2.2.1 ▸ partner_matched (hD_sub (hL_D hp.1)))
                  · exact hnI hp.2.2.2.2.1
                  · exact hnD hp.2.2.2.2.2.1
              · rw [hvz] at hvB_cases
                rcases hvB_cases with h | ⟨hD, _⟩ | ⟨hI, _⟩
                · exact hu₀_notM (h ▸ hz_M)
                · exact hz_notDo hD
                · exact hz_notI hI
            have hndA : (s :: pathVerts pFull ++ [z]).Nodup := by
              rw [List.cons_append, List.nodup_cons]
              rw [List.nodup_cons] at hNd_p
              refine ⟨?_, ?_⟩
              · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨hNd_p.1, hz_ne_s.symm⟩
              · rw [List.nodup_append]
                refine ⟨hNd_p.2, List.nodup_singleton z, ?_⟩
                intro a ha b hb heq
                simp only [List.mem_singleton] at hb; subst hb; subst heq
                exact hz_np ha
            have hndB : (w :: pathVerts (pw.reverse.map Prod.swap) ++ [u₀]).Nodup := by
              rw [List.cons_append, List.nodup_cons, List.nodup_append] at hpw_nd
              rcases hpw_nd with ⟨hu₀_n, hpw_nd', _, hpw_disj⟩
              have hw_npw : w ∉ pathVerts pw := fun hm =>
                hpw_disj w hm w (by simp) rfl
              have hw_ne_u₀ : w ≠ u₀ := fun h => hu₀_notM (h ▸ hw_M)
              have hu₀_npw : u₀ ∉ pathVerts pw := fun hm => hu₀_n (List.mem_append_left _ hm)
              rw [List.cons_append, List.nodup_cons]
              refine ⟨?_, ?_⟩
              · simp only [List.mem_append, mem_pathVerts_reverse_swap, List.mem_cons,
                  List.not_mem_nil, or_false, not_or]
                exact ⟨hw_npw, hw_ne_u₀⟩
              · rw [List.nodup_append]
                refine ⟨nodup_pathVerts_reverse_swap hpw_nd', List.nodup_singleton u₀, ?_⟩
                intro a ha b hb heq
                simp only [List.mem_singleton] at hb; subst hb; subst heq
                rw [mem_pathVerts_reverse_swap] at ha
                exact hu₀_npw ha
            have hcomb_nd : (s :: pathVerts comb ++ [u₀]).Nodup := by
              have heq_list : s :: pathVerts comb ++ [u₀] =
                  (s :: pathVerts pFull ++ [z]) ++ (w :: pathVerts (pw.reverse.map Prod.swap) ++ [u₀]) := by
                simp [comb, pathVerts_append, List.append_assoc]
              rw [heq_list, List.nodup_append]
              refine ⟨hndA, hndB, ?_⟩
              intro a ha b hb heq
              subst heq
              exact hA_disj_B a ha hb
            exact no_augmenting_path hM hM_max hs_notM hu₀_notM
              (isAltPath_of_nodup hcomb_adj hcomb_mem hcomb_nd)

          -- Show `w ∉ L` and `w ∈ D_old`!
          have hw_notL : w ∉ L := by
            intro hwL
            rcases hL_cases w hwL with hwLo | ⟨xy, hxy, hwxy⟩
            · exact hw_notLo hwLo
            · have hp := hP_props xy hxy
              have hz_eq_y : z = xy.2 := by rw [hp.2.2.2.1, ← hwxy, hpw_eq]
              exact hz_notI (hz_eq_y ▸ hp.2.2.2.2.1)
          have hw_Do : w ∈ D_old := by
            by_contra hw_notDo
            exact hw_notL (hD_new w hw_D hw_notDo)
          have hz_notL : z ∉ L := fun h => hzD (hL_D h)

          -- Flip `(z, w)`: `D' = insert z (D.erase w)`, `L' = insert z L`.
          let D' := insert z (D.erase w)
          let L' := insert z L
          have hLL' : L ⊆ L' := Finset.subset_insert z L
          have hLo_L' : L_old ⊆ L' := hLo_L.trans hLL'
          have hLo_lt' : L_old.card < L'.card := lt_of_lt_of_le hLo_lt (Finset.card_le_card hLL')
          have hL'_card : L'.card = L.card + 1 := Finset.card_insert_of_notMem hz_notL
          have hD'_sub : D' ⊆ matchedVerts M := by
            intro v hv
            rw [Finset.mem_insert] at hv
            rcases hv with hvz | hv
            · rw [hvz]; exact hz_M
            · exact hD_sub (Finset.mem_of_mem_erase hv)
          have hD'_exact : ∀ v ∈ matchedVerts M, v ∈ D' ↔ partner v ∉ D' := by
            intro v hvM
            simp only [D', Finset.mem_insert, Finset.mem_erase]
            by_cases hvz : v = z
            · rw [hvz]
              simp only [true_or, true_iff, not_or, not_and]
              exact ⟨hw_ne_z, fun h => False.elim (h rfl)⟩
            · by_cases hvw : v = w
              · rw [hvw, hpw_eq]
                simp [hw_ne_z]
              · have hpv_ne_z : partner v ≠ z := fun h => hvw (by rw [← partner_partner hvM, h])
                have hpv_ne_w : partner v ≠ w := fun h => hvz (by rw [← partner_partner hvM, h, hpw_eq])
                simp [hvz, hvw, hpv_ne_z, hpv_ne_w, hD_exact v hvM]
          have hL'_sub : L' ⊆ D' \ I := by
            intro v hv
            rw [Finset.mem_sdiff]
            rw [Finset.mem_insert] at hv
            rcases hv with hvz | hv
            · rw [hvz]; exact ⟨Finset.mem_insert_self z _, hz_notI⟩
            · have hv_ne_w : v ≠ w := fun h => hw_notL (h ▸ hv)
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv_ne_w, hL_D hv⟩), hL_notI v hv⟩
          have hSI_L' : ∀ x ∈ D', x ∉ I → partner x ∈ I → x ∈ L' := by
            intro x hxD' hxI hpxI
            rw [Finset.mem_insert] at hxD'
            rcases hxD' with hxz | hxE
            · rw [hxz]; exact Finset.mem_insert_self z L
            · exact hLL' (hSI_L x (Finset.mem_of_mem_erase hxE) hxI hpxI)
          have hyt_dom2 : 2 ≤ (H.neighborFinset y_t ∩ L').card := by
            have hsub : ({x_t, z} : Finset V) ⊆ H.neighborFinset y_t ∩ L' := by
              intro v hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with hvx | hvz
              · rw [hvx]; exact Finset.mem_inter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset H y_t x_t).mpr hyt_adj_xt, hLL' hxt_L⟩
              · rw [hvz]; exact Finset.mem_inter.mpr ⟨hz_nbr, Finset.mem_insert_self z L⟩
            calc 2 = ({x_t, z} : Finset V).card := (Finset.card_pair hz_ne_xt.symm).symm
              _ ≤ (H.neighborFinset y_t ∩ L').card := Finset.card_le_card hsub
          have hL'_path : ∀ v ∈ L', HasPath L' v := by
            intro v hvL'
            rw [Finset.mem_insert] at hvL'
            rcases hvL' with hvz | hvL
            · rw [hvz]; exact mk_path_z hLL' hz_np hz_ne_s
            · exact hasPath_mono hLL' (hL_path v hvL)

          by_cases hwI : w ∈ I
          · -- Subcase B2: `w ∈ I`. Continue growing the path with `(z, w)`!
            have hw_notD' : w ∉ D' := by
              simp [D', hw_ne_z]
            have hw_np : w ∉ pathVerts (p ++ [(x_t, y_t)]) := by
              intro hm
              rcases mem_pathVerts.mp hm with ⟨ab, hab, h1 | h2⟩
              · exact hw_notL (h1 ▸ (hP_props ab hab).1)
              · have hp := hP_props ab hab
                have hz_eq_a : z = ab.1 := by
                  have haM : ab.1 ∈ matchedVerts M := hD_sub (hL_D hp.1)
                  rw [← hpw_eq, h2, hp.2.2.2.1, partner_partner haM]
                exact hz_np (mem_pathVerts.mpr ⟨ab, hab, Or.inl hz_eq_a⟩)
            have hw_ne_s : w ≠ s := fun h => hs_notM (h ▸ hw_M)
            apply ih D' L' (p ++ [(x_t, y_t)]) z w (by omega)
            refine ⟨hD'_sub, hD'_exact, hLo_L', hLo_lt', hL'_sub, hSI_L', ?_, hL'_path, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · -- `hI_dom'` for all `y ∈ I ∩ M \ D'` with `y ≠ w`
              intro y hyI hyM hy_notD' hy_ne_w
              have hy_notD : y ∉ D := by
                intro hyD
                exact hy_notD' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy_ne_w, hyD⟩))
              by_cases hyeq : y = y_t
              · subst hyeq; exact hyt_dom2
              · exact le_trans (hI_dom y hyI hyM hy_notD hyeq)
                  (Finset.card_le_card (Finset.inter_subset_inter_left hLL'))
            · rcases hs_domL with ⟨d, hdL, hsd⟩
              exact ⟨d, hLL' hdL, hsd⟩
            · -- `hP_props'` on `(p ++ [(x_t, y_t)]) ++ [(z, w)]`
              intro xy hxy
              rw [List.mem_append, List.mem_singleton] at hxy
              rcases hxy with h | rfl
              · have hp := hP_props xy h
                have hy_ne_z : xy.2 ≠ z := fun heq => hz_notI (heq ▸ hp.2.2.2.2.1)
                have hy_notD' : xy.2 ∉ D' := by
                  intro hmem
                  rw [Finset.mem_insert] at hmem
                  rcases hmem with heq | hmem
                  · exact hy_ne_z heq
                  · exact hp.2.2.2.2.2.2 (Finset.mem_of_mem_erase hmem)
                exact ⟨hLL' hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hy_notD'⟩
              · exact ⟨Finset.mem_insert_self z L, hz_notDo, hz_notI, rfl, hwI, hw_Do, hw_notD'⟩
            · -- `hL_cases'`
              intro v hvL'
              rw [Finset.mem_insert] at hvL'
              rcases hvL' with hvz | hvL
              · rw [hvz]; exact Or.inr ⟨(z, w), by simp, rfl⟩
              · rcases hL_cases v hvL with hLo | ⟨xy, hxy, hvx⟩
                · exact Or.inl hLo
                · exact Or.inr ⟨xy, List.mem_append_left _ hxy, hvx⟩
            · -- `hS_notD'`
              intro v hvI hv_notD'
              have hv_ne_w : v ≠ w := fun h => hvI (h ▸ hwI)
              have hv_notD : v ∉ D := fun hvD =>
                hv_notD' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv_ne_w, hvD⟩))
              exact hS_notD v hvI hv_notD
            · -- `hD_new'`
              intro v hvD' hv_notDo
              rw [Finset.mem_insert] at hvD'
              rcases hvD' with hvz | hvE
              · rw [hvz]; exact Finset.mem_insert_self z L
              · exact hLL' (hD_new v (Finset.mem_of_mem_erase hvE) hv_notDo)
            · -- `AltAdj H s (p ++ [(x_t, y_t)]) z`
              exact altAdj_append hAdj_p (q := []) hytz
            · -- `(s :: pathVerts ((p ++ [(x_t, y_t)]) ++ [(z, w)])).Nodup`
              rw [pathVerts_append, pathVerts_cons, pathVerts_nil, List.nodup_cons]
              rw [List.nodup_cons] at hNd_p
              refine ⟨?_, ?_⟩
              · simp [hNd_p.1, hz_ne_s.symm, hw_ne_s.symm]
              · rw [List.nodup_append]
                refine ⟨hNd_p.2, by simp [hw_ne_z.symm], ?_⟩
                intro a ha b hb heq
                subst heq
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with haz | haw
                · rw [haz] at ha; exact hz_np ha
                · rw [haw] at ha; exact hw_np ha
          · -- Subcase B1: `w ∉ I`. STOP! `(D', L')` is a `ValidState`!
            refine ⟨D', L', ?_, hLo_lt'⟩
            refine ⟨hD'_sub, hD'_exact, hL'_sub, hSI_L',
              fun u hu v huv => hLo_L' (hUIo u hu v huv),
              ?_,
              fun v hvM hvI hpvI ht => (hSSo v hvM hvI hpvI ht).imp (fun h => hLo_L' h) (fun h => hLo_L' h),
              hL'_path⟩
            intro y hyI hyM hy_notD'
            have hy_ne_w : y ≠ w := fun h => hwI (h ▸ hyI)
            have hy_notD : y ∉ D := fun hyD =>
              hy_notD' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy_ne_w, hyD⟩))
            by_cases hyeq : y = y_t
            · subst hyeq; exact hyt_dom2
            · exact le_trans (hI_dom y hyI hyM hy_notD hyeq)
                (Finset.card_le_card (Finset.inter_subset_inter_left hLL'))

    -- Base call to `grow`: flip `(x₁, y₁)` where `y₁ = partner x₁ ∈ I ∩ D_old`!
    let y₁ := partner x₁
    have hy₁_M : y₁ ∈ matchedVerts M := partner_matched hx₁_M
    have hy₁_D : y₁ ∈ D_old := by
      by_contra h; exact hx₁_notD ((hDo_exact x₁ hx₁_M).mpr h)
    have hpy₁_eq : partner y₁ = x₁ := partner_partner hx₁_M
    have hy₁_ne_x₁ : y₁ ≠ x₁ := partner_ne hx₁_M
    have hx₁_notLo : x₁ ∉ L_old := fun h => hx₁_notD (hLo_D h)
    have hy₁_notLo : y₁ ∉ L_old := fun h => hLo_notI y₁ h hpx₁_I
    let D₁ := insert x₁ (D_old.erase y₁)
    let L₁ := insert x₁ L_old
    have hLo_L₁ : L_old ⊆ L₁ := Finset.subset_insert x₁ L_old
    have hLo_lt₁ : L_old.card < L₁.card := by
      rw [Finset.card_insert_of_notMem hx₁_notLo]; omega
    have hD₁_sub : D₁ ⊆ matchedVerts M := by
      intro v hv
      rw [Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · exact hx₁_M
      · exact hDo_sub (Finset.mem_of_mem_erase hv)
    have hD₁_exact : ∀ v ∈ matchedVerts M, v ∈ D₁ ↔ partner v ∉ D₁ := by
      intro v hvM
      simp only [D₁, Finset.mem_insert, Finset.mem_erase]
      by_cases hvx : v = x₁
      · rw [hvx]
        simp only [true_or, true_iff, not_or, not_and]
        exact ⟨hy₁_ne_x₁, fun h => False.elim (h rfl)⟩
      · by_cases hvy : v = y₁
        · rw [hvy, hpy₁_eq]
          simp [hy₁_ne_x₁]
        · have hpv_ne_x : partner v ≠ x₁ := fun h => hvy (by rw [← partner_partner hvM, h])
          have hpv_ne_y : partner v ≠ y₁ := fun h => hvx (by rw [← partner_partner hvM, h, hpy₁_eq])
          simp [hvx, hvy, hpv_ne_x, hpv_ne_y, hDo_exact v hvM]
    have hL₁_sub : L₁ ⊆ D₁ \ I := by
      intro v hv
      rw [Finset.mem_sdiff]
      rw [Finset.mem_insert] at hv
      rcases hv with hvx | hv
      · rw [hvx]; exact ⟨Finset.mem_insert_self x₁ _, hx₁_notI⟩
      · have hv_ne_y : v ≠ y₁ := fun h => hy₁_notLo (h ▸ hv)
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv_ne_y, hLo_D hv⟩), hLo_notI v hv⟩
    have hL₁_path : ∀ v ∈ L₁, HasPath L₁ v := by
      intro v hvL₁
      rw [Finset.mem_insert] at hvL₁
      rcases hvL₁ with hvx | hvLo
      · rw [hvx]
        have hs_ne_x₁ : s ≠ x₁ := fun h => hs_notM (h ▸ hx₁_M)
        refine ⟨s, [], hs_notM, fun _ => ⟨x₁, Finset.mem_insert_self x₁ L_old, hsx₁⟩,
          hsx₁, by simp [hs_ne_x₁], by simp⟩
      · exact hasPath_mono hLo_L₁ (hPatho v hvLo)
    have hAct₁ : Active D₁ L₁ [] x₁ y₁ := by
      refine ⟨hD₁_sub, hD₁_exact, hLo_L₁, hLo_lt₁, hL₁_sub, ?_, ?_, hL₁_path, ?_, ?_, ?_, ?_, ?_, hsx₁, ?_⟩
      · intro x hxD₁ hxI hpxI
        rw [Finset.mem_insert] at hxD₁
        rcases hxD₁ with hxx | hxE
        · rw [hxx]; exact Finset.mem_insert_self x₁ L_old
        · exact hLo_L₁ (hSIo x (Finset.mem_of_mem_erase hxE) hxI hpxI)
      · intro y hyI hyM hy_notD₁ hy_ne_y₁
        have hy_notDo : y ∉ D_old := fun hyDo =>
          hy_notD₁ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy_ne_y₁, hyDo⟩))
        exact le_trans (hIo y hyI hyM hy_notDo)
          (Finset.card_le_card (Finset.inter_subset_inter_left hLo_L₁))
      · exact ⟨x₁, Finset.mem_insert_self x₁ L_old, hsx₁⟩
      · intro xy hxy
        simp only [List.nil_append, List.mem_singleton] at hxy
        subst hxy
        exact ⟨Finset.mem_insert_self x₁ L_old, hx₁_notD, hx₁_notI, rfl, hpx₁_I, hy₁_D,
          by simp [D₁, hy₁_ne_x₁]⟩
      · intro v hvL₁
        rw [Finset.mem_insert] at hvL₁
        rcases hvL₁ with hvx | hvLo
        · rw [hvx]; exact Or.inr ⟨(x₁, y₁), by simp, rfl⟩
        · exact Or.inl hvLo
      · intro v hvI hv_notD₁
        have hv_ne_y₁ : v ≠ y₁ := fun h => hvI (h ▸ hpx₁_I)
        intro hvDo
        exact hv_notD₁ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv_ne_y₁, hvDo⟩))
      · intro v hvD₁ hv_notDo
        rw [Finset.mem_insert] at hvD₁
        rcases hvD₁ with hvx | hvE
        · rw [hvx]; exact Finset.mem_insert_self x₁ L_old
        · exact False.elim (hv_notDo (Finset.mem_of_mem_erase hvE))
      · have hs_ne_x₁ : s ≠ x₁ := fun h => hs_notM (h ▸ hx₁_M)
        have hs_ne_y₁ : s ≠ y₁ := fun h => hs_notM (h ▸ hy₁_M)
        simp [hs_ne_x₁, hs_ne_y₁, hy₁_ne_x₁.symm]
    exact grow (Fintype.card V) D₁ L₁ [] x₁ y₁ (Nat.sub_le _ _) hAct₁

  -- =========================================================================
  -- Step 5: Iterate `pass2_step` by strong induction on `Fintype.card V - L.card`.
  -- =========================================================================
  have exists_final : ∀ (k : ℕ) (D L : Finset V),
      Fintype.card V - L.card ≤ k → ValidState D L →
      ∃ D' L' : Finset V, ValidState D' L' ∧ ∀ s ∈ U_S, ∃ d ∈ D', H.Adj s d := by
    intro k
    induction k with
    | zero =>
      intro D L hk hSt
      refine ⟨D, L, hSt, ?_⟩
      intro s hsUS
      by_contra hnone
      push Not at hnone
      rcases pass2_step D L hSt s hsUS hnone with ⟨D', L', hSt', hlt⟩
      have hcard' : L'.card ≤ Fintype.card V := Finset.card_le_univ L'
      omega
    | succ k ih =>
      intro D L hk hSt
      by_cases hall : ∀ s ∈ U_S, ∃ d ∈ D, H.Adj s d
      · exact ⟨D, L, hSt, hall⟩
      · push Not at hall
        rcases hall with ⟨s, hsUS, hnone⟩
        rcases pass2_step D L hSt s hsUS hnone with ⟨D', L', hSt', hlt⟩
        exact ih D' L' (by omega) hSt'

  rcases exists_final (Fintype.card V) D₀ L₀ (Nat.sub_le _ _) hInit with
    ⟨D, L, hSt, hUS_dom⟩
  rcases hSt with ⟨hD_sub, hD_exact, hL_sub, _, hUI_dom, hI_dom, _, _⟩
  have hL_D : L ⊆ D := fun v hv => (Finset.mem_sdiff.mp (hL_sub hv)).1

  refine ⟨D, ?_, ?_, ?_⟩
  · rw [card_transversal D hD_sub hD_exact, hM_max]
  · intro v hvD hvI
    by_cases hvM : v ∈ matchedVerts M
    · have hpvD : partner v ∈ D := by
        by_contra h; exact hvD ((hD_exact v hvM).mpr h)
      exact Finset.one_le_card.mpr ⟨partner v, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset H v (partner v)).mpr (partner_adj hvM), hpvD⟩⟩
    · have hvUS : v ∈ U_S := Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvM⟩, hvI⟩
      rcases hUS_dom v hvUS with ⟨d, hdD, hvd⟩
      exact Finset.one_le_card.mpr ⟨d, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset H v d).mpr hvd, hdD⟩⟩
  · intro u huI huD
    by_cases huM : u ∈ matchedVerts M
    · exact le_trans (hI_dom u huI huM huD)
        (Finset.card_le_card (Finset.inter_subset_inter_left hL_D))
    · have huUI : u ∈ U_I := Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huM⟩, huI⟩
      have hsub : H.neighborFinset u ⊆ H.neighborFinset u ∩ D := by
        intro z hz
        exact Finset.mem_inter.mpr ⟨hz, hL_D (hUI_dom u huUI z
          ((SimpleGraph.mem_neighborFinset H u z).mp hz))⟩
      calc 2 ≤ H.degree u := hI_deg u huI
        _ = (H.neighborFinset u).card := (H.card_neighborFinset_eq_degree (v := u)).symm
        _ ≤ (H.neighborFinset u ∩ D).card := Finset.card_le_card hsub

end KeyLemmaProof

end WowII392d
