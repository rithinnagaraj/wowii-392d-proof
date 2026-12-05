# Formal Proof of Written on the Wall II (Graffiti.pc) Conjecture 392d

This repository contains a complete, machine-checked Lean 4 (Mathlib `v4.33.1`) proof of **Written on the Wall II (Graffiti.pc) Conjecture 392d** (Ermelinda DeLaViña, January 2010), together with a strictly stronger closed-neighborhood refinement.

## Main Theorems

For every finite simple connected graph $G = (V, E)$ on $n > 2$ vertices:

1. **Stronger Closed-Neighborhood Theorem (`WowII392d.wowii_392d_strong`)**:
   $$\gamma_2(G) \le m(G) + m\bigl(G[V \setminus N[N[P]]]\bigr) + |A_\delta|$$

2. **Written on the Wall II Conjecture 392d (`WowII392d.wowii_392d`)**:
   $$\gamma_2(G) \le m(G) + m\bigl(G[V \setminus N(N(P))]\bigr) + |A_\delta|$$

where:
- $\gamma_2(G)$ (`kDominationNumber G 2`) is the 2-domination number of $G$,
- $m(H)$ (`matchingNumber H`) is the matching number of $H$,
- $P = \{v \in V : \deg_G(v) = 1\}$ (`pendants G`) is the set of pendant vertices,
- $N(S)$ (`openNeighborhood G S`) and $N[S]$ (`closedNeighborhood G S`) are the open and closed neighborhoods of $S$,
- $A_\delta = \{v \in V : \deg_G(v) = \delta(G)\}$ (`minDegreeVertices G`) is the set of minimum-degree vertices.

## Proof Architecture

- [`WowII392d/Defs.lean`](WowII392d/Defs.lean): Definitions of $k$-domination, matchings, matching number, neighborhoods, pendants, minimum-degree vertices, and basic monotonicity lemmas.
- [`WowII392d/KeyLemma.lean`](WowII392d/KeyLemma.lean): Proof of the **Key Lemma** (`WowII392d.key_lemma`): for any finite simple graph $H$ with no isolated vertices and any independent set $I \subseteq V(H)$ whose vertices all satisfy $\deg_H(u) \ge 2$, there exists $D \subseteq V(H)$ with $|D| \le m(H)$ that 1-dominates $V(H) \setminus I$ and 2-dominates $I$. Proved via a maximum matching maximizing $|V(M) \cap I|$ and a two-pass alternating-path locking invariant.
- [`WowII392d/Main.lean`](WowII392d/Main.lean): Reduction of `wowii_392d_strong` to `key_lemma` (handling $\delta(G) \ge 2$ and $\delta(G) = 1$), followed by the corollary `wowii_392d`.
- [`WowII392d.lean`](WowII392d.lean): Root module exporting all definitions and theorems.

## Building

```bash
lake exe cache get
lake build
```
