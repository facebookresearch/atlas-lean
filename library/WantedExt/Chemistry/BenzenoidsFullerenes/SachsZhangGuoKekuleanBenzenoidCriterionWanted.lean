/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Sachs peak–valley criterion and cut conditions for Kekuléan benzenoids

A benzenoid system has a Kekulé structure exactly when it has as many peaks as valleys joined
by pairwise disjoint monotone paths, and a Kekuléan benzenoid satisfies a colour-balance
inequality along every straight cut segment.

## Cut segments in lattice coordinates

A straight cut segment of a benzenoid system is encoded by a maximal straight run of hexagons
$s, s + d, \dots, s + m d$ of the system, for one of the directions $(1, 0)$, $(0, 1)$ and
$(1, 1)$ of the dual triangular lattice, such that $s - d$ and $s + (m + 1) d$ are not hexagons of
the system. Its crossed edges are the edges shared by consecutive members of
$s - d, s, \dots, s + (m + 1) d$, and its side $B_S$ is the set of vertices reachable, after the
crossed edges are deleted, from a black end of a crossed edge.

## References

H. Sachs, *Perfect matchings in hexagonal systems*, Combinatorica 4 (1984), 89–99,
https://doi.org/10.1007/bf02579161 (not read; unverified); S. J. Cyvin and I. Gutman, *Kekulé
Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry 46, Springer, 1988,
https://doi.org/10.1007/978-3-662-00892-8 (not read; unverified); Z. Che, *Existence of perfect
matchings in a plane bipartite graph*, Czechoslovak Mathematical Journal 60 (2010), 489–494,
https://doi.org/10.1007/s10587-010-0029-z; H. Lei, Y.-N. Yeh and H. Zhang, *Anti-forcing numbers of
perfect matchings of graphs*, Discrete Applied Mathematics 202 (2016), 95–105,
https://doi.org/10.1016/j.dam.2015.08.024, read as arXiv:1406.3796v1.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- A maximal straight run $s, s + d, \dots, s + m d$ of hexagons of a benzenoid system $B$ in the
direction $d$: all of them are hexagons of $B$, while $s - d$ and $s + (m + 1) d$ are not.

Source: H. Sachs, *Perfect matchings in hexagonal systems*, Combinatorica 4 (1984), 89–99,
https://doi.org/10.1007/bf02579161 (not read; unverified), as cited in H. Lei, Y.-N. Yeh and
H. Zhang, *Anti-forcing numbers of perfect matchings of graphs*, Discrete Applied Mathematics 202
(2016), 95–105, https://doi.org/10.1016/j.dam.2015.08.024, read as arXiv:1406.3796v1, §4, Lemma 4.7,
p. 14; Z. Che, *Existence of perfect matchings in a plane bipartite graph*, Czechoslovak
Mathematical Journal 60 (2010), 489–494, https://doi.org/10.1007/s10587-010-0029-z, §2, for cut
segments; their encoding by runs of hexagons is derived here. -/
def IsCutRun (B : BenzenoidSystem) (d s : ℤ × ℤ) (m : ℕ) : Prop :=
  (∀ t : ℤ, 0 ≤ t → t ≤ (m : ℤ) → hexStep s d t ∈ B.hexagons) ∧
    hexStep s d (-1) ∉ B.hexagons ∧ hexStep s d ((m : ℤ) + 1) ∉ B.hexagons

open BenzenoidSystem

/-- Sachs peak–valley criterion and cut conditions: for a benzenoid system $B$, (1) as Cyvin and
Gutman state it (Ch. 5, pp. 51–58), the statement to prove here, $K(B) > 0$ if and only if $B$ has
$k$ peaks and $k$ valleys for some $k$, joined by $k$ pairwise vertex-disjoint monotone walks; and
(2) if $K(B) > 0$, then $n_{\mathrm b}(B) = n_{\mathrm w}(B)$ and every
straight cut segment of $B$, given by a maximal run of $m + 1$ hexagons in one of the three
directions, with crossed edge set $S$ and side $B_S$, satisfies

$$0 \le n_{\mathrm b}(B_S) - n_{\mathrm w}(B_S) \le m + 2,$$

where $n_{\mathrm b}(X)$ and $n_{\mathrm w}(X)$ are the numbers of black and of white vertices
in $X$ and $m + 2$ is the number of edges of $S$.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 5, pp. 51–58 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8; H. Sachs, *Perfect matchings in hexagonal systems*,
Combinatorica 4 (1984), 89–99, https://doi.org/10.1007/bf02579161 (not read; unverified), as cited
in Z. Che, *Existence of perfect matchings in a plane bipartite graph*, Czechoslovak Mathematical
Journal 60 (2010), 489–494, https://doi.org/10.1007/s10587-010-0029-z, §2, Theorem 2.1, for (2),
stated there for hexagonal systems with as many black as white vertices. -/
public theorem_wanted sachs_kekulean_iff (B : BenzenoidSystem) :
    (0 < kekuleCount B.graph ↔
      ∃ k : ℕ, ∃ (P : Fin k ≃ B.Peak) (Q : Fin k ≃ B.Valley),
        Nonempty (B.MonotonePathSystem (fun i => (P i).1) (fun j => (Q j).1))) ∧
    (0 < kekuleCount B.graph →
      colourExcess B Set.univ = 0 ∧
        ∀ d ∈ cutDirections, ∀ (s : ℤ × ℤ) (m : ℕ), IsCutRun B d s m →
          0 ≤ colourExcess B (cutSide B d s m) ∧
            colourExcess B (cutSide B d s m) ≤ (m : ℤ) + 2)

end WantedExt.Chemistry.BenzenoidsFullerenes
