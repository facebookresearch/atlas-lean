/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Zhang–Lam–Shiu resonance graph connectedness and median theorem

The resonance graph of a Kekuléan benzenoid, whose vertices are Kekulé structures joined when
they differ on a single hexagon, is connected and is a median graph; in particular it embeds
isometrically in a hypercube.

## References

H. Zhang, P. C. B. Lam and W. C. Shiu, *Resonance Graphs and a Binary Coding for the 1-Factors of
Benzenoid Systems*, SIAM Journal on Discrete Mathematics 22 (2008), 971–984,
https://doi.org/10.1137/070699287 (not read; unverified); H. Zhang, *Z-transformation graphs of
perfect matchings of plane bipartite graphs: a survey*, MATCH Communications in Mathematical and in
Computer Chemistry 56 (2006), 457–476,
https://match.pmf.kg.ac.rs/electronic_versions/Match56/n3/match56n3_457-476.pdf; Z. Che, *Isometric
embeddings of resonance graphs as finite distributive lattices*, arXiv:2410.07411v1 (2024);
S. Ovchinnikov, *Partial cubes: structures, characterizations, and constructions*, Discrete
Mathematics 308 (2008), 5597–5621, https://doi.org/10.1016/j.disc.2007.10.025, read as
arXiv:0704.0010v1.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- A median graph: a connected graph in which any three vertices $a, b, c$, not necessarily
distinct, have exactly one vertex in $I(a, b) \cap I(b, c) \cap I(c, a)$, where $I$ is the
interval of the graph.

Source: H. Zhang, *Z-transformation graphs of perfect matchings of plane bipartite graphs: a
survey*, MATCH Communications in Mathematical and in Computer Chemistry 56 (2006), 457–476,
https://match.pmf.kg.ac.rs/electronic_versions/Match56/n3/match56n3_457-476.pdf, §6, p. 468, where a
median graph is a graph in which every three vertices have a unique median, a vertex lying in each
of their three intervals; Z. Che, *Isometric embeddings of resonance graphs as finite distributive
lattices*, arXiv:2410.07411v1 (2024), §2.1, p. 3. -/
def IsMedianGraph {W : Type*} (G : SimpleGraph W) : Prop :=
  G.Connected ∧ ∀ a b c : W,
    ∃! x, x ∈ graphInterval G a b ∧ x ∈ graphInterval G b c ∧ x ∈ graphInterval G c a

/-- The Djoković–Winkler relation $\Theta$ on the edges of a graph with distance $d$: the edges
$e_1$ and $e_2$ are related when $e_1 = xy$ and $e_2 = uv$ for some vertices with
$d(x, u) + d(y, v) \ne d(x, v) + d(y, u)$.

Source: P. M. Winkler, *Isometric embedding in products of complete graphs*, Discrete Applied
Mathematics 7 (1984), 221–225, https://doi.org/10.1016/0166-218x(84)90069-6 (not read; unverified),
as cited in S. Ovchinnikov, *Partial cubes: structures, characterizations, and constructions*,
Discrete Mathematics 308 (2008), 5597–5621, https://doi.org/10.1016/j.disc.2007.10.025, read as
arXiv:0704.0010v1, §3, Definition 3.2(ii), p. 7, whose relation $\Theta$ is this one;
D. Ž. Djoković, *Distance-preserving subgraphs of hypercubes*, Journal of Combinatorial Theory,
Series B 14 (1973), 263–267, https://doi.org/10.1016/0095-8956(73)90010-5 (not read; unverified), as
cited there, Definition 3.2(i), p. 6, for the relation $\theta$, which agrees with $\Theta$ on
bipartite graphs by Theorem 3.2 there, p. 7; Z. Che, *Isometric embeddings of resonance graphs as
finite distributive lattices*, arXiv:2410.07411v1 (2024), §2.1, p. 3. -/
def djokovicWinkler {W : Type*} (G : SimpleGraph W) (e₁ e₂ : G.edgeSet) : Prop :=
  ∃ x y u v : W, (e₁ : Sym2 W) = s(x, y) ∧ (e₂ : Sym2 W) = s(u, v) ∧
    G.dist x u + G.dist y v ≠ G.dist x v + G.dist y u

/-- An isometric embedding of a graph into the hypercube $Q_d$: a map $f$ from its vertices to
the binary words of length $d$ such that the distance between any two vertices equals the number
of positions at which their images differ.

Source: D. Ž. Djoković, *Distance-preserving subgraphs of hypercubes*, Journal of Combinatorial
Theory, Series B 14 (1973), 263–267, https://doi.org/10.1016/0095-8956(73)90010-5 (not read;
unverified), as cited in Z. Che, *Isometric embeddings of resonance graphs as finite distributive
lattices*, arXiv:2410.07411v1 (2024), §2.1, p. 3, for isometric embeddings into hypercubes and the
isometric dimension of a partial cube; S. Ovchinnikov, *Partial cubes: structures,
characterizations, and constructions*, Discrete Mathematics 308 (2008), 5597–5621,
https://doi.org/10.1016/j.disc.2007.10.025, read as arXiv:0704.0010v1, §5, p. 13. -/
def IsHypercubeEmbedding {W : Type*} (G : SimpleGraph W) (d : ℕ) (f : W → Fin d → Bool) : Prop :=
  ∀ a b : W, G.dist a b = (Finset.univ.filter fun i => f a i ≠ f b i).card

open BenzenoidSystem

/-- Zhang–Lam–Shiu: for a benzenoid system $B$ with $K(B) \ge 1$, the resonance graph $R(B)$ is
connected, is a median graph and has a proper colouring with two colours, and the least $d$ such
that $R(B)$ has an isometric embedding into the hypercube $Q_d$ is the number of classes of the
equivalence relation on the edges of $R(B)$ generated by the Djoković–Winkler relation $\Theta$.

Source: H. Zhang, P. C. B. Lam and W. C. Shiu, *Resonance Graphs and a Binary Coding for the
1-Factors of Benzenoid Systems*, SIAM Journal on Discrete Mathematics 22 (2008), 971–984,
https://doi.org/10.1137/070699287 (not read; unverified), as cited in Z. Che, *Isometric embeddings
of resonance graphs as finite distributive lattices*, arXiv:2410.07411v1 (2024), §1, p. 2, for the
median property, and in H. Zhang, *Z-transformation graphs of perfect matchings of plane bipartite
graphs: a survey*, MATCH Communications in Mathematical and in Computer Chemistry 56 (2006),
457–476, https://match.pmf.kg.ac.rs/electronic_versions/Match56/n3/match56n3_457-476.pdf, §6,
Theorem 6.2, p. 468, where it appears as a 2004 preprint by Lam, Shiu and Zhang; Che also states
there that a resonance graph is connected exactly when the graph is weakly elementary, as benzenoid
graphs are; F. Zhang, X. Guo and R. Chen, *Z-transformation graphs of perfect matchings of hexagonal
systems*, Discrete Mathematics 72 (1988), 405–415, https://doi.org/10.1016/0012-365x(88)90233-6 (not
read; unverified), as cited in Zhang's survey, §3, pp. 461–462, Theorems 3.1 and 3.2, for
bipartiteness and connectedness; D. Ž. Djoković, *Distance-preserving subgraphs of hypercubes*,
Journal of Combinatorial Theory, Series B 14 (1973), 263–267,
https://doi.org/10.1016/0095-8956(73)90010-5 (not read; unverified), as cited in Che's paper, §2.1,
p. 3, for the number of $\Theta$-classes of a partial cube as its isometric dimension. -/
public theorem_wanted resonanceGraph_median (B : BenzenoidSystem)
    (hK : 1 ≤ kekuleCount B.graph) :
    (resonanceGraph B).Connected ∧ IsMedianGraph (resonanceGraph B) ∧
      (resonanceGraph B).Colorable 2 ∧
      IsLeast {d : ℕ | ∃ f : (KekuleStructure B) → Fin d → Bool,
          IsHypercubeEmbedding (resonanceGraph B) d f}
        (Nat.card (Quot (djokovicWinkler (resonanceGraph B))))

end WantedExt.Chemistry.BenzenoidsFullerenes
