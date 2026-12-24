/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.LotkaVolterraInvasionGraph
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Invasion graph and graph of connections of Volterra–Lyapunov stable Lotka–Volterra systems

For a Volterra–Lyapunov stable interaction matrix `A` (`IsDiagonallyStable A`) and any growth
rates `b`, Almaraz, Kalita, Langa and Soler-Toscano state (§4, Corollary 24) (not read; unverified)
that the invasion graph of the Lotka–Volterra system `u_i' = u_i (b_i + ∑_j A_ij u_j)` is a
subgraph of its graph of connections, and that the two graphs coincide when every admissible
equilibrium is hyperbolic.

`lvInvasionGraph_eq_connectionGraph` states this as one conjunction, with the objects of
`Domains.Biology.Dynamics.LotkaVolterraInvasionGraph`. The conjunction also states that principal
submatrices of `A` are Volterra–Lyapunov stable; that solutions starting in the closed orthant
exist for all `t ≥ 0`, stay in it, are unique and depend continuously on time and initial value;
that each face of the closed orthant carries exactly one globally asymptotically stable stationary
point; that each community has at most one equilibrium; the invasion rates into the empty
community and of resident species; the form of the linearization at an admissible equilibrium;
that for an admissible community `I` and every `J ⊇ I` whose added species all have positive
invasion rates into `I`, a solution staying in the face of `J` connects `u*(I)` to a globally
asymptotically stable stationary point of that face; and that for every edge `I₁ → I₂` of the
invasion graph, `u*(I₂)` is a globally asymptotically stable stationary point of the face of
`I₁ ∪ I₂` and `I₁ → I₂` is an edge of the graph of connections. Some of its clauses are proved
there: `isDiagonallyStable_submatrix`, `IsCommunityEquilibrium.eq_of_isDiagonallyStable`,
`invasionRate_empty` and `invasionRate_eq_zero_of_mem`, as are the loops of both graphs at every
admissible community (`lvInvasionGraph_adj_self`, `connectionGraph_adj_self`).

Both graphs are those of the ATLAS roadmap page, loops included. The linearization at `u*(I)` is
the matrix of the Fréchet derivative of `lvField b A` at `u*(I)` (`LinearMap.toMatrix'`); its
eigenvalues within the face of `I` are the complex eigenvalues of its block on `I × I`, and the
eigenvalues transverse to the face are encoded by its rows outside `I`, each of which is `r_i(I)` on
the diagonal and `0` elsewhere.

## References

* [P. Almaraz, P. Kalita, J. A. Langa and F. Soler-Toscano, *Structural stability of invasion
  graphs for Lotka–Volterra systems* (§§2–4) (not read; unverified)][almaraz2024structural]
-/

public section

open Filter Matrix Set
open scoped Topology
open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra (lvField)
open WantedExt.Biology.Biophysics.SecantCriterionWanted (IsDiagonallyStable)
open Domains.Biology.Dynamics.LotkaVolterraInvasionGraph

namespace WantedExt.Biology.LotkaVolterraInvasionGraphWanted

/-- **Invasion graph and connections of a Volterra–Lyapunov stable Lotka–Volterra system.** Let
$\iota$ be a finite set of species, $b = (b_i)_{i \in \iota}$ real growth rates and
$A = (a_{ij})_{i, j \in \iota}$ a real matrix that is Volterra–Lyapunov stable: some diagonal
matrix $D$ with positive diagonal entries makes $DA + A^{\mathsf T} D$ negative definite. Consider
the Lotka–Volterra system $\dot u_i = u_i \bigl(b_i + \sum_j a_{ij} u_j\bigr)$ on the closed
orthant $\mathbb R^\iota_{\ge 0}$. A set $I \subseteq \iota$ is an admissible community when the
system has a stationary point with nonnegative coordinates that are positive exactly on $I$;
$\mathcal E$ denotes the family of admissible communities and $u^*(I)$ the stationary point of
$I \in \mathcal E$. The invasion rate of species $i$ into $I$ is
$r_i(I) = b_i + \sum_{j \in I} a_{ij} u^*_j(I)$. The invasion graph on $\mathcal E$ has an edge
$I \to J$ when $r_j(I) > 0$ for every $j \in J \setminus I$ and $r_i(J) < 0$ for every
$i \in I \setminus J$, loops $I \to I$ included. The graph of connections on $\mathcal E$ has an
edge $I \to J$ when some solution $\gamma : \mathbb R \to \mathbb R^\iota_{\ge 0}$ of the system,
defined for all real times, satisfies $\gamma(t) \to u^*(I)$ as $t \to -\infty$ and
$\gamma(t) \to u^*(J)$ as $t \to +\infty$, constant solutions and loops included. For
$J \subseteq \iota$ let
$F_J = \{u \in \mathbb R^\iota_{\ge 0} : u_i = 0 \text{ for } i \notin J\}$; a globally
asymptotically stable stationary point (GASS) of the system restricted to $F_J$ is a stationary
point $w \in F_J$ that is stable relative to $F_J$ (for every $\varepsilon > 0$ there is
$\delta > 0$ such that every solution on $[0, \infty)$ starting at a point of $F_J$ within distance
$\delta$ of $w$ stays within distance $\varepsilon$ of $w$, distances taken in the maximum norm)
and such that every solution on $[0, \infty)$ starting at a point of $F_J$ that is positive at
every species where $w$ is positive tends to $w$ as $t \to +\infty$. Then:

1. for every $I \subseteq \iota$ the principal submatrix $(a_{ij})_{i, j \in I}$ is
   Volterra–Lyapunov stable;
2. there is a map $\Phi : \mathbb R \times \mathbb R^\iota \to \mathbb R^\iota$ such that for
   every $x \in \mathbb R^\iota_{\ge 0}$ the curve $t \mapsto \Phi(t, x)$ is a solution on
   $[0, \infty)$ with $\Phi(0, x) = x$ and $\Phi(t, x) \in \mathbb R^\iota_{\ge 0}$ for every
   $t \ge 0$, every solution on $[0, \infty)$ starting at $x$ agrees with it on $[0, \infty)$, and
   $(t, x) \mapsto \Phi(t, x)$ is continuous on $[0, \infty) \times \mathbb R^\iota_{\ge 0}$;
3. for every $J \subseteq \iota$ the system restricted to $F_J$ has exactly one GASS (for
   $J = \iota$ this is the GASS of the system on the closed orthant);
4. every set $I \subseteq \iota$ has at most one stationary point with nonnegative coordinates
   that are positive exactly on $I$;
5. $r_i(\emptyset) = b_i$ for every species $i$, and $r_i(I) = 0$ for every $I \in \mathcal E$ and
   $i \in I$;
6. for every $I \in \mathcal E$, let $L$ be the matrix of the derivative at $u^*(I)$ of the vector
   field $u \mapsto \bigl(u_i (b_i + \sum_j a_{ij} u_j)\bigr)_{i \in \iota}$: for every
   $i \notin I$, row $i$ of $L$ has the diagonal entry $L_{ii} = r_i(I)$ and $L_{ij} = 0$ for
   every $j \ne i$; every complex eigenvalue of the block $(L_{ij})_{i, j \in I}$ within the face of
   $I$ has negative real part; and the complex eigenvalues of $L$ are those of this block together
   with the numbers $r_i(I)$, $i \notin I$;
7. (invasion leads to the GASS of the enlarged community) if $I \in \mathcal E$, $I \subseteq J$
   and $r_j(I) > 0$ for every $j \in J \setminus I$, then there are a GASS $w$ of the system
   restricted to $F_J$ and a solution $\gamma$ of the system, defined for all real times and
   staying in $F_J$, with $\gamma(t) \to u^*(I)$ as $t \to -\infty$ and $\gamma(t) \to w$ as
   $t \to +\infty$;
8. (edges are realised) if the invasion graph has an edge $I_1 \to I_2$, a loop $I_1 = I_2$
   included, then $u^*(I_2)$ is a GASS of the system restricted to $F_{I_1 \cup I_2}$, and the
   graph of connections has the edge $I_1 \to I_2$;
9. (coincidence) the invasion graph is a subgraph of the graph of connections, and if every
   admissible equilibrium is hyperbolic, in the sense that $r_i(J) \ne 0$ for every
   $J \in \mathcal E$ and every $i \notin J$, then the two graphs are equal.

Source: the ATLAS roadmap page *Invasion graph equals the graph of connections for
Volterra–Lyapunov stable Lotka–Volterra systems*; [P. Almaraz, P. Kalita, J. A. Langa and
F. Soler-Toscano, *Structural stability of invasion graphs for Lotka–Volterra systems* (§2,
Definition 3, Theorems 5 and 8, Corollary 6 and the discussion after Definition 4; §3,
linearization (2), Definition 9, Lemmas 10 and 11; §4, Definition 12, Remarks 13 and 14,
Algorithm 15, Lemma 16, Definition 17, Theorem 18, Algorithm 19, Corollary 22, Theorem 23,
Corollary 24 and Remark 25) (not read; unverified)][almaraz2024structural]. In the authors'
construction an edge $I \to J$ of the invasion graph also requires $I \ne J$
(§4, Algorithm 15) (not read; unverified). -/
theorem_wanted lvInvasionGraph_eq_connectionGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : IsDiagonallyStable A) (b : ι → ℝ) :
    (∀ I : Finset ι, IsDiagonallyStable (A.submatrix ((↑) : I → ι) ((↑) : I → ι))) ∧
    (∃ Φ : ℝ → (ι → ℝ) → ι → ℝ,
      (∀ x, 0 ≤ x →
        Φ 0 x = x ∧ IsIntegralCurveOn (fun t => Φ t x) (fun _ => lvField b A) (Ici 0) ∧
          ∀ t, 0 ≤ t → 0 ≤ Φ t x) ∧
      (∀ x, 0 ≤ x → ∀ γ : ℝ → ι → ℝ, γ 0 = x →
        IsIntegralCurveOn γ (fun _ => lvField b A) (Ici 0) → EqOn γ (fun t => Φ t x) (Ici 0)) ∧
      ContinuousOn (fun p : ℝ × (ι → ℝ) => Φ p.1 p.2) (Ici (0 : ℝ) ×ˢ Ici (0 : ι → ℝ))) ∧
    (∀ J : Finset ι, ∃! w, IsFaceGASS b A J w) ∧
    (∀ (I : Finset ι) (u v : ι → ℝ),
      IsCommunityEquilibrium b A I u → IsCommunityEquilibrium b A I v → u = v) ∧
    (∀ i, invasionRate b A ∅ i = b i) ∧
    (∀ I ∈ admissibleCommunities b A, ∀ i ∈ I, invasionRate b A I i = 0) ∧
    (∀ I ∈ admissibleCommunities b A, ∀ L : Matrix ι ι ℝ,
      L = LinearMap.toMatrix'
        (fderiv ℝ (lvField b A) (communityEquilibrium b A I) : (ι → ℝ) →ₗ[ℝ] ι → ℝ) →
      (∀ i ∉ I, ∀ j, L i j = if j = i then invasionRate b A I i else 0) ∧
        (L.submatrix ((↑) : I → ι) ((↑) : I → ι)).IsHurwitz ∧
        spectrum ℂ (L.map (algebraMap ℝ ℂ)) =
          spectrum ℂ ((L.submatrix ((↑) : I → ι) ((↑) : I → ι)).map (algebraMap ℝ ℂ)) ∪
            (fun i => (invasionRate b A I i : ℂ)) '' {i | i ∉ I}) ∧
    (∀ I ∈ admissibleCommunities b A, ∀ J : Finset ι, I ⊆ J →
      (∀ j ∈ J \ I, 0 < invasionRate b A I j) →
        ∃ w, IsFaceGASS b A J w ∧ ∃ γ : ℝ → ι → ℝ, IsIntegralCurve γ (fun _ => lvField b A) ∧
          (∀ t, 0 ≤ γ t ∧ ∀ i ∉ J, γ t i = 0) ∧
          Tendsto γ atBot (𝓝 (communityEquilibrium b A I)) ∧ Tendsto γ atTop (𝓝 w)) ∧
    (∀ I₁ I₂ : admissibleCommunities b A, (lvInvasionGraph b A).Adj I₁ I₂ →
      IsFaceGASS b A ((I₁ : Finset ι) ∪ I₂) (communityEquilibrium b A I₂) ∧
        (connectionGraph b A).Adj I₁ I₂) ∧
    lvInvasionGraph b A ≤ connectionGraph b A ∧
    ((∀ J ∈ admissibleCommunities b A, ∀ i ∉ J, invasionRate b A J i ≠ 0) →
      lvInvasionGraph b A = connectionGraph b A)

end WantedExt.Biology.LotkaVolterraInvasionGraphWanted
