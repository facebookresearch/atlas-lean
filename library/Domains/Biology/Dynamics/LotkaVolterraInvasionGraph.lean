/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorLotkaVolterra
public import Domains.Biology.Dynamics.SecantCriterion
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Analysis.ODE.Transform

/-!
# Invasion graphs and connections of Lotka–Volterra systems

For species indexed by a finite type `ι`, growth rates `b : ι → ℝ` and an interaction matrix
`A : Matrix ι ι ℝ`, the Lotka–Volterra system is `u_i' = u_i (b_i + ∑_j A_ij u_j)` (the field
`lvField b A`) on the closed orthant `u ≥ 0`. Following Almaraz, Kalita, Langa and
Soler-Toscano (§§2–4) (not read; unverified), this module defines the objects that compare the
invasion graph of the system with the graph of its connections.

## Main definitions

* `IsCommunityEquilibrium b A I u`: `u` is a nonnegative equilibrium with `u_i > 0` exactly for
  `i ∈ I`.
* `admissibleCommunities b A`: the family `𝓔` of the sets `I` that have such an equilibrium.
* `communityEquilibrium b A I`: the equilibrium `u*(I)` of an admissible community `I`, picked by
  the axiom of choice (`0` when `I` has no equilibrium).
* `invasionRate b A I i`: the invasion rate `r_i(I) = b_i + ∑_{j ∈ I} A_ij u*_j(I)`.
* `lvInvasionGraph b A`: the invasion graph on `𝓔`, loops included.
* `HasConnectingSolution b A p q`: a solution on all of `ℝ`, in the closed orthant, tending to `p`
  as `t → -∞` and to `q` as `t → ∞`.
* `connectionGraph b A`: the graph of connections on `𝓔`, loops included.
* `IsFaceGASS b A J w`: `w` is a globally asymptotically stable stationary point of the system
  restricted to the face of the closed orthant where the species outside `J` are absent: it is
  stable relative to the face, and it attracts every solution that starts in the face at a point
  positive at each species where `w` is.

Volterra–Lyapunov stability of `A` (some positive diagonal `D` makes `DA + AᵀD` negative definite)
is `IsDiagonallyStable A`.

## Unfolding lemmas

`isCommunityEquilibrium_iff`, `mem_admissibleCommunities_iff`, `invasionRate_def`,
`lvInvasionGraph_adj`, `hasConnectingSolution_iff`, `connectionGraph_adj` and `isFaceGASS_iff`
unfold the corresponding definitions above. For `communityEquilibrium`,
`communityEquilibrium_of_notMem` gives `u*(I) = 0` for a set `I` with no equilibrium, and
`isCommunityEquilibrium_communityEquilibrium` gives the defining property of `u*(I)` for an
admissible `I`.

## Elementary facts proved here

* `isDiagonallyStable_submatrix`: principal submatrices (more generally, reindexings along an
  injective map) of a Volterra–Lyapunov stable matrix are Volterra–Lyapunov stable.
* `IsCommunityEquilibrium.eq_of_isDiagonallyStable`, `communityEquilibrium_eq`: for a
  Volterra–Lyapunov stable `A`, a community has at most one equilibrium, and `u*(I)` equals every
  equilibrium of `I`.
* `isCommunityEquilibrium_communityEquilibrium`: `u*(I)` is an equilibrium of the admissible
  community `I`.
* `invasionRate_empty`, `invasionRate_eq_zero_of_mem`: `r_i(∅) = b_i`, and `r_i(I) = 0` for
  `i ∈ I ∈ 𝓔`.
* `lvInvasionGraph_adj_self`, `hasConnectingSolution_self`, `connectionGraph_adj_self`: both
  graphs have a loop at every admissible community; the constant curve at a nonnegative stationary
  point is a connecting solution from that point to itself.

## Implementation notes

* Both edge relations are those of the ATLAS roadmap page *Invasion graph equals the graph of
  connections for Volterra–Lyapunov stable Lotka–Volterra systems*, loops included. In the
  construction of Almaraz, Kalita, Langa and Soler-Toscano, the invasion graph
  (§4, Algorithm 15) (not read; unverified) also requires `I ≠ J`, and the graph of connections
  (§4, Definition 17) (not read; unverified) does not.
* A connection is a solution defined for all real times whose coordinates stay nonnegative:
  Almaraz, Kalita, Langa and Soler-Toscano study the system on the closed orthant
  (§2, Theorem 8) (not read; unverified).
* `IsFaceGASS` asks for a stationary point of the face that is Lyapunov stable relative to the
  face, the stability part of the global asymptotic stability of the ATLAS roadmap page, and that
  attracts every solution starting in the face at a point positive at each species where the
  stationary point is positive. Almaraz, Kalita, Langa and Soler-Toscano state the attraction with
  this basin (§2, Theorem 5) (not read; unverified).
* `communityEquilibrium` picks an equilibrium of `I` by choice when one exists and is `0`
  otherwise; uniqueness, which needs the stability of `A`, is a separate lemma.

## References

* [P. Almaraz, P. Kalita, J. A. Langa and F. Soler-Toscano, *Structural stability of invasion
  graphs for Lotka–Volterra systems* (§§2–4) (not read; unverified)][almaraz2024structural]
-/

public section

open Filter Matrix Set
open scoped Topology
open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra (lvField)
open WantedExt.Biology.Biophysics.SecantCriterionWanted (IsDiagonallyStable)

namespace Domains.Biology.Dynamics.LotkaVolterraInvasionGraph

variable {ι : Type*} [Fintype ι]

/-! ### Communities and invasion rates -/

/-- **Equilibrium of a community of a Lotka–Volterra system.** Let $\iota$ be a finite set of
species, $b = (b_i)_{i \in \iota}$ real growth rates and $A = (a_{ij})_{i, j \in \iota}$ a real
interaction matrix. A point $u \in \mathbb R^\iota$ is an equilibrium of the community
$I \subseteq \iota$ when it is a stationary point of the Lotka–Volterra system
$\dot u_i = u_i \bigl(b_i + \sum_j a_{ij} u_j\bigr)$, every coordinate $u_i$ is nonnegative, and
$u_i > 0$ exactly when $i \in I$.

Source: [P. Almaraz, P. Kalita, J. A. Langa and F. Soler-Toscano, *Structural stability of
invasion graphs for Lotka–Volterra systems*
(§3, Definition 9) (not read; unverified)][almaraz2024structural]. -/
def IsCommunityEquilibrium (b : ι → ℝ) (A : Matrix ι ι ℝ) (I : Finset ι) (u : ι → ℝ) : Prop :=
  lvField b A u = 0 ∧ 0 ≤ u ∧ ∀ i, 0 < u i ↔ i ∈ I

/-- **Admissible communities of a Lotka–Volterra system.** For a finite set $\iota$ of species,
real growth rates $b = (b_i)_{i \in \iota}$ and a real interaction matrix
$A = (a_{ij})_{i, j \in \iota}$, the family $\mathcal E$ of admissible communities consists of the
sets $I \subseteq \iota$ for which the Lotka–Volterra system
$\dot u_i = u_i \bigl(b_i + \sum_j a_{ij} u_j\bigr)$ has a stationary point $u$ with nonnegative
coordinates and $u_i > 0$ exactly when $i \in I$.

Source: [P. Almaraz, P. Kalita, J. A. Langa and F. Soler-Toscano, *Structural stability of
invasion graphs for Lotka–Volterra systems*
(§3, Definition 9) (not read; unverified)][almaraz2024structural]. -/
def admissibleCommunities (b : ι → ℝ) (A : Matrix ι ι ℝ) : Set (Finset ι) :=
  {I | ∃ u, IsCommunityEquilibrium b A I u}

open scoped Classical in
/-- **Equilibrium of an admissible community of a Lotka–Volterra system.** For a finite set
$\iota$ of species, real growth rates $b = (b_i)_{i \in \iota}$, a real interaction matrix
$A = (a_{ij})_{i, j \in \iota}$ and a set $I \subseteq \iota$, the point
$u^*(I) \in \mathbb R^\iota$ is a stationary point of the Lotka–Volterra system
$\dot u_i = u_i \bigl(b_i + \sum_j a_{ij} u_j\bigr)$ with nonnegative coordinates and
$u^*_i(I) > 0$ exactly when $i \in I$, picked by the axiom of choice among such points when there
is one, and $u^*(I) = 0$ when there is none.

Source: [P. Almaraz, P. Kalita, J. A. Langa and F. Soler-Toscano, *Structural stability of
invasion graphs for Lotka–Volterra systems*
(§3, Definition 9) (not read; unverified)][almaraz2024structural], where the authors consider
this equilibrium for admissible communities $I$ only. -/
noncomputable def communityEquilibrium (b : ι → ℝ) (A : Matrix ι ι ℝ) (I : Finset ι) : ι → ℝ :=
  if h : ∃ u, IsCommunityEquilibrium b A I u then h.choose else 0

/-- **Invasion rate of a species into a community of a Lotka–Volterra system.** For a finite set
$\iota$ of species, real growth rates $b = (b_i)_{i \in \iota}$, a real interaction matrix
$A = (a_{ij})_{i, j \in \iota}$, a set $I \subseteq \iota$ and a species $i$, the invasion rate is
$r_i(I) = b_i + \sum_{j \in I} a_{ij} u^*_j(I)$, where $u^*(I)$ is the stationary point of the
Lotka–Volterra system $\dot u_i = u_i \bigl(b_i + \sum_j a_{ij} u_j\bigr)$ with nonnegative
coordinates that are positive exactly on $I$, picked by the axiom of choice when there are
several, and $u^*(I) = 0$ when there is none.

Source: [P. Almaraz, P. Kalita, J. A. Langa and F. Soler-Toscano, *Structural stability of
invasion graphs for Lotka–Volterra systems*
(§4, Definition 12) (not read; unverified)][almaraz2024structural], where the authors define the
invasion rate for admissible communities $I$ only. -/
noncomputable def invasionRate (b : ι → ℝ) (A : Matrix ι ι ℝ) (I : Finset ι) (i : ι) : ℝ :=
  b i + ∑ j ∈ I, A i j * communityEquilibrium b A I j

/-! ### The two graphs -/

/-- **Invasion graph of a Lotka–Volterra system.** For a finite set $\iota$ of species, real
growth rates $b = (b_i)_{i \in \iota}$ and a real interaction matrix
$A = (a_{ij})_{i, j \in \iota}$, the invasion graph is the directed graph whose vertices are the
admissible communities (the sets $I \subseteq \iota$ for which the Lotka–Volterra system
$\dot u_i = u_i \bigl(b_i + \sum_j a_{ij} u_j\bigr)$ has a stationary point $u^*(I)$ with
nonnegative coordinates, positive exactly on $I$), with an edge $I \to J$ exactly when
$r_j(I) > 0$ for every $j \in J \setminus I$ and $r_i(J) < 0$ for every $i \in I \setminus J$;
loops $I \to I$ are not excluded. Here $r_i(I) = b_i + \sum_{j \in I} a_{ij} u^*_j(I)$ is the
invasion rate, with $u^*(I)$ picked by the axiom of choice when there are several such points.

Source: the ATLAS roadmap page *Invasion graph equals the graph of connections for
Volterra–Lyapunov stable Lotka–Volterra systems*; [P. Almaraz, P. Kalita, J. A. Langa and
F. Soler-Toscano, *Structural stability of invasion graphs for Lotka–Volterra systems* (§4,
Algorithm 15) (not read; unverified)][almaraz2024structural], where the authors also require
$I \ne J$ for an edge $I \to J$. -/
def lvInvasionGraph [DecidableEq ι] (b : ι → ℝ) (A : Matrix ι ι ℝ) :
    Digraph (admissibleCommunities b A) where
  Adj I J := (∀ j ∈ (J : Finset ι) \ I, 0 < invasionRate b A I j) ∧
    ∀ i ∈ (I : Finset ι) \ J, invasionRate b A J i < 0

/-- **Connecting solution of a Lotka–Volterra system.** For a finite set $\iota$ of species, real
growth rates $b = (b_i)_{i \in \iota}$, a real interaction matrix $A = (a_{ij})_{i, j \in \iota}$
and points $p, q \in \mathbb R^\iota$, a connecting solution from $p$ to $q$ is a differentiable
curve $\gamma : \mathbb R \to \mathbb R^\iota$ solving the Lotka–Volterra system
$\dot \gamma_i(t) = \gamma_i(t) \bigl(b_i + \sum_j a_{ij} \gamma_j(t)\bigr)$ at every real time
$t$, with $\gamma_i(t) \ge 0$ for all $i$ and $t$, such that $\gamma(t) \to p$ as $t \to -\infty$
and $\gamma(t) \to q$ as $t \to +\infty$. The proposition says that such a solution exists.

Source: [P. Almaraz, P. Kalita, J. A. Langa and F. Soler-Toscano, *Structural stability of
invasion graphs for Lotka–Volterra systems*
(§4, Definition 17) (not read; unverified)][almaraz2024structural]. -/
def HasConnectingSolution (b : ι → ℝ) (A : Matrix ι ι ℝ) (p q : ι → ℝ) : Prop :=
  ∃ γ : ℝ → ι → ℝ, IsIntegralCurve γ (fun _ => lvField b A) ∧ (∀ t, 0 ≤ γ t) ∧
    Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q)

/-- **Graph of connections of a Lotka–Volterra system.** For a finite set $\iota$ of species, real
growth rates $b = (b_i)_{i \in \iota}$ and a real interaction matrix
$A = (a_{ij})_{i, j \in \iota}$, the graph of connections is the directed graph whose vertices are
the admissible communities (the sets $I \subseteq \iota$ for which the Lotka–Volterra system
$\dot u_i = u_i \bigl(b_i + \sum_j a_{ij} u_j\bigr)$ has a stationary point $u^*(I)$ with
nonnegative coordinates, positive exactly on $I$, picked by the axiom of choice when there are
several), with an edge $I \to J$ exactly when some solution
$\gamma : \mathbb R \to \mathbb R^\iota$ of the system, defined for all real times and with
nonnegative coordinates, satisfies $\gamma(t) \to u^*(I)$ as $t \to -\infty$ and
$\gamma(t) \to u^*(J)$ as $t \to +\infty$; constant solutions and loops $I \to I$ are not
excluded.

Source: [P. Almaraz, P. Kalita, J. A. Langa and F. Soler-Toscano, *Structural stability of
invasion graphs for Lotka–Volterra systems*
(§4, Definition 17) (not read; unverified)][almaraz2024structural]. -/
def connectionGraph (b : ι → ℝ) (A : Matrix ι ι ℝ) : Digraph (admissibleCommunities b A) where
  Adj I J := HasConnectingSolution b A (communityEquilibrium b A I) (communityEquilibrium b A J)

/-- **Globally asymptotically stable stationary point of a face of a Lotka–Volterra system.** For
a finite set $\iota$ of species, real growth rates $b = (b_i)_{i \in \iota}$, a real interaction
matrix $A = (a_{ij})_{i, j \in \iota}$ and a set $J \subseteq \iota$, a point
$w \in \mathbb R^\iota$ is a globally asymptotically stable stationary point (GASS) of the
Lotka–Volterra system $\dot u_i = u_i \bigl(b_i + \sum_j a_{ij} u_j\bigr)$ restricted to the face
$\{u : u_i \ge 0 \text{ for all } i,\ u_i = 0 \text{ for } i \notin J\}$ when $w$ is a stationary
point of the system lying in this face; $w$ is stable relative to the face: for every
$\varepsilon > 0$ there is $\delta > 0$ such that every solution
$\gamma : [0, \infty) \to \mathbb R^\iota$ of the system that starts in the face with
$\lvert \gamma_i(0) - w_i \rvert < \delta$ for every $i$ satisfies
$\lvert \gamma_i(t) - w_i \rvert < \varepsilon$ for every $i$ and every $t \ge 0$; and every
solution $\gamma : [0, \infty) \to \mathbb R^\iota$ of the system that starts in the face with
$\gamma_i(0) > 0$ for every $i$ with $w_i > 0$ satisfies $\gamma(t) \to w$ as $t \to +\infty$.

Source: the ATLAS roadmap page *Invasion graph equals the graph of connections for
Volterra–Lyapunov stable Lotka–Volterra systems*, for global asymptotic stability;
[P. Almaraz, P. Kalita, J. A. Langa and F. Soler-Toscano, *Structural stability of invasion graphs
for Lotka–Volterra systems* (§2, Theorem 5 and Corollary 6; §4, Theorem 18 and
Algorithm 19) (not read; unverified)][almaraz2024structural], for the attraction property with
this basin. -/
def IsFaceGASS (b : ι → ℝ) (A : Matrix ι ι ℝ) (J : Finset ι) (w : ι → ℝ) : Prop :=
  lvField b A w = 0 ∧ 0 ≤ w ∧ (∀ i ∉ J, w i = 0) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ γ : ℝ → ι → ℝ, IsIntegralCurveOn γ (fun _ => lvField b A) (Ici 0) →
      0 ≤ γ 0 → (∀ i ∉ J, γ 0 i = 0) → dist (γ 0) w < δ → ∀ t, 0 ≤ t → dist (γ t) w < ε) ∧
    ∀ γ : ℝ → ι → ℝ, IsIntegralCurveOn γ (fun _ => lvField b A) (Ici 0) → 0 ≤ γ 0 →
      (∀ i ∉ J, γ 0 i = 0) → (∀ i, 0 < w i → 0 < γ 0 i) → Tendsto γ atTop (𝓝 w)

/-! ### Unfolding lemmas -/

section Unfolding

variable {b : ι → ℝ} {A : Matrix ι ι ℝ}

-- Unfolds `IsCommunityEquilibrium`.
theorem isCommunityEquilibrium_iff {I : Finset ι} {u : ι → ℝ} :
    IsCommunityEquilibrium b A I u ↔ lvField b A u = 0 ∧ 0 ≤ u ∧ ∀ i, 0 < u i ↔ i ∈ I := by
  rw [IsCommunityEquilibrium]

-- Unfolds membership in `admissibleCommunities`.
theorem mem_admissibleCommunities_iff {I : Finset ι} :
    I ∈ admissibleCommunities b A ↔ ∃ u, IsCommunityEquilibrium b A I u := by
  rw [admissibleCommunities, Set.mem_ofPred_eq]

-- The chosen equilibrium of a set with no equilibrium is `0`.
theorem communityEquilibrium_of_notMem {I : Finset ι} (hI : I ∉ admissibleCommunities b A) :
    communityEquilibrium b A I = 0 := by
  rw [mem_admissibleCommunities_iff] at hI
  rw [communityEquilibrium, dite_eq_right_of_eq_false (eq_false hI)]

-- Unfolds `invasionRate`.
theorem invasionRate_def (I : Finset ι) (i : ι) :
    invasionRate b A I i = b i + ∑ j ∈ I, A i j * communityEquilibrium b A I j := by
  rw [invasionRate]

-- Unfolds the adjacency of `lvInvasionGraph`.
theorem lvInvasionGraph_adj [DecidableEq ι] {I J : admissibleCommunities b A} :
    (lvInvasionGraph b A).Adj I J ↔ (∀ j ∈ (J : Finset ι) \ I, 0 < invasionRate b A I j) ∧
      ∀ i ∈ (I : Finset ι) \ J, invasionRate b A J i < 0 := by
  rw [lvInvasionGraph]

-- Unfolds `HasConnectingSolution`.
theorem hasConnectingSolution_iff {p q : ι → ℝ} :
    HasConnectingSolution b A p q ↔ ∃ γ : ℝ → ι → ℝ, IsIntegralCurve γ (fun _ => lvField b A) ∧
      (∀ t, 0 ≤ γ t) ∧ Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q) := by
  rw [HasConnectingSolution]

-- Unfolds the adjacency of `connectionGraph`.
theorem connectionGraph_adj {I J : admissibleCommunities b A} :
    (connectionGraph b A).Adj I J ↔
      HasConnectingSolution b A (communityEquilibrium b A I) (communityEquilibrium b A J) := by
  rw [connectionGraph]

-- Unfolds `IsFaceGASS`.
theorem isFaceGASS_iff {J : Finset ι} {w : ι → ℝ} :
    IsFaceGASS b A J w ↔ lvField b A w = 0 ∧ 0 ≤ w ∧ (∀ i ∉ J, w i = 0) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ γ : ℝ → ι → ℝ, IsIntegralCurveOn γ (fun _ => lvField b A) (Ici 0) →
        0 ≤ γ 0 → (∀ i ∉ J, γ 0 i = 0) → dist (γ 0) w < δ → ∀ t, 0 ≤ t → dist (γ t) w < ε) ∧
      ∀ γ : ℝ → ι → ℝ, IsIntegralCurveOn γ (fun _ => lvField b A) (Ici 0) → 0 ≤ γ 0 →
        (∀ i ∉ J, γ 0 i = 0) → (∀ i, 0 < w i → 0 < γ 0 i) → Tendsto γ atTop (𝓝 w) := by
  rw [IsFaceGASS]

end Unfolding

/-! ### Elementary facts -/

variable {b : ι → ℝ} {A : Matrix ι ι ℝ} {I : Finset ι} {u v : ι → ℝ}

-- Principal submatrices of a Volterra–Lyapunov stable matrix are Volterra–Lyapunov stable, and so
-- is every reindexing along an injective map (as in Almaraz, Kalita, Langa and Soler-Toscano,
-- §3, proof of Lemma 10 (not read; unverified)).
theorem isDiagonallyStable_submatrix [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hA : IsDiagonallyStable A) {e : κ → ι} (he : Function.Injective e) :
    IsDiagonallyStable (A.submatrix e e) := by
  obtain ⟨d, hd, hM⟩ := hA
  refine ⟨d ∘ e, fun k => hd (e k), ?_⟩
  convert hM.submatrix he using 1
  ext k l
  simp [diagonal_mul, mul_diagonal]

-- The coordinates of an equilibrium of `I` vanish outside `I`.
theorem IsCommunityEquilibrium.eq_zero_of_notMem (hu : IsCommunityEquilibrium b A I u) {i : ι}
    (hi : i ∉ I) : u i = 0 :=
  le_antisymm (not_lt.mp fun h => hi ((hu.2.2 i).1 h)) (hu.2.1 i)

-- On `I`, an equilibrium of `I` makes the per-capita growth rate vanish.
theorem IsCommunityEquilibrium.growth_eq_zero (hu : IsCommunityEquilibrium b A I u) {i : ι}
    (hi : i ∈ I) : b i + ∑ j, A i j * u j = 0 := by
  have h := congrFun hu.1 i
  simp only [lvField, Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left ((hu.2.2 i).2 hi).ne'

-- For a Volterra–Lyapunov stable `A`, a community has at most one equilibrium (as in Almaraz,
-- Kalita, Langa and Soler-Toscano, §2, after Definition 4 (not read; unverified)).
theorem IsCommunityEquilibrium.eq_of_isDiagonallyStable [DecidableEq ι]
    (hA : IsDiagonallyStable A) (hu : IsCommunityEquilibrium b A I u)
    (hv : IsCommunityEquilibrium b A I v) : u = v := by
  obtain ⟨d, -, hM⟩ := hA
  by_contra hne
  have hx : u - v ≠ 0 := sub_ne_zero.mpr hne
  have key : ∀ i, (u - v) i * (A *ᵥ (u - v)) i = 0 := by
    intro i
    by_cases hi : i ∈ I
    · have h1 := hu.growth_eq_zero hi
      have h2 := hv.growth_eq_zero hi
      have : (A *ᵥ (u - v)) i = 0 := by
        simp only [mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linarith
      rw [this, mul_zero]
    · rw [Pi.sub_apply, hu.eq_zero_of_notMem hi, hv.eq_zero_of_notMem hi, sub_zero, zero_mul]
  have hpos := hM.dotProduct_mulVec_pos hx
  have hzero : star (u - v) ⬝ᵥ ((-(diagonal d * A + Aᵀ * diagonal d)) *ᵥ (u - v)) = 0 := by
    rw [star_trivial, neg_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_neg,
      dotProduct_add, dotProduct_mulVec (u - v) Aᵀ, vecMul_transpose]
    simp only [mulVec_diagonal, dotProduct]
    have h1 : ∑ i, (u - v) i * (d i * (A *ᵥ (u - v)) i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [mul_left_comm, key i, mul_zero]
    have h2 : ∑ i, (A *ᵥ (u - v)) i * (d i * (u - v) i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [mul_left_comm, mul_comm ((A *ᵥ (u - v)) i), key i,
        mul_zero]
    rw [h1, h2, add_zero, neg_zero]
  exact hpos.ne' hzero

-- The chosen equilibrium of an admissible community is an equilibrium of it.
theorem isCommunityEquilibrium_communityEquilibrium (hI : I ∈ admissibleCommunities b A) :
    IsCommunityEquilibrium b A I (communityEquilibrium b A I) := by
  have h : ∃ w, IsCommunityEquilibrium b A I w := hI
  rw [communityEquilibrium, dite_eq_left_of_eq_true (eq_true h)]
  exact Exists.choose_spec _

-- For a Volterra–Lyapunov stable `A`, the chosen equilibrium of `I` is its equilibrium.
theorem communityEquilibrium_eq [DecidableEq ι] (hA : IsDiagonallyStable A)
    (hu : IsCommunityEquilibrium b A I u) : communityEquilibrium b A I = u :=
  (isCommunityEquilibrium_communityEquilibrium ⟨u, hu⟩).eq_of_isDiagonallyStable hA hu

-- `r_i(∅) = b_i` (the convention of Almaraz, Kalita, Langa and Soler-Toscano,
-- §4, Definition 12 (not read; unverified)).
@[simp]
theorem invasionRate_empty (i : ι) : invasionRate b A ∅ i = b i := by
  simp [invasionRate]

-- For an admissible community `I`, `r_i(I) = 0` for every `i ∈ I` (as in Almaraz, Kalita, Langa
-- and Soler-Toscano, §4, Remark 13 (not read; unverified)).
theorem invasionRate_eq_zero_of_mem (hI : I ∈ admissibleCommunities b A) {i : ι} (hi : i ∈ I) :
    invasionRate b A I i = 0 := by
  have hu := isCommunityEquilibrium_communityEquilibrium hI
  rw [invasionRate, Finset.sum_subset (Finset.subset_univ I) fun j _ hj => by
    rw [hu.eq_zero_of_notMem hj, mul_zero]]
  exact hu.growth_eq_zero hi

-- Both edge conditions are vacuous for `J = I`, so the invasion graph has a loop at every vertex.
theorem lvInvasionGraph_adj_self [DecidableEq ι] (I : admissibleCommunities b A) :
    (lvInvasionGraph b A).Adj I I :=
  ⟨fun j hj => by simp at hj, fun i hi => by simp at hi⟩

-- The constant curve at a nonnegative stationary point connects that point to itself.
theorem hasConnectingSolution_self (hu : lvField b A u = 0) (hu0 : 0 ≤ u) :
    HasConnectingSolution b A u u :=
  ⟨fun _ => u, isIntegralCurve_const fun _ => hu, fun _ => hu0, tendsto_const_nhds,
    tendsto_const_nhds⟩

-- The constant solution at its equilibrium gives the graph of connections a loop at every vertex.
theorem connectionGraph_adj_self (I : admissibleCommunities b A) :
    (connectionGraph b A).Adj I I :=
  have hu := isCommunityEquilibrium_communityEquilibrium I.2
  hasConnectingSolution_self hu.1 hu.2.1

end Domains.Biology.Dynamics.LotkaVolterraInvasionGraph
