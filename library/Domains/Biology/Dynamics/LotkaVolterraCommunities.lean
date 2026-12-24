/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorLotkaVolterra
public import Domains.Biology.StatisticalGenetics.TwinConcordanceSusceptibility
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card

/-!
# Communities and their stability in Lotka–Volterra systems

For species indexed by a finite type `ι`, growth rates `a : ι → ℝ` and an interaction matrix
`B : Matrix ι ι ℝ`, the Lotka–Volterra system is `p_i' = p_i (a_i - (B p)_i)`, the vector field
`MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra.lvField a (-B)` of the module
`Domains.Biology.Dynamics.ReplicatorLotkaVolterra`; `IsSolution` is a solution on `[0, ∞)`.

The community of a state `p` is its support `{i | 0 < p i}` (`community`). An equilibrium
(`IsEquilibrium`) is a state with nonnegative entries and `a_i = (B p)_i` on its community. It is
internally stable (`IsInternallyStable`) when the community matrix `-diag(p_I) B_II` of its
community `I` is Hurwitz (`Matrix.IsHurwitz`), `Q`-stable (`IsQStable`) when moreover its
community lies in `Q` and no species of `Q` outside it can invade (`a_i < (B p)_i`), and strictly
stable (`IsStrictlyStable`) when it is stable against invasion by every species. `IsQSaturated`
is the weak form of `Q`-stability with `a_i ≤ (B p)_i`, without internal stability.

A matrix is D-stable (`IsDStable`) when it stays Hurwitz after multiplying it on the left by any
positive diagonal matrix, and an equilibrium is internally D-stable (`IsInternallyDStable`) when
`-B_II` is D-stable. The Jacobian of the system at a state is `jacobian`, and
`IsLinearlyAttracting` says that the solutions of a linear system starting in a given set tend
to `0`.

## References

* [W. E. Hong and R. L. Pego, *Exclusion and multiplicity for stable communities in
  Lotka-Volterra systems* (Sections 2–4)][hong2021exclusion] (not read; unverified)
-/

public section

open Matrix Filter
open scoped Topology

namespace Domains.Biology.Dynamics.LotkaVolterraCommunities

open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra (lvField)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Equilibria and their communities -/

/-- **Community of a state.** For a state $p \in \mathbb{R}^{\iota}$ of a Lotka–Volterra system,
its community is its support $\operatorname{spt} p = \{i : p_i > 0\}$, the set of species present
in it. It is
`Domains.Biology.StatisticalGenetics.TwinConcordanceSusceptibility.susceptibleGenotypes`, the set of
indices with a positive entry, under its ecological name.

Source: [W. E. Hong and R. L. Pego, *Exclusion and multiplicity for stable communities in
Lotka-Volterra systems* (Section 2.1)][hong2021exclusion] (not read; unverified). -/
noncomputable abbrev community (p : ι → ℝ) : Finset ι :=
  Domains.Biology.StatisticalGenetics.TwinConcordanceSusceptibility.susceptibleGenotypes p

-- Unfolds membership in `community`.
omit [DecidableEq ι] in
theorem mem_community_iff {p : ι → ℝ} {i : ι} : i ∈ community p ↔ 0 < p i := by
  simp [community,
    Domains.Biology.StatisticalGenetics.TwinConcordanceSusceptibility.susceptibleGenotypes]

/-- **Equilibrium of a Lotka–Volterra system.** For growth rates $a$ and an interaction matrix
$B$, a state $p$ is an equilibrium of $p_i' = p_i (a_i - (B p)_i)$ in the closed orthant when
$p_i \ge 0$ for every species $i$ and $a_i = (B p)_i$ for every species $i$ of its community
($p_i > 0$).

Source: [W. E. Hong and R. L. Pego, *Exclusion and multiplicity for stable communities in
Lotka-Volterra systems* (Section 2.2, (3))][hong2021exclusion] (not read; unverified). -/
def IsEquilibrium (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ i, 0 < p i → (B *ᵥ p) i = a i

-- Unfolds `IsEquilibrium`.
omit [DecidableEq ι] in
theorem isEquilibrium_iff {a : ι → ℝ} {B : Matrix ι ι ℝ} {p : ι → ℝ} :
    IsEquilibrium a B p ↔ (∀ i, 0 ≤ p i) ∧ ∀ i, 0 < p i → (B *ᵥ p) i = a i := by
  rw [IsEquilibrium]

/-- **Internally stable equilibrium.** An equilibrium $p$ of the Lotka–Volterra system with
growth rates $a$ and interaction matrix $B$, with community $I$, is internally stable when its
community matrix $-\operatorname{diag}(p_I) B_{II}$ is Hurwitz: every eigenvalue has negative
real part. Here $B_{II}$ is the principal submatrix of $B$ on $I$ and
$\operatorname{diag}(p_I)$ the diagonal matrix of the populations $p_i$, $i \in I$. For the empty
community, the equilibrium $0$ is internally stable.

Source: [W. E. Hong and R. L. Pego, *Exclusion and multiplicity for stable communities in
Lotka-Volterra systems* (Definition 2.3)][hong2021exclusion] (not read; unverified). -/
def IsInternallyStable (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  IsEquilibrium a B p ∧
    (-(diagonal (fun i : community p => p i) *
      B.submatrix ((↑) : community p → ι) (↑))).IsHurwitz

-- Unfolds `IsInternallyStable`.
theorem isInternallyStable_iff {a : ι → ℝ} {B : Matrix ι ι ℝ} {p : ι → ℝ} :
    IsInternallyStable a B p ↔ IsEquilibrium a B p ∧
      (-(diagonal (fun i : community p => p i) *
        B.submatrix ((↑) : community p → ι) (↑))).IsHurwitz := by
  rw [IsInternallyStable]

/-- **$\mathcal Q$-stable equilibrium.** For a set $\mathcal Q$ of species, an equilibrium $p$
of the Lotka–Volterra system with growth rates $a$ and interaction matrix $B$ is
$\mathcal Q$-stable when it is internally stable, its community $I$ is contained in
$\mathcal Q$, and $a_i - (B p)_i < 0$ for every species $i \in \mathcal Q \setminus I$: no
species of $\mathcal Q$ that is absent can invade.

Source: [W. E. Hong and R. L. Pego, *Exclusion and multiplicity for stable communities in
Lotka-Volterra systems* (Definition 2.4)][hong2021exclusion] (not read; unverified). -/
def IsQStable (a : ι → ℝ) (B : Matrix ι ι ℝ) (Q : Finset ι) (p : ι → ℝ) : Prop :=
  IsInternallyStable a B p ∧ community p ⊆ Q ∧ ∀ i ∈ Q, i ∉ community p → a i < (B *ᵥ p) i

-- Unfolds `IsQStable`.
theorem isQStable_iff {a : ι → ℝ} {B : Matrix ι ι ℝ} {Q : Finset ι} {p : ι → ℝ} :
    IsQStable a B Q p ↔ IsInternallyStable a B p ∧ community p ⊆ Q ∧
      ∀ i ∈ Q, i ∉ community p → a i < (B *ᵥ p) i := by
  rw [IsQStable]

/-- **Strictly stable equilibrium.** An equilibrium $p$ of the Lotka–Volterra system with
growth rates $a$ and interaction matrix $B$ is strictly stable when it is $\mathcal Q$-stable
for the set $\mathcal Q$ of all species: it is internally stable and $a_i - (B p)_i < 0$ for
every species $i$ outside its community.

Source: [W. E. Hong and R. L. Pego, *Exclusion and multiplicity for stable communities in
Lotka-Volterra systems* (Section 2.3.2 and Lemma 2.5)][hong2021exclusion] (not read; unverified). -/
def IsStrictlyStable (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  IsQStable a B Finset.univ p

-- Unfolds `IsStrictlyStable`.
theorem isStrictlyStable_iff {a : ι → ℝ} {B : Matrix ι ι ℝ} {p : ι → ℝ} :
    IsStrictlyStable a B p ↔ IsQStable a B Finset.univ p := by
  rw [IsStrictlyStable]

/-- **$\mathcal Q$-saturated equilibrium.** For a set $\mathcal Q$ of species, an equilibrium
$p$ of the Lotka–Volterra system with growth rates $a$ and interaction matrix $B$ is
$\mathcal Q$-saturated when its community $I$ is contained in $\mathcal Q$ and
$a_i - (B p)_i \le 0$ for every species $i \in \mathcal Q \setminus I$. This weakens the
invasion condition of $\mathcal Q$-stability to a non-strict inequality and asks for no internal
stability.

Source: [W. E. Hong and R. L. Pego, *Exclusion and multiplicity for stable communities in
Lotka-Volterra systems* (Remark 3.6)][hong2021exclusion] (not read; unverified). -/
def IsQSaturated (a : ι → ℝ) (B : Matrix ι ι ℝ) (Q : Finset ι) (p : ι → ℝ) : Prop :=
  IsEquilibrium a B p ∧ community p ⊆ Q ∧ ∀ i ∈ Q, i ∉ community p → a i ≤ (B *ᵥ p) i

-- Unfolds `IsQSaturated`.
omit [DecidableEq ι] in
theorem isQSaturated_iff {a : ι → ℝ} {B : Matrix ι ι ℝ} {Q : Finset ι} {p : ι → ℝ} :
    IsQSaturated a B Q p ↔ IsEquilibrium a B p ∧ community p ⊆ Q ∧
      ∀ i ∈ Q, i ∉ community p → a i ≤ (B *ᵥ p) i := by
  rw [IsQSaturated]

/-! ### D-stability -/

/-- **D-stable matrix.** A real square matrix $A$ is D-stable when $D A$ is Hurwitz (every
eigenvalue has negative real part) for every diagonal matrix $D$ with positive diagonal entries.

Source: [W. E. Hong and R. L. Pego, *Exclusion and multiplicity for stable communities in
Lotka-Volterra systems* (Definition 2.1(2))][hong2021exclusion] (not read; unverified). -/
def IsDStable (A : Matrix ι ι ℝ) : Prop :=
  ∀ d : ι → ℝ, (∀ i, 0 < d i) → (diagonal d * A).IsHurwitz

-- Unfolds `IsDStable`.
theorem isDStable_iff {A : Matrix ι ι ℝ} :
    IsDStable A ↔ ∀ d : ι → ℝ, (∀ i, 0 < d i) → (diagonal d * A).IsHurwitz := by
  rw [IsDStable]

/-- **Internally D-stable equilibrium.** An equilibrium $p$ of the Lotka–Volterra system with
growth rates $a$ and interaction matrix $B$, with community $I$, is internally D-stable when
$-B_{II}$ is D-stable: $-D B_{II}$ is Hurwitz (every eigenvalue has negative real part) for every
positive diagonal matrix $D$ on $I$.

Source: [W. E. Hong and R. L. Pego, *Exclusion and multiplicity for stable communities in
Lotka-Volterra systems* (Definition 2.3)][hong2021exclusion] (not read; unverified). -/
def IsInternallyDStable (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  IsEquilibrium a B p ∧ IsDStable (-(B.submatrix ((↑) : community p → ι) (↑)))

-- Unfolds `IsInternallyDStable`.
theorem isInternallyDStable_iff {a : ι → ℝ} {B : Matrix ι ι ℝ} {p : ι → ℝ} :
    IsInternallyDStable a B p ↔
      IsEquilibrium a B p ∧ IsDStable (-(B.submatrix ((↑) : community p → ι) (↑))) := by
  rw [IsInternallyDStable]

/-! ### Linearization and solutions -/

/-- **Jacobian of a Lotka–Volterra system.** For growth rates $a$, an interaction matrix $B$ and
a state $p$, the matrix
$\operatorname{diag}(a - B p) - \operatorname{diag}(p) B$, with entries
$\delta_{ij} (a_i - (B p)_i) - p_i B_{ij}$: the derivative at $p$ of the vector field
$p \mapsto (p_i (a_i - (B p)_i))_i$. At an equilibrium with community $I$ its rows $i \in I$ are
$-p_i B_{ij}$, and its rows $i \notin I$ have the single entry $a_i - (B p)_i$ on the diagonal.

Source: [W. E. Hong and R. L. Pego, *Exclusion and multiplicity for stable communities in
Lotka-Volterra systems* (Section 2.2, (4)–(5))][hong2021exclusion] (not read; unverified). -/
def jacobian (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal (a - B *ᵥ p) - diagonal p * B

-- Unfolds `jacobian`.
theorem jacobian_def (a : ι → ℝ) (B : Matrix ι ι ℝ) (p : ι → ℝ) :
    jacobian a B p = diagonal (a - B *ᵥ p) - diagonal p * B := by
  rw [jacobian]

/-- **Linear attraction from a set of initial states.** For a real square matrix $A$ and a set
$K$ of vectors, every curve $q : \mathbb{R} \to \mathbb{R}^{\iota}$ with $q'(t) = A q(t)$ for all
$t \ge 0$ (a one-sided derivative at $t = 0$) and $q(0) \in K$ tends to $0$ as $t \to \infty$. With
$K$ the whole space this is linear asymptotic stability of the origin for $q' = A q$. For an
equilibrium $p$ of the Lotka–Volterra system with growth rates $a$ and interaction matrix $B$,
with $A$ its Jacobian at $p$ (`jacobian a B p`) and
$K = \{q : q_i \ge 0 \text{ whenever } p_i = 0\}$, it is linear asymptotic stability of $p$ in the
closed orthant.

Source: [W. E. Hong and R. L. Pego, *Exclusion and multiplicity for stable communities in
Lotka-Volterra systems* (Section 2.3.2, (7))][hong2021exclusion] (not read; unverified). -/
def IsLinearlyAttracting (A : Matrix ι ι ℝ) (K : Set (ι → ℝ)) : Prop :=
  ∀ q : ℝ → ι → ℝ, (∀ t, 0 ≤ t → HasDerivWithinAt q (A *ᵥ q t) (Set.Ici 0) t) → q 0 ∈ K →
    Tendsto q atTop (𝓝 0)

-- Unfolds `IsLinearlyAttracting`.
omit [DecidableEq ι] in
theorem isLinearlyAttracting_iff {A : Matrix ι ι ℝ} {K : Set (ι → ℝ)} :
    IsLinearlyAttracting A K ↔ ∀ q : ℝ → ι → ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt q (A *ᵥ q t) (Set.Ici 0) t) → q 0 ∈ K →
        Tendsto q atTop (𝓝 0) := by
  rw [IsLinearlyAttracting]

/-- **Solution of a Lotka–Volterra system.** A curve $x : \mathbb{R} \to \mathbb{R}^{\iota}$
solves $x_i' = x_i (a_i - (B x)_i)$ at every time $t \ge 0$, with a one-sided derivative at
$t = 0$.

Source: [W. E. Hong and R. L. Pego, *Exclusion and multiplicity for stable communities in
Lotka-Volterra systems* (Section 2.1, (1))][hong2021exclusion] (not read; unverified). -/
def IsSolution (a : ι → ℝ) (B : Matrix ι ι ℝ) (x : ℝ → ι → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt x (lvField a (-B) (x t)) (Set.Ici 0) t

-- Unfolds `IsSolution`.
omit [DecidableEq ι] in
theorem isSolution_iff {a : ι → ℝ} {B : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} :
    IsSolution a B x ↔ ∀ t, 0 ≤ t → HasDerivWithinAt x (lvField a (-B) (x t)) (Set.Ici 0) t := by
  rw [IsSolution]

end Domains.Biology.Dynamics.LotkaVolterraCommunities
