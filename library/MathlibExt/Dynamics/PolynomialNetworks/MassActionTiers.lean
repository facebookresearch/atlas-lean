/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tiers along sequences and non-autonomous mass-action systems

A non-autonomous mass-action system on a reaction network with finitely many species and
reactions lets each rate constant `κ_r(t)` depend on time; its kinetics is bounded when one
`η > 0` keeps every rate strictly between `η` and `1/η` for all `t ≥ 0`. Along a sequence of
points `x_n`, a set `C` of vectors is partitioned into tiers with respect to a function `f`
when vectors of one tier have values `f(x_n, y)` within a fixed factor of each other, and each
tier dominates the tiers below it. For the monomials `f(x, y) = x^y` this sorts the complexes of
a network by the growth of their monomials along the sequence. A conservation relation that
respects such tiers has prescribed positive and negative supports and is orthogonal to every
difference of two vectors of one tier.

## Main definitions

* `HasBoundedKinetics κ`: some `η > 0` has `η < κ t r < 1 / η` for every reaction `r` and
  every `t ≥ 0`.
* `ReactionNetwork.IsMassActionTrajectory N κ x₀ φ`: `φ 0 = x₀` and, for every `t ≥ 0`, `φ` has
  derivative `N.massActionField (κ t) (φ t)` at `t` within `[0, ∞)`.
* `IsPartiallyMonotonic x`: each coordinate of `x` is nonincreasing when its lower limit is `0`
  and nondecreasing when its upper limit is `⊤` (both limits in `EReal`).
* `IsPartitionedAlong f C x τ`: the labels `τ` sort `C` into tiers along `x` with respect to
  `f`.
* `IsConservationRelationRespecting C τ U V w`: `U ∪ V` is nonempty, `w` has positive support
  `U` and negative support `V`, and `w` is orthogonal to the differences within each tier.

Each definition has an unfolding lemma: `hasBoundedKinetics_iff`,
`ReactionNetwork.isMassActionTrajectory_iff`, `isPartiallyMonotonic_iff`,
`isPartitionedAlong_iff` and `isConservationRelationRespecting_iff`.

## Main results

* `exists_isConservationRelationRespecting`: Anderson's tier theorem (Theorem 3.9 of
  arXiv:1104.4992v2) (not read; unverified), stated there for a finite set `C`
  (not read; unverified). If a partially monotonic sequence with positive coordinates has a
  coordinate tending to `0` or to `∞`, and `C` is partitioned along it with respect to the
  monomials, then some conservation relation respects the sets `U` and `V` of coordinates tending to
  `0` and to `∞` and the tiers.

## Implementation notes

The tiers are the nonempty level sets in `C` of a labelling `τ : (S → ℝ) → ℕ`, a smaller label
meaning a higher tier; the source indexes them `T_1, …, T_P` instead (Definition 3.2)
(not read; unverified). The definitions take any set `C`, any real function `f` and any real
sequence; the source states them for a finite set `C` (Definitions 3.2 and 3.7)
(not read; unverified), a function `f` with positive values (Definition 3.2) (not read; unverified)
and, for partial monotonicity, sequences with positive coordinates (Definition 3.8)
(not read; unverified). The tier theorem does not need `C` to be finite, which the source's
Theorem 3.9 assumes (not read; unverified).

## References

* [D. F. Anderson, *Boundedness of trajectories for weakly reversible, single linkage class reaction
  systems* (arXiv:1104.4992v2)][anderson2011boundedness] (not read; unverified)
-/

public section

open Filter Topology

namespace MathlibExt.Biology.Dynamics.ComplexBalanced

variable {S ρ : Type*}

/-- **Bounded mass-action kinetics.** Rate functions $\kappa_r(t)$, one for each reaction $r$
and each time $t \in \mathbb{R}$, are bounded when there is $\eta > 0$ with
$\eta < \kappa_r(t) < 1/\eta$ for every reaction $r$ and every $t \ge 0$. Nothing is required at
negative times.

Source: [D. F. Anderson, *Boundedness of trajectories for weakly reversible, single linkage class
reaction systems* (arXiv:1104.4992v2, Definition 2.7)][anderson2011boundedness]
(not read; unverified). -/
def HasBoundedKinetics (κ : ℝ → ρ → ℝ) : Prop :=
  ∃ η > 0, ∀ t, 0 ≤ t → ∀ r, η < κ t r ∧ κ t r < 1 / η

/-- **Bounded mass-action kinetics, unfolded.** Rate functions $\kappa_r(t)$, one for each
reaction $r$ and each time $t \in \mathbb{R}$, have bounded kinetics if and only if there is
$\eta > 0$ with $\eta < \kappa_r(t) < 1/\eta$ for every reaction $r$ and every $t \ge 0$.

Source: [D. F. Anderson, *Boundedness of trajectories for weakly reversible, single linkage class
reaction systems* (arXiv:1104.4992v2, Definition 2.7)][anderson2011boundedness]
(not read; unverified). -/
theorem hasBoundedKinetics_iff {κ : ℝ → ρ → ℝ} :
    HasBoundedKinetics κ ↔ ∃ η > 0, ∀ t, 0 ≤ t → ∀ r, η < κ t r ∧ κ t r < 1 / η :=
  Iff.rfl

namespace ReactionNetwork

/-- **Trajectories of a non-autonomous mass-action system.** Let $N$ be a reaction network with
a finite set $S$ of species and finitely many reactions, reaction $r$ turning the complex $y_r$
into the complex $y'_r$ (vectors of natural numbers indexed by $S$), and let $\kappa_r(t)$ be
real rate functions of the time $t \in \mathbb{R}$. A map $\phi : \mathbb{R} \to \mathbb{R}^S$
is a trajectory of the mass-action system of $N$ with rates $\kappa$ from $x_0 \in \mathbb{R}^S$
when $\phi(0) = x_0$ and, at every $t \ge 0$, $\phi$ has derivative
$\sum_r \kappa_r(t)\, \phi(t)^{y_r}\, (y'_r - y_r)$ within $[0, \infty)$, where
$\phi(t)^{y_r} = \prod_{s \in S} \phi_s(t)^{y_{r,s}}$ with natural powers and $0^0 = 1$. The
derivative is one-sided at $t = 0$, and the values of $\phi$ at negative times play no role.

Source: introduced here, for the trajectories of the non-autonomous mass-action systems of
[D. F. Anderson, *Boundedness of trajectories for weakly reversible, single linkage class reaction
systems* (arXiv:1104.4992v2, equation (2) and Definition 2.7)][anderson2011boundedness]
(not read; unverified), which are defined there for the chemical reaction networks of its
Definition 2.1 (not read; unverified), for nonnegative concentrations and for rates that stay
between $\eta$ and $1/\eta$, for some $\eta > 0$, at all times $t \ge 0$. -/
def IsMassActionTrajectory [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) (κ : ℝ → ρ → ℝ)
    (x₀ : S → ℝ) (φ : ℝ → S → ℝ) : Prop :=
  φ 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt φ (N.massActionField (κ t) (φ t)) (Set.Ici 0) t

/-- **Trajectories of a non-autonomous mass-action system, unfolded.** Let $N$ be a reaction
network with a finite set $S$ of species and finitely many reactions, reaction $r$ turning the
complex $y_r$ into the complex $y'_r$ (vectors of natural numbers indexed by $S$), and let
$\kappa_r(t)$ be real rate functions of the time $t \in \mathbb{R}$. A map
$\phi : \mathbb{R} \to \mathbb{R}^S$ is a trajectory of the mass-action system of $N$ with rates
$\kappa$ from $x_0 \in \mathbb{R}^S$ if and only if $\phi(0) = x_0$ and, at every $t \ge 0$,
$\phi$ has derivative $\sum_r \kappa_r(t)\, \phi(t)^{y_r}\, (y'_r - y_r)$ within $[0, \infty)$,
where $\phi(t)^{y_r} = \prod_{s \in S} \phi_s(t)^{y_{r,s}}$ with natural powers and $0^0 = 1$.

Source: introduced here, for the trajectories of the non-autonomous mass-action systems of
[D. F. Anderson, *Boundedness of trajectories for weakly reversible, single linkage class reaction
systems* (arXiv:1104.4992v2, equation (2) and Definition 2.7)][anderson2011boundedness]
(not read; unverified), which are defined there for the chemical reaction networks of its
Definition 2.1 (not read; unverified), for nonnegative concentrations and for rates that stay
between $\eta$ and $1/\eta$, for some $\eta > 0$, at all times $t \ge 0$. -/
theorem isMassActionTrajectory_iff [Fintype S] [Fintype ρ] {N : ReactionNetwork S ρ}
    {κ : ℝ → ρ → ℝ} {x₀ : S → ℝ} {φ : ℝ → S → ℝ} :
    N.IsMassActionTrajectory κ x₀ φ ↔
      φ 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt φ (N.massActionField (κ t) (φ t)) (Set.Ici 0) t :=
  Iff.rfl

end ReactionNetwork

/-- **Partially monotonic sequences.** Let $S$ be a set. A sequence $x_n$ of vectors in
$\mathbb{R}^S$ is partially monotonic when, for every coordinate $i \in S$, the real sequence
$x_{n,i}$ is nonincreasing in $n$ if $\liminf_{n \to \infty} x_{n,i} = 0$, and nondecreasing in
$n$ if $\limsup_{n \to \infty} x_{n,i} = +\infty$, both limits being taken in the extended real
line. Nothing is required of the other coordinates.

Source: introduced here, for the partially monotonic sequences of [D. F. Anderson, *Boundedness of
trajectories for weakly reversible, single linkage class reaction systems* (arXiv:1104.4992v2,
Definition 3.8)][anderson2011boundedness] (not read; unverified), which are defined there for
sequences of vectors with positive coordinates. -/
def IsPartiallyMonotonic (x : ℕ → S → ℝ) : Prop :=
  ∀ i, (liminf (fun n => (x n i : EReal)) atTop = 0 → Antitone fun n => x n i) ∧
    (limsup (fun n => (x n i : EReal)) atTop = ⊤ → Monotone fun n => x n i)

-- Unfolds `IsPartiallyMonotonic`.
theorem isPartiallyMonotonic_iff {x : ℕ → S → ℝ} :
    IsPartiallyMonotonic x ↔
      ∀ i, (liminf (fun n => (x n i : EReal)) atTop = 0 → Antitone fun n => x n i) ∧
        (limsup (fun n => (x n i : EReal)) atTop = ⊤ → Monotone fun n => x n i) :=
  Iff.rfl

/-- **Tiers of a set of vectors along a sequence.** Let $S$ be a set. Let $C$ be a set of vectors
in $\mathbb{R}^S$, let $x_n$ be a sequence in $\mathbb{R}^S$, let $f(x, y)$ be a real function
of two vectors $x, y \in \mathbb{R}^S$, and let $\tau$ label the vectors of $\mathbb{R}^S$ with
natural numbers. Then $C$ is partitioned along $x_n$ with respect to $f$, with tiers given by
$\tau$, when there is a constant $K > 1$ such that (i) for all $y, y' \in C$ with
$\tau(y) = \tau(y')$ and every $n$, $f(x_n, y)/K \le f(x_n, y') \le K f(x_n, y)$, and (ii) for
all $y, y' \in C$ with $\tau(y) < \tau(y')$, $f(x_n, y)/f(x_n, y') \to +\infty$ as
$n \to \infty$, a quotient with denominator $0$ being read as $0$. The tiers are the nonempty
sets $\{y \in C : \tau(y) = k\}$, a smaller label marking a higher tier.

Source: introduced here, for the partitions along a sequence of [D. F. Anderson, *Boundedness of
trajectories for weakly reversible, single linkage class reaction systems* (arXiv:1104.4992v2,
Definitions 3.1 and 3.2)][anderson2011boundedness] (not read; unverified), which are defined there
for a finite set $C$, a function $f$ with positive values and tiers indexed by $1, \dots, P$. -/
def IsPartitionedAlong (f : (S → ℝ) → (S → ℝ) → ℝ) (C : Set (S → ℝ)) (x : ℕ → S → ℝ)
    (τ : (S → ℝ) → ℕ) : Prop :=
  ∃ K : ℝ, 1 < K ∧
    (∀ y ∈ C, ∀ y' ∈ C, τ y = τ y' → ∀ n,
      f (x n) y / K ≤ f (x n) y' ∧ f (x n) y' ≤ K * f (x n) y) ∧
    ∀ y ∈ C, ∀ y' ∈ C, τ y < τ y' → Tendsto (fun n => f (x n) y / f (x n) y') atTop atTop

-- Unfolds `IsPartitionedAlong`.
theorem isPartitionedAlong_iff {f : (S → ℝ) → (S → ℝ) → ℝ} {C : Set (S → ℝ)} {x : ℕ → S → ℝ}
    {τ : (S → ℝ) → ℕ} :
    IsPartitionedAlong f C x τ ↔
      ∃ K : ℝ, 1 < K ∧
        (∀ y ∈ C, ∀ y' ∈ C, τ y = τ y' → ∀ n,
          f (x n) y / K ≤ f (x n) y' ∧ f (x n) y' ≤ K * f (x n) y) ∧
        ∀ y ∈ C, ∀ y' ∈ C, τ y < τ y' →
          Tendsto (fun n => f (x n) y / f (x n) y') atTop atTop :=
  Iff.rfl

/-- **Conservation relations respecting tiers.** Let $S$ be a finite set, let $C$ be a set of
vectors in $\mathbb{R}^S$ whose tiers are the level sets of a labelling $\tau$ of the vectors of
$\mathbb{R}^S$ by natural numbers, and let $U, V \subseteq S$. A vector $w \in \mathbb{R}^S$ is
a conservation relation respecting $(U, V, \tau)$ when $U \cup V$ is nonempty, the positive
support $\{i : w_i > 0\}$ of $w$ is $U$, its negative support $\{i : w_i < 0\}$ is $V$, and
$w \cdot (y - y') = 0$ for all $y, y' \in C$ with $\tau(y) = \tau(y')$, where
$w \cdot z = \sum_{i \in S} w_i z_i$.

Source: introduced here, for the conservation relations respecting a triple of [D. F. Anderson,
*Boundedness of trajectories for weakly reversible, single linkage class reaction systems*
(arXiv:1104.4992v2, Definitions 3.6 and 3.7)][anderson2011boundedness] (not read; unverified), which
are defined there for a partition of a finite set $C$. -/
def IsConservationRelationRespecting [Fintype S] (C : Set (S → ℝ)) (τ : (S → ℝ) → ℕ) (U V : Set S)
    (w : S → ℝ) : Prop :=
  (U ∪ V).Nonempty ∧ (∀ i, 0 < w i ↔ i ∈ U) ∧ (∀ i, w i < 0 ↔ i ∈ V) ∧
    ∀ y ∈ C, ∀ y' ∈ C, τ y = τ y' → w ⬝ᵥ (y - y') = 0

-- Unfolds `IsConservationRelationRespecting`.
theorem isConservationRelationRespecting_iff [Fintype S] {C : Set (S → ℝ)} {τ : (S → ℝ) → ℕ}
    {U V : Set S} {w : S → ℝ} :
    IsConservationRelationRespecting C τ U V w ↔
      (U ∪ V).Nonempty ∧ (∀ i, 0 < w i ↔ i ∈ U) ∧ (∀ i, w i < 0 ↔ i ∈ V) ∧
        ∀ y ∈ C, ∀ y' ∈ C, τ y = τ y' → w ⬝ᵥ (y - y') = 0 :=
  Iff.rfl

section TierTheorem

variable [Fintype S]

/-! ### Proof of the tier theorem -/

-- The logarithm of the monomial `z^y` at a point `z` with positive coordinates is `y ⬝ᵥ log z`:
-- the monomial is `exp (y ⬝ᵥ log z)`.
private theorem log_prod_rpow {z : S → ℝ} (hz : ∀ i, 0 < z i) (y : S → ℝ) :
    Real.log (∏ i, z i ^ y i) = y ⬝ᵥ fun i => Real.log (z i) := by
  have h : ∏ i, z i ^ y i = Real.exp (y ⬝ᵥ fun i => Real.log (z i)) := by
    simp only [Real.rpow_def_of_pos (hz _), ← Real.exp_sum, dotProduct, mul_comm]
  rw [h, Real.log_exp]

-- Two positive numbers within a factor `K` of each other have logarithms within `log K`.
private theorem abs_log_sub_log_le_log_of_mul {K a b : ℝ} (hK : 0 < K) (ha : 0 < a) (hb : 0 < b)
    (h₁ : a / K ≤ b) (h₂ : b ≤ K * a) : |Real.log a - Real.log b| ≤ Real.log K := by
  rw [abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log (div_pos ha hK) h₁
    rw [Real.log_div ha.ne' hK.ne'] at h
    linarith
  · have h := Real.log_le_log hb h₂
    rw [Real.log_mul hK.ne' ha.ne'] at h
    linarith

-- Along a sequence `x_n` with positive coordinates, a vector in the span of the differences
-- within the tiers pairs with `log x_n` to a bounded sequence.
private theorem exists_bound_of_mem_span {C : Set (S → ℝ)} {x : ℕ → S → ℝ} {τ : (S → ℝ) → ℕ}
    (hx : ∀ n i, 0 < x n i) (hpart : IsPartitionedAlong (fun z y => ∏ i, z i ^ y i) C x τ)
    {v : S → ℝ} (hv : v ∈ Submodule.span ℝ {u | ∃ y ∈ C, ∃ y' ∈ C, τ y = τ y' ∧ u = y - y'}) :
    ∃ B, ∀ n, |v ⬝ᵥ fun i => Real.log (x n i)| ≤ B := by
  obtain ⟨K, hK, hcomp, -⟩ := hpart
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨y, hy, y', hy', hτ, rfl⟩ := hu
    refine ⟨Real.log K, fun n => ?_⟩
    obtain ⟨h₁, h₂⟩ := hcomp y hy y' hy' hτ n
    rw [sub_dotProduct, ← log_prod_rpow (hx n) y, ← log_prod_rpow (hx n) y']
    exact abs_log_sub_log_le_log_of_mul (by linarith)
      (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx n i) _)
      (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx n i) _) h₁ h₂
  | zero => exact ⟨0, fun n => by simp⟩
  | add u w _ _ hu hw =>
    obtain ⟨B₁, hB₁⟩ := hu
    obtain ⟨B₂, hB₂⟩ := hw
    exact ⟨B₁ + B₂, fun n => by
      rw [add_dotProduct]
      exact (abs_add_le _ _).trans (add_le_add (hB₁ n) (hB₂ n))⟩
  | smul c u _ hu =>
    obtain ⟨B, hB⟩ := hu
    exact ⟨|c| * B, fun n => by
      rw [smul_dotProduct, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hB n) (abs_nonneg c)⟩

-- A positive sequence that is nonincreasing when its lower limit is `0`, nondecreasing when
-- its upper limit is `⊤`, and tends neither to `0` nor to `∞` stays eventually between two
-- positive bounds.
private theorem exists_eventually_bounds {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (h₀ : liminf (fun n => (u n : EReal)) atTop = 0 → Antitone u)
    (h₁ : limsup (fun n => (u n : EReal)) atTop = ⊤ → Monotone u)
    (hU : ¬Tendsto u atTop (𝓝 0)) (hV : ¬Tendsto u atTop atTop) :
    ∃ a b : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a ≤ u n ∧ u n ≤ b := by
  have hlow : 0 < liminf (fun n => (u n : EReal)) atTop := by
    refine lt_of_le_of_ne
      (le_liminf_of_le (h := Eventually.of_forall fun n => EReal.coe_nonneg.2 (hu n).le))
      fun h => hU ?_
    have hanti := h₀ h.symm
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (frequently_lt_of_liminf_lt (b := (ε : EReal))
      (h := by rw [← h]; exact EReal.coe_pos.2 hε)).exists
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hu n)]
    exact (hanti hn).trans_lt (EReal.coe_lt_coe_iff.1 hN)
  have hupp : limsup (fun n => (u n : EReal)) atTop < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => hV ?_
    have hmono := h₁ h
    rw [tendsto_atTop]
    intro M
    obtain ⟨N, hN⟩ := (frequently_lt_of_lt_limsup (b := (M : EReal))
      (h := by rw [h]; exact EReal.coe_lt_top M)).exists
    exact eventually_atTop.2 ⟨N, fun n hn => (EReal.coe_lt_coe_iff.1 hN).le.trans (hmono hn)⟩
  obtain ⟨a, ha, hal⟩ := EReal.lt_iff_exists_real_btwn.1 hlow
  obtain ⟨b, hbl, -⟩ := EReal.lt_iff_exists_real_btwn.1 hupp
  refine ⟨a, b, EReal.coe_pos.1 ha, ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf hal, eventually_lt_of_limsup_lt hbl] with n h h'
  exact ⟨(EReal.coe_lt_coe_iff.1 h).le, (EReal.coe_lt_coe_iff.1 h').le⟩

-- A signed form of Stiemke's alternative on a set `A` of coordinates: for a subspace `L` of
-- `ℝ^S` and signs `σ i = ±1`, either some `w` vanishing off `A` with `0 < σ i * w i` on `A` is
-- orthogonal to `L`, or some `v ∈ L` has `0 ≤ σ i * v i` on `A`, with strict inequality at
-- some coordinate of `A`.
private theorem signed_stiemke (L : Submodule ℝ (S → ℝ)) (A : Set S) (σ : S → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    (∃ w : S → ℝ, (∀ i ∈ A, 0 < σ i * w i) ∧ (∀ i ∉ A, w i = 0) ∧ ∀ v ∈ L, w ⬝ᵥ v = 0) ∨
      ∃ v ∈ L, (∀ i ∈ A, 0 ≤ σ i * v i) ∧ ∃ i ∈ A, 0 < σ i * v i := by
  classical
  have hσσ : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with h | h <;> simp [h]
  -- the projection onto the coordinates in `A`
  let P : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun z i => if i ∈ A then z i else 0
      map_add' := fun z z' => by
        ext i
        by_cases hi : i ∈ A <;> simp [hi]
      map_smul' := fun c z => by
        ext i
        by_cases hi : i ∈ A <;> simp [hi] }
  have hP : ∀ z i, P z i = if i ∈ A then z i else 0 := fun _ _ => rfl
  -- the vectors vanishing off `A` with `σ i * z i ≥ 0` on `A` and `∑ σ i * z i = 1`
  let K : Set (S → ℝ) :=
    {z | (∀ i, if i ∈ A then 0 ≤ σ i * z i else z i = 0) ∧ ∑ i, σ i * z i = 1}
  by_cases hdisj : Disjoint K (L.map P : Set (S → ℝ))
  · left
    have hKconv : Convex ℝ K := by
      intro z hz z' hz' a b ha hb hab
      refine ⟨fun i => ?_, ?_⟩
      · have h₁ := hz.1 i
        have h₂ := hz'.1 i
        by_cases hi : i ∈ A
        · simp only [hi, ↓reduceIte] at h₁ h₂ ⊢
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [mul_nonneg ha h₁, mul_nonneg hb h₂]
        · simp only [hi, ↓reduceIte] at h₁ h₂ ⊢
          simp [h₁, h₂]
      · calc ∑ i, σ i * (a • z + b • z') i
            = a * ∑ i, σ i * z i + b * ∑ i, σ i * z' i := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                ring
          _ = 1 := by rw [hz.2, hz'.2, mul_one, mul_one, hab]
    have hKcomp : IsCompact K := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · have hK : K = {z : S → ℝ | ∀ i, if i ∈ A then 0 ≤ σ i * z i else z i = 0} ∩
            {z | ∑ i, σ i * z i = 1} := rfl
        rw [hK]
        refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
        simp only [Set.ofPred_forall]
        refine isClosed_iInter fun i => ?_
        by_cases hi : i ∈ A
        · simp only [hi, ↓reduceIte]
          exact isClosed_le continuous_const (continuous_const.mul (continuous_apply i))
        · simp only [hi, ↓reduceIte]
          exact isClosed_eq (continuous_apply i) continuous_const
      · refine (Metric.isBounded_closedBall (x := (0 : S → ℝ)) (r := 1)).subset fun z hz => ?_
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hnn : ∀ j ∈ Finset.univ, 0 ≤ σ j * z j := fun j _ => by
          have h := hz.1 j
          by_cases hj : j ∈ A
          · simpa [hj] using h
          · simp only [hj, ↓reduceIte] at h
            simp [h]
        have hle : σ i * z i ≤ 1 :=
          hz.2 ▸ Finset.single_le_sum hnn (Finset.mem_univ i)
        have h0 := hnn i (Finset.mem_univ i)
        rw [Real.norm_eq_abs, abs_le]
        rcases hσ i with h | h <;> rw [h] at hle h0 <;> constructor <;> linarith
    obtain ⟨f, c₁, c₂, hfK, hc, hfL⟩ := geometric_hahn_banach_compact_closed hKconv hKcomp
      (L.map P).convex (Submodule.isClosed_of_finiteDimensional _) hdisj
    -- `f` vanishes on the subspace `P L`
    have hf0 : ∀ z ∈ L.map P, f z = 0 := by
      intro z hz
      by_contra hne
      have h := hfL (((c₂ - 1) / f z) • z) ((L.map P).smul_mem _ hz)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h
      linarith
    have hc₂ : c₂ < 0 := by simpa using hfL 0 (L.map P).zero_mem
    refine ⟨fun i => if i ∈ A then -f (fun j => if i = j then 1 else 0) else 0,
      fun i hi => ?_, fun i hi => by simp [hi], fun v hv => ?_⟩
    · have hmem : σ i • (fun j => if i = j then (1 : ℝ) else 0) ∈ K := by
        refine ⟨fun j => ?_, ?_⟩
        · by_cases hj : j ∈ A
          · simp only [hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
            by_cases hij : i = j
            · subst hij
              simp [hσσ]
            · simp [hij]
          · have hij : i ≠ j := fun h => hj (h ▸ hi)
            simp [hj, hij]
        · simp [Pi.smul_apply, smul_eq_mul, hσσ]
      have h := hfK _ hmem
      rw [map_smul, smul_eq_mul] at h
      simp only [hi, ↓reduceIte]
      linarith
    · have h := hf0 (P v) (Submodule.mem_map_of_mem hv)
      have hsum := LinearMap.pi_apply_eq_sum_univ (f : (S → ℝ) →ₗ[ℝ] ℝ) (P v)
      simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at hsum
      rw [hsum] at h
      calc (fun i => if i ∈ A then -f (fun j => if i = j then 1 else 0) else 0) ⬝ᵥ v
          = -∑ i, P v i * f (fun j => if i = j then 1 else 0) := by
            simp only [dotProduct, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hP]
            by_cases hi : i ∈ A <;> simp [hi, mul_comm]
        _ = 0 := by rw [h, neg_zero]
  · right
    obtain ⟨z, ⟨hzA, hz1⟩, hzL⟩ := Set.not_disjoint_iff.1 hdisj
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hzL
    refine ⟨v, hv, fun i hi => by simpa [hP, hi] using hzA i, ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := fun i => σ i * P v i) (by rw [hz1]; simp)
    by_cases hiA : i ∈ A
    · exact ⟨i, hiA, by simpa [hP, hiA] using hi⟩
    · simp [hP, hiA] at hi

/- The proof follows the source's proof of Theorem 3.9 (pp. 11–13) (not read; unverified), with the
signs reversed. The source applies Stiemke's alternative, its Lemma 3.4 in the signed form of its
Corollary 3.5 (p. 10) (not read; unverified); here the signed alternative on the coordinates in
`U ∪ V` is `signed_stiemke`, derived from `geometric_hahn_banach_compact_closed`. It gives either
the conservation relation or a vector `v` in the span of the within-tier differences with `v_i ≥ 0`
on `U`, `v_i ≤ 0` on `V` and one strict inequality there; in the second case the pairing of `v` with
`log x_n` is bounded (`exists_bound_of_mem_span`) but tends to `-∞`. -/

/-- **A conservation relation respects the tiers of a partially monotonic sequence** (Anderson's
tier theorem). Let $S$ be a finite set and let $x_n$ be a sequence in $\mathbb{R}^S$ with positive
coordinates that is partially monotonic: for each coordinate $i$, $x_{n,i}$ is nonincreasing in
$n$ when $\liminf_{n \to \infty} x_{n,i} = 0$ and nondecreasing when
$\limsup_{n \to \infty} x_{n,i} = +\infty$, both limits taken in the extended real line. Suppose
some coordinate tends to $0$ or to $+\infty$, and let $U$ and $V$ be the sets of coordinates $i$
with $x_{n,i} \to 0$ and with $x_{n,i} \to +\infty$. Let $C$ be a set of vectors in
$\mathbb{R}^S$, labelled by natural numbers through $\tau$, that is partitioned along $x_n$ with
respect to the monomials $x^y = \prod_{i \in S} x_i^{y_i}$ (real powers): there is $K > 1$ with
$x_n^y / K \le x_n^{y'} \le K x_n^y$ for every $n$ and all $y, y' \in C$ with
$\tau(y) = \tau(y')$, and with $x_n^y / x_n^{y'} \to +\infty$ for all $y, y' \in C$ with
$\tau(y) < \tau(y')$. Then $U \cup V$ is nonempty and there is $w \in \mathbb{R}^S$ whose
positive support $\{i : w_i > 0\}$ is $U$, whose negative support $\{i : w_i < 0\}$ is $V$, and
with $w \cdot (y - y') = 0$ for all $y, y' \in C$ with $\tau(y) = \tau(y')$, where
$w \cdot z = \sum_{i \in S} w_i z_i$.

Source: [D. F. Anderson, *Boundedness of trajectories for weakly reversible, single linkage class
reaction systems* (arXiv:1104.4992v2, Theorem 3.9)][anderson2011boundedness] (not read; unverified),
which is stated there for a finite set $C$ and tiers indexed by $1, \dots, P$; the extension to an
arbitrary set $C$ is derived here. -/
theorem exists_isConservationRelationRespecting {C : Set (S → ℝ)} {x : ℕ → S → ℝ} {τ : (S → ℝ) → ℕ}
    (hx : ∀ n i, 0 < x n i) (hmono : IsPartiallyMonotonic x)
    (hext : ∃ i, Tendsto (fun n => x n i) atTop (𝓝 0) ∨ Tendsto (fun n => x n i) atTop atTop)
    (hpart : IsPartitionedAlong (fun z y => ∏ i, z i ^ y i) C x τ) :
    ∃ w, IsConservationRelationRespecting C τ {i | Tendsto (fun n => x n i) atTop (𝓝 0)}
      {i | Tendsto (fun n => x n i) atTop atTop} w := by
  classical
  set U := {i | Tendsto (fun n => x n i) atTop (𝓝 0)} with hU
  set V := {i | Tendsto (fun n => x n i) atTop atTop} with hV
  have hUV : ∀ i ∈ U, i ∉ V := fun i hiU hiV => not_tendsto_nhds_of_tendsto_atTop hiV 0 hiU
  let σ : S → ℝ := fun i => if i ∈ U then 1 else -1
  have hσU : ∀ i ∈ U, σ i = 1 := fun i hi => by simp [σ, hi]
  have hσV : ∀ i ∈ V, σ i = -1 := fun i hi => by
    simp only [σ]
    split_ifs with h
    exacts [absurd hi (hUV i h), rfl]
  rcases signed_stiemke (Submodule.span ℝ {u | ∃ y ∈ C, ∃ y' ∈ C, τ y = τ y' ∧ u = y - y'})
      (U ∪ V) σ (fun i => by by_cases hi : i ∈ U <;> simp [σ, hi]) with
    ⟨w, hwA, hw0, hwL⟩ | ⟨v, hvL, hvA, i₀, hi₀A, hi₀⟩
  · refine ⟨w, hext, fun i => ?_, fun i => ?_, fun y hy y' hy' hτ =>
      hwL _ (Submodule.subset_span ⟨y, hy, y', hy', hτ, rfl⟩)⟩
    · by_cases hiU : i ∈ U
      · have h := hwA i (Or.inl hiU)
        rw [hσU i hiU, one_mul] at h
        exact ⟨fun _ => hiU, fun _ => h⟩
      · refine ⟨fun hw => ?_, fun h => absurd h hiU⟩
        by_cases hiV : i ∈ V
        · have h := hwA i (Or.inr hiV)
          rw [hσV i hiV] at h
          linarith
        · rw [hw0 i fun h => h.elim hiU hiV] at hw
          exact absurd hw (lt_irrefl 0)
    · by_cases hiV : i ∈ V
      · have h := hwA i (Or.inr hiV)
        rw [hσV i hiV] at h
        exact ⟨fun _ => hiV, fun _ => by linarith⟩
      · refine ⟨fun hw => ?_, fun h => absurd h hiV⟩
        by_cases hiU : i ∈ U
        · have h := hwA i (Or.inl hiU)
          rw [hσU i hiU] at h
          linarith
        · rw [hw0 i fun h => h.elim hiU hiV] at hw
          exact absurd hw (lt_irrefl 0)
  · exfalso
    obtain ⟨B, hB⟩ := exists_bound_of_mem_span hx hpart hvL
    -- each term `v i * log (x n i)` is eventually bounded above
    have hterm : ∀ i, ∃ M, ∀ᶠ n in atTop, v i * Real.log (x n i) ≤ M := by
      intro i
      by_cases hiU : i ∈ U
      · have hvi : 0 ≤ v i := by simpa [hσU i hiU] using hvA i (Or.inl hiU)
        refine ⟨0, ?_⟩
        filter_upwards [(show Tendsto (fun n => x n i) atTop (𝓝 0) from hiU).eventually
          (gt_mem_nhds zero_lt_one)] with n hn
        exact mul_nonpos_of_nonneg_of_nonpos hvi (Real.log_nonpos (hx n i).le hn.le)
      · by_cases hiV : i ∈ V
        · have hvi : v i ≤ 0 := by
            have h := hvA i (Or.inr hiV)
            rw [hσV i hiV] at h
            linarith
          refine ⟨0, ?_⟩
          filter_upwards [(show Tendsto (fun n => x n i) atTop atTop from hiV).eventually
            (eventually_ge_atTop 1)] with n hn
          exact mul_nonpos_of_nonpos_of_nonneg hvi (Real.log_nonneg hn)
        · obtain ⟨a, b, ha, hab⟩ := exists_eventually_bounds (fun n => hx n i) (hmono i).1
            (hmono i).2 hiU hiV
          refine ⟨|v i| * max |Real.log a| |Real.log b|, ?_⟩
          filter_upwards [hab] with n hn
          have hlog : |Real.log (x n i)| ≤ max |Real.log a| |Real.log b| :=
            abs_le_max_abs_abs (Real.log_le_log ha hn.1) (Real.log_le_log (hx n i) hn.2)
          calc v i * Real.log (x n i) ≤ |v i * Real.log (x n i)| := le_abs_self _
            _ = |v i| * |Real.log (x n i)| := abs_mul _ _
            _ ≤ |v i| * max |Real.log a| |Real.log b| :=
              mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
    -- the term at `i₀` tends to `-∞`
    have hlim : Tendsto (fun n => v i₀ * Real.log (x n i₀)) atTop atBot := by
      by_cases hiU : i₀ ∈ U
      · have hvi : 0 < v i₀ := by simpa [hσU i₀ hiU] using hi₀
        have hx0 : Tendsto (fun n => x n i₀) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.2 ⟨hiU, Eventually.of_forall fun n => hx n i₀⟩
        exact (Real.tendsto_log_nhdsGT_zero.comp hx0).const_mul_atBot hvi
      · have hiV : i₀ ∈ V := hi₀A.resolve_left hiU
        have hvi : v i₀ < 0 := by
          have h := hi₀
          rw [hσV i₀ hiV] at h
          linarith
        exact (Real.tendsto_log_atTop.comp hiV).const_mul_atTop_of_neg hvi
    -- hence the pairing of `v` with `log x_n` tends to `-∞`, against its bound
    choose M hM using hterm
    have hsum : Tendsto (fun n => v ⬝ᵥ fun i => Real.log (x n i)) atTop atBot := by
      refine tendsto_atBot_mono' _ ?_
        (tendsto_atBot_add_const_right _ (∑ i ∈ Finset.univ.erase i₀, M i) hlim)
      filter_upwards [eventually_all.2 hM] with n hn
      simp only [dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => hn i)
    obtain ⟨n, hn⟩ := (hsum.eventually (eventually_lt_atBot (-B))).exists
    have h := hB n
    rw [abs_le] at h
    linarith

end TierTheorem

end MathlibExt.Biology.Dynamics.ComplexBalanced
