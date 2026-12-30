/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# The Hartwick rule

In the general capital model of Dixit, Hammond and Hoel, as Asheim, Buchholz and Withagen use it,
a path gives at each time `t ≥ 0` consumption flows `c(t) ∈ ℝ^m`, capital stocks `k(t) ∈ ℝ^n` and
investment flows `k̇(t)`, attainable in a time-independent technology `F`. Along a path that is
competitive at present-value prices `p(t)` of consumption flows and `q(t)` of investment flows,
the value of net investment `q(t) k̇(t)` and utility `u(c(t))` move together:
`μ u̇ = p ċ = -(q k̇)˙`. So keeping `q k̇` constant on an interval keeps utility constant there (the
Hartwick result, and its generalized form), and conversely.

## Main definitions

* `Economy`: the technology `F` and the utility function `u`.
* `Economy.IsFeasible`: a path feasible from `k₀`.
* `Economy.IsCompetitive`: a path competitive during `(0, T)`.
* `valueOfNetInvestment`: the value of net investment `q(t) k̇(t)`, a helper.
* `Economy.FollowsHartwickRule`, `Economy.FollowsGeneralizedHartwickRule`: the Hartwick investment
  rule and its generalized form.
* `Economy.IsRegularCompetitive`, `Economy.FollowsRegularHartwickRule` and
  `Economy.FollowsGeneralizedRegularHartwickRule`: the versions with the regularity and consumer
  assumptions of the ATLAS roadmap.

## Main results

* `Economy.hartwick_result`: Lemma 1 (the first-order conditions and `p ċ + (q k̇)˙ = 0`), the
  Hartwick result, the generalized Hartwick result and its converse.

## Implementation notes

Investment flows `k̇` and the rental prices `-q̇` are the time derivatives `deriv k` and `deriv q`.
The source takes paths differentiable as far as its arguments require; the theorem assumes `c`,
`k`, `k̇` and `q` differentiable on `(0, T)`. `Economy.IsRegularCompetitive` bundles these
conditions with a positive horizon, smooth technology and consumer optimization over the entire
consumption space. The theorem only needs optimization over nonnegative consumption and does not
use smoothness, closedness or convexity of the technology.

Not stated here: the source's counterexample to the converse of the ordinary Hartwick result in
the one-good Ramsey model (its Incorrect Claim 1), and its corollaries on egalitarian utility paths.

## References

* G. B. Asheim, W. Buchholz and C. Withagen, *The Hartwick rule: myths and facts*, Environmental
  and Resource Economics 25(2) (2003), 129–150, the publisher's version (the version read):
  Sections 2 and 3 (pp. 131–135).
-/

@[expose] public section

open Set Filter Topology Matrix

namespace Domains.Economics.HartwickRule

/-- **Economy of the general capital model.** An economy of the general capital model with $m$
consumption goods and $n$ capital goods consists of a technology
$F \subseteq \mathbb{R}^m \times \mathbb{R}^n \times \mathbb{R}^n$ of attainable triples
$(c, k, \dot k)$ of consumption flows, capital stocks and investment flows, closed and convex, with
$c \ge 0$ and $k \ge 0$ for $(c, k, \dot k) \in F$ and free disposal of investment flows:
$(c, k, \dot k) \in F$ and $\dot k' \le \dot k$ imply $(c, k, \dot k') \in F$; and of a utility
function $u$ on consumption flows, strictly increasing and concave on $c \ge 0$, and
differentiable.

Source: introduced here, for the economies of the general capital model of G. B. Asheim, W. Buchholz
and C. Withagen, "The Hartwick rule: myths and facts", Environmental and Resource Economics 25(2)
(2003), 129–150 (the version read: the publisher's version): Section 2 (pp. 131–132), which are
stated there with $F$ also smooth. -/
structure Economy (m n : ℕ) where
  /-- The technology: the attainable triples `(c, k, k̇)`. -/
  F : Set ((Fin m → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))
  /-- The utility function `u` on consumption flows. -/
  u : (Fin m → ℝ) → ℝ
  isClosed_F : IsClosed F
  convex_F : Convex ℝ F
  c_nonneg : ∀ x ∈ F, 0 ≤ x.1
  k_nonneg : ∀ x ∈ F, 0 ≤ x.2.1
  free_disposal : ∀ c k i i', (c, k, i) ∈ F → i' ≤ i → (c, k, i') ∈ F
  strictMonoOn_u : StrictMonoOn u {c | 0 ≤ c}
  concaveOn_u : ConcaveOn ℝ {c | 0 ≤ c} u
  differentiable_u : Differentiable ℝ u

variable {m n : ℕ}

/-- **Feasible path.** In an economy of the general capital model, a path of consumption flows
$c(t)$ and capital stocks $k(t)$, $t \ge 0$, is feasible from $k_0$ if $k(0) = k_0$ and, for every
$t \ge 0$, $k$ has a time derivative $\dot k(t)$ at $t$, a right derivative at $t = 0$, and
$(c(t), k(t), \dot k(t)) \in F$; the investment flows are $\dot k$.

Source: G. B. Asheim, W. Buchholz and C. Withagen, "The Hartwick rule: myths and facts",
Environmental and Resource Economics 25(2) (2003), 129–150 (the version read: the publisher's
version): Section 2 (p. 131). -/
def Economy.IsFeasible (E : Economy m n) (k₀ : Fin n → ℝ) (c : ℝ → Fin m → ℝ)
    (k : ℝ → Fin n → ℝ) : Prop :=
  k 0 = k₀ ∧ ∀ t, 0 ≤ t →
    DifferentiableWithinAt ℝ k (Ici 0) t ∧ (c t, k t, derivWithin k (Ici 0) t) ∈ E.F

/-- **Competitive path.** In an economy of the general capital model, a path $(c, k)$ feasible
from $k(0)$ is competitive during $(0, T)$ at discount factors $\mu(t)$ and present-value prices
$p(t)$ of consumption flows and $q(t)$ of investment flows if, for every $t \in (0, T)$, $q$ has a
time derivative $\dot q(t)$ at $t$, $\mu(t) > 0$, $(p(t), q(t)) \ge 0$,
1. $c(t)$ maximizes $\mu(t) u(c) - p(t) c$ over $c \ge 0$, and
2. $(c(t), k(t), \dot k(t))$ maximizes $p(t) c + q(t) \dot k + \dot q(t) k$ over
   $(c, k, \dot k) \in F$,

where $\dot k(t)$ is the time derivative of $k$, which exists by feasibility; $-\dot q(t)$ is the
rental price of capital.

Source: introduced here, for the competitive paths of G. B. Asheim, W. Buchholz and C. Withagen,
"The Hartwick rule: myths and facts", Environmental and Resource Economics 25(2) (2003), 129–150
(the version read: the publisher's version): Section 2, Definition 1 with (1a) and (1b) (p. 132),
which are stated there with the first condition over all $c$. -/
def Economy.IsCompetitive (E : Economy m n) (T : ℝ) (c : ℝ → Fin m → ℝ) (k : ℝ → Fin n → ℝ)
    (μ : ℝ → ℝ) (p : ℝ → Fin m → ℝ) (q : ℝ → Fin n → ℝ) : Prop :=
  E.IsFeasible (k 0) c k ∧ ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ q t ∧ 0 < μ t ∧ 0 ≤ p t ∧
    0 ≤ q t ∧
    (∀ c', 0 ≤ c' → μ t * E.u c' - p t ⬝ᵥ c' ≤ μ t * E.u (c t) - p t ⬝ᵥ c t) ∧
    ∀ x ∈ E.F, p t ⬝ᵥ x.1 + q t ⬝ᵥ x.2.2 + deriv q t ⬝ᵥ x.2.1 ≤
      p t ⬝ᵥ c t + q t ⬝ᵥ deriv k t + deriv q t ⬝ᵥ k t

-- The value of net investment (genuine saving) `q(t) k̇(t)` at time `t`, for capital stocks `k` and
-- present-value prices `q` of investment flows; the rules use it at `t > 0` along feasible paths,
-- where `k` is differentiable. It has no docstring, and so no page of its own: the docstrings of
-- the Hartwick investment rules state it.
@[nolint docBlame]
noncomputable def valueOfNetInvestment (q : ℝ → Fin n → ℝ) (k : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  q t ⬝ᵥ deriv k t

/-- **Hartwick investment rule.** In an economy of the general capital model, the Hartwick
investment rule is followed along a path $(c, k)$ during $(0, T)$ if the path is competitive
during $(0, T)$ at discount factors $\mu$ and prices $(p, q)$, and $q(t) \dot k(t) = 0$ for all
$t \in (0, T)$.

Source: G. B. Asheim, W. Buchholz and C. Withagen, "The Hartwick rule: myths and facts",
Environmental and Resource Economics 25(2) (2003), 129–150 (the version read: the publisher's
version): Section 3, Definition 3 (p. 133). -/
def Economy.FollowsHartwickRule (E : Economy m n) (T : ℝ) (c : ℝ → Fin m → ℝ)
    (k : ℝ → Fin n → ℝ) (μ : ℝ → ℝ) (p : ℝ → Fin m → ℝ) (q : ℝ → Fin n → ℝ) : Prop :=
  E.IsCompetitive T c k μ p q ∧ ∀ t ∈ Ioo 0 T, valueOfNetInvestment q k t = 0

/-- **Generalized Hartwick investment rule.** In an economy of the general capital model, the
generalized Hartwick investment rule is followed along a path $(c, k)$ during $(0, T)$ if the path
is competitive during $(0, T)$ at discount factors $\mu$ and prices $(p, q)$, and $q(t) \dot k(t)$
is constant on $(0, T)$.

Source: G. B. Asheim, W. Buchholz and C. Withagen, "The Hartwick rule: myths and facts",
Environmental and Resource Economics 25(2) (2003), 129–150 (the version read: the publisher's
version): Section 3, Definition 4 (p. 134). -/
def Economy.FollowsGeneralizedHartwickRule (E : Economy m n) (T : ℝ) (c : ℝ → Fin m → ℝ)
    (k : ℝ → Fin n → ℝ) (μ : ℝ → ℝ) (p : ℝ → Fin m → ℝ) (q : ℝ → Fin n → ℝ) : Prop :=
  E.IsCompetitive T c k μ p q ∧ ∃ ν, ∀ t ∈ Ioo 0 T, valueOfNetInvestment q k t = ν

/-! ### Competitive paths with smooth technology -/

/-- **Regular competitive path.** In the general capital model with constant population, take a
path $(c,k)$ feasible from $k(0)$ and competitive on $(0,T)$ at discount factors $\mu$ and prices
$(p,q)$. Require $T>0$ and differentiability of consumption $c$ and investment $\dot k$ on this
interval (competitiveness already requires differentiability of $q$ there). The consumer maximizes
$\mu(t)u(x)-p(t)\cdot x$ over **all** $x\in\mathbb R^m$, not just nonnegative bundles. Utility is
strictly increasing and concave on this space. Smoothness of the joint technology means that near
each boundary point it is a sublevel set $f\le 0$ of a $C^1$ function vanishing there with nonzero
differential.

Source: ATLAS roadmap, *Competitive paths and the Hartwick investment rule*, first two paragraphs.
The local regular sublevel convention is chosen here for the full set of attainable triples. -/
structure Economy.IsRegularCompetitive (E : Economy m n) (T : ℝ) (c : ℝ → Fin m → ℝ)
    (k : ℝ → Fin n → ℝ) (μ : ℝ → ℝ) (p : ℝ → Fin m → ℝ) (q : ℝ → Fin n → ℝ) : Prop where
  horizon_pos : 0 < T
  competitive : E.IsCompetitive T c k μ p q
  smooth_technology : ∀ x ∈ frontier E.F,
    ∃ (f : (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → ℝ), ∃ V,
      IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ 1 f V ∧ f x = 0 ∧ fderiv ℝ f x ≠ 0 ∧
        ∀ y ∈ V, (y ∈ E.F ↔ f y ≤ 0)
  strictMono_u : StrictMono E.u
  concaveOn_u : ConcaveOn ℝ univ E.u
  consumption_max : ∀ t ∈ Ioo 0 T, ∀ x, μ t * E.u x - p t ⬝ᵥ x ≤ μ t * E.u (c t) - p t ⬝ᵥ c t
  consumption_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ c t
  investment_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv k) t

/-- **Hartwick investment rule on a regular competitive path.** The path $(c,k)$ is regular
competitive during $(0,T)$ at discount factors $\mu$ and prices $(p,q)$, and the value of net
investment $q(t)\cdot\dot k(t)$ vanishes throughout that interval.

Source: ATLAS roadmap, *Competitive paths and the Hartwick investment rule*, last paragraph. -/
def Economy.FollowsRegularHartwickRule (E : Economy m n) (T : ℝ) (c : ℝ → Fin m → ℝ)
    (k : ℝ → Fin n → ℝ) (μ : ℝ → ℝ) (p : ℝ → Fin m → ℝ) (q : ℝ → Fin n → ℝ) : Prop :=
  E.IsRegularCompetitive T c k μ p q ∧ ∀ t ∈ Ioo 0 T, valueOfNetInvestment q k t = 0

/-- **Generalized Hartwick investment rule on a regular competitive path.** The path $(c,k)$ is
regular competitive during $(0,T)$ at discount factors $\mu$ and prices $(p,q)$, and there is a
single real number $\nu$ such that $q(t)\cdot\dot k(t)=\nu$ for every $t\in(0,T)$.

Source: ATLAS roadmap, *Competitive paths and the Hartwick investment rule*, last paragraph. -/
def Economy.FollowsGeneralizedRegularHartwickRule (E : Economy m n) (T : ℝ) (c : ℝ → Fin m → ℝ)
    (k : ℝ → Fin n → ℝ) (μ : ℝ → ℝ) (p : ℝ → Fin m → ℝ) (q : ℝ → Fin n → ℝ) : Prop :=
  E.IsRegularCompetitive T c k μ p q ∧ ∃ ν, ∀ t ∈ Ioo 0 T, valueOfNetInvestment q k t = ν

/-! ### The Hartwick result -/

private lemma hasDerivAt_dotProduct {f g : ℝ → Fin n → ℝ} {f' g' : Fin n → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((hasDerivAt_pi.1 hf) i).mul ((hasDerivAt_pi.1 hg) i))
  simp only [dotProduct]
  rw [← Finset.sum_add_distrib]
  exact h

private lemma single_eq_smul (x : Fin m → ℝ) (i : Fin m) :
    Pi.single i (x i) = x i • (Pi.single i 1 : Fin m → ℝ) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private lemma fderiv_apply_eq_sum (L : (Fin m → ℝ) →L[ℝ] ℝ) (x : Fin m → ℝ) :
    L x = ∑ i, x i * L (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single_eq_smul, map_smul, smul_eq_mul]

/-- **The Hartwick result and its converse.** In an economy of the general capital model, let
$T > 0$, and let a path $(c, k)$ be competitive during $(0, T)$ at discount factors $\mu$ and
prices $(p, q)$, with $c$ and $\dot k$ differentiable on $(0, T)$. Then:
1. on $(0, T)$, $\mu(t)\, \partial u(c(t))/\partial c_i = p_i(t)$ whenever $c_i(t) > 0$, and
   $p(t) \dot c(t) + \frac{d}{dt}\bigl(q(t) \dot k(t)\bigr) = 0$;
2. if the Hartwick investment rule is followed during $(0, T)$, utility $u(c(t))$ is constant on
   $(0, T)$;
3. if the generalized Hartwick investment rule is followed during $(0, T)$, utility is constant on
   $(0, T)$;
4. if utility is constant on $(0, T)$, the generalized Hartwick investment rule is followed
   during $(0, T)$.

Source: derived here, for Lemma 1 and Propositions 1–3 of G. B. Asheim, W. Buchholz and C. Withagen,
"The Hartwick rule: myths and facts", Environmental and Resource Economics 25(2) (2003), 129–150
(the version read: the publisher's version): Section 2, Lemma 1 (p. 132), and Section 3,
Propositions 1 and 2 (p. 134) and Proposition 3 (p. 135), which are stated there for a smooth
technology $F$ and paths differentiable as far as the arguments require. -/
theorem Economy.hartwick_result (E : Economy m n) {T : ℝ} (hT : 0 < T) {c : ℝ → Fin m → ℝ}
    {k : ℝ → Fin n → ℝ} {μ : ℝ → ℝ} {p : ℝ → Fin m → ℝ} {q : ℝ → Fin n → ℝ}
    (hcomp : E.IsCompetitive T c k μ p q) (hc : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ c t)
    (hk' : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv k) t) :
    (∀ t ∈ Ioo 0 T, ∀ i, 0 < c t i → μ t * fderiv ℝ E.u (c t) (Pi.single i 1) = p t i) ∧
    (∀ t ∈ Ioo 0 T, p t ⬝ᵥ deriv c t + deriv (valueOfNetInvestment q k) t = 0) ∧
    (E.FollowsHartwickRule T c k μ p q →
      ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T, E.u (c s) = E.u (c t)) ∧
    (E.FollowsGeneralizedHartwickRule T c k μ p q →
      ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T, E.u (c s) = E.u (c t)) ∧
    ((∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T, E.u (c s) = E.u (c t)) →
      E.FollowsGeneralizedHartwickRule T c k μ p q) := by
  have hF := hcomp.1.2
  have hc0 : ∀ t, 0 < t → 0 ≤ c t := fun t ht => E.c_nonneg _ (hF t ht.le).2
  -- at `t > 0` the feasible triple uses the two-sided derivative of `k`
  have hFpos : ∀ s, 0 < s → (c s, k s, deriv k s) ∈ E.F := fun s hs => by
    have h := (hF s hs.le).2
    rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hs)] at h
  have hk : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ k t := fun t ht =>
    (hF t ht.1.le).1.differentiableAt (Ici_mem_nhds ht.1)
  have hq : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ q t := fun t ht => (hcomp.2 t ht).1
  -- item 1, the first-order conditions
  have h1 : ∀ t ∈ Ioo 0 T, ∀ i, 0 < c t i →
      μ t * fderiv ℝ E.u (c t) (Pi.single i 1) = p t i := by
    intro t ht i hci
    have hmax := (hcomp.2 t ht).2.2.2.2.1
    have hloc : IsLocalMax (fun x => μ t * E.u (Function.update (c t) i x) -
        p t ⬝ᵥ Function.update (c t) i x) (c t i) := by
      filter_upwards [Ioi_mem_nhds hci] with x hx
      have hnn : 0 ≤ Function.update (c t) i x := by
        intro j
        by_cases hj : j = i
        · subst hj
          simpa using hx.le
        · simpa [Function.update_of_ne hj] using hc0 t ht.1 j
      simpa [Function.update_eq_self] using hmax _ hnn
    have hupd := hasDerivAt_update (c t) i (c t i)
    have hu : HasFDerivAt E.u (fderiv ℝ E.u (c t)) (Function.update (c t) i (c t i)) := by
      rw [Function.update_eq_self]
      exact (E.differentiable_u (c t)).hasFDerivAt
    have hdu := hu.comp_hasDerivAt (c t i) hupd
    have hdp := hasDerivAt_dotProduct (hasDerivAt_const (c t i) (p t)) hupd
    have hder := (hdu.const_mul (μ t)).sub hdp
    have h0 := hloc.hasDerivAt_eq_zero hder
    simp only [zero_dotProduct, zero_add, dotProduct_single, mul_one] at h0
    linarith
  -- item 1, the identity `p ċ + (q k̇)˙ = 0`
  have h2 : ∀ t ∈ Ioo 0 T, p t ⬝ᵥ deriv c t + deriv (valueOfNetInvestment q k) t = 0 := by
    intro t ht
    have hloc : IsLocalMax (fun s => p t ⬝ᵥ c s + q t ⬝ᵥ deriv k s + deriv q t ⬝ᵥ k s) t := by
      filter_upwards [Ioi_mem_nhds ht.1] with s hs
      exact (hcomp.2 t ht).2.2.2.2.2 _ (hFpos s hs)
    have hder := ((hasDerivAt_dotProduct (hasDerivAt_const t (p t)) (hc t ht).hasDerivAt).add
      (hasDerivAt_dotProduct (hasDerivAt_const t (q t)) (hk' t ht).hasDerivAt)).add
      (hasDerivAt_dotProduct (hasDerivAt_const t (deriv q t)) (hk t ht).hasDerivAt)
    have h0 := hloc.hasDerivAt_eq_zero hder
    have hv : HasDerivAt (valueOfNetInvestment q k)
        (deriv q t ⬝ᵥ deriv k t + q t ⬝ᵥ deriv (deriv k) t) t :=
      hasDerivAt_dotProduct (hq t ht).hasDerivAt (hk' t ht).hasDerivAt
    rw [hv.deriv]
    simp only [zero_dotProduct, zero_add] at h0
    linarith
  -- `μ u̇ = p ċ`
  have hu : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => E.u (c s))
      (fderiv ℝ E.u (c t) (deriv c t)) t := fun t ht =>
    (E.differentiable_u (c t)).hasFDerivAt.comp_hasDerivAt t (hc t ht).hasDerivAt
  have hkey : ∀ t ∈ Ioo 0 T, μ t * deriv (fun s => E.u (c s)) t = p t ⬝ᵥ deriv c t := by
    intro t ht
    rw [(hu t ht).deriv, fderiv_apply_eq_sum, Finset.mul_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (hc0 t ht.1 i).lt_or_eq with hpos | hzero
    · rw [← h1 t ht i hpos]
      ring
    · have hmin : IsLocalMin (fun s => c s i) t := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs
        rw [← hzero]
        exact hc0 s hs i
      have hci := hmin.hasDerivAt_eq_zero ((hasDerivAt_pi.1 (hc t ht).hasDerivAt) i)
      rw [hci]
      ring
  have hdiff_u : DifferentiableOn ℝ (fun s => E.u (c s)) (Ioo 0 T) := fun t ht =>
    (hu t ht).differentiableAt.differentiableWithinAt
  have hdiff_v : DifferentiableOn ℝ (valueOfNetInvestment q k) (Ioo 0 T) := fun t ht =>
    (hasDerivAt_dotProduct (hq t ht).hasDerivAt (hk' t ht).hasDerivAt).differentiableAt
      |>.differentiableWithinAt
  -- a constant value of net investment keeps utility constant
  have hconst : (∃ ν, ∀ t ∈ Ioo 0 T, valueOfNetInvestment q k t = ν) →
      ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T, E.u (c s) = E.u (c t) := by
    rintro ⟨ν, hν⟩ s hs t ht
    refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff_u (fun x hx => ?_) hs ht
    have hdv : deriv (valueOfNetInvestment q k) x = 0 := by
      have heq : valueOfNetInvestment q k =ᶠ[𝓝 x] fun _ => ν := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hν y hy
      rw [heq.deriv_eq, deriv_const]
    have := hkey x hx
    have h2x := h2 x hx
    rw [hdv, add_zero] at h2x
    rw [h2x] at this
    exact (mul_eq_zero.1 this).resolve_left (hcomp.2 x hx).2.1.ne'
  refine ⟨h1, h2, fun hH => hconst ⟨0, hH.2⟩, fun hG => hconst hG.2, fun hU => ⟨hcomp, ?_⟩⟩
  -- constant utility keeps the value of net investment constant
  have hmid : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  refine ⟨valueOfNetInvestment q k (T / 2), fun t ht => ?_⟩
  refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff_v (fun x hx => ?_) ht hmid
  have hdu : deriv (fun s => E.u (c s)) x = 0 := by
    have heq : (fun s => E.u (c s)) =ᶠ[𝓝 x] fun _ => E.u (c x) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hU y hy x hx
    rw [heq.deriv_eq, deriv_const]
  have := hkey x hx
  rw [hdu, mul_zero] at this
  have h2x := h2 x hx
  rw [← this, zero_add] at h2x
  exact h2x

end Domains.Economics.HartwickRule
