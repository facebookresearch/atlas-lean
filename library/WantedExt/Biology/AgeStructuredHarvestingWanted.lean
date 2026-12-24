/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.AgeStructuredHarvesting
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Analytic targets for age-structured rate harvesting

These statements concern direct removal, not the effort problem. Functions are representatives;
control bounds, state nonnegativity, weak derivatives and uniqueness of a costate are understood
almost everywhere on their respective domains. Boundary and terminal-time evaluations use the
characteristic representatives. Source: Yu, Wang and Liang, doi:10.1155/ijmm/6212516;
numbering from <https://arxiv.org/abs/2603.09767v3>.
-/

@[expose] public section

noncomputable section

namespace AgeStructuredHarvesting

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-- A rate-control pair consists of a removal field `u(t,a)` and a boundary inflow `p(t)`,
represented by real functions; the box and the nonnegative-state condition are imposed separately.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (10), (13), (15). -/
abbrev RateControl := (ℝ × ℝ → ℝ) × (ℝ → ℝ)

/-- Rate-problem data: a finite positive maximal age `A`, positive discount `r` and positive rate
and inflow caps; nonnegative essentially bounded mortality `μ` and value `c` on `Q=(0,∞)×(0,A)`,
nonnegative essentially bounded cost `k` on `(0,∞)`, and a nonnegative `L¹(0,A)` initial density
`x₀`. Sign restrictions on the coefficients and initial data hold almost everywhere.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, §§3.3–3.4, Problem 4.1 and (R1). -/
structure RateProblem where
  A : ℝ
  r : ℝ
  uMax : ℝ
  pMax : ℝ
  μ : ℝ × ℝ → ℝ
  c : ℝ × ℝ → ℝ
  k : ℝ → ℝ
  x₀ : ℝ → ℝ
  age_pos : 0 < A
  discount_pos : 0 < r
  rate_cap_pos : 0 < uMax
  inflow_cap_pos : 0 < pMax
  mortality_bounded : MemLp μ ⊤ (volume.restrict (cylinder A))
  value_bounded : MemLp c ⊤ (volume.restrict (cylinder A))
  cost_bounded : MemLp k ⊤ (volume.restrict (Ioi 0))
  initial_integrable : IntegrableOn x₀ (Ioo 0 A)
  mortality_nonneg : ∀ᵐ z ∂volume.restrict (cylinder A), 0 ≤ μ z
  value_nonneg : ∀ᵐ z ∂volume.restrict (cylinder A), 0 ≤ c z
  cost_nonneg : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ k t
  initial_nonneg : ∀ᵐ a ∂volume.restrict (Ioo 0 A), 0 ≤ x₀ a

namespace RateProblem

/-- For rate-problem data `D`, the control box consists of essentially bounded pairs `(u,p)`
with `0 ≤ u ≤ uMax` almost everywhere on the cylinder and `0 ≤ p ≤ pMax` almost everywhere on
the positive time axis. This set does not impose nonnegativity of the induced stock.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (10), (13). -/
def box (D : RateProblem) : Set RateControl := {v |
  MemLp v.1 ⊤ (volume.restrict (cylinder D.A)) ∧ MemLp v.2 ⊤ (volume.restrict (Ioi 0)) ∧
  (∀ᵐ z ∂volume.restrict (cylinder D.A), v.1 z ∈ Icc 0 D.uMax) ∧
  ∀ᵐ t ∂volume.restrict (Ioi 0), v.2 t ∈ Icc 0 D.pMax}

/-- For rate-problem data `D`, a pair is state-admissible if it belongs to the control box and
its mild state, propagated from the inflow and initial profile with mortality and direct removals,
is nonnegative almost everywhere on `(0,∞)×(0,A)`.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (15), (18)–(20). -/
def admissible (D : RateProblem) : Set RateControl := {v ∈ D.box |
  ∀ᵐ z ∂volume.restrict (cylinder D.A), 0 ≤ rateState D.μ D.x₀ v.1 v.2 z}

local notation "stateOf" => fun (D : RateProblem) (v : RateControl) =>
  rateState (RateProblem.μ D) (RateProblem.x₀ D) (Prod.fst v) (Prod.snd v)
local notation "payoffOf" => fun (D : RateProblem) (v : RateControl) =>
  ratePayoff (RateProblem.A D) (RateProblem.r D) (RateProblem.c D) (RateProblem.k D)
    (Prod.fst v) (Prod.snd v)
local notation "slab" => fun (A T : ℝ) => Set.prod (Ioo (0 : ℝ) T) (Ioo (0 : ℝ) A)
local notation "blend" => fun (θ : ℝ) (u v : RateControl) =>
  ((1 - θ) • u + θ • v : RateControl)

/-- For controls `u,v`, the linearized state in their difference direction is the characteristic
state driven by `v₁-u₁` and boundary inflow `v₂-u₂`, with the same natural mortality and zero
initial data. It is a signed variation, not a nonnegative stock.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (22)–(23). -/
def variation (D : RateProblem) (u v : RateControl) :=
  rateState D.μ (fun _ => 0) (fun z => v.1 z - u.1 z) (fun t => v.2 t - u.2 t)

/-- A control sequence `fₙ` converges against all `L¹(m)` test functions to `g` when, for
every `m`-integrable `φ`, the real integrals of `φ fₙ` tend to the integral of `φ g`. For
controls in an `L∞` box this is weak-star sequential convergence. Outside that application the
definition simply compares totalized real integrals.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Theorem 4.3 (weak-star pairings). -/
def weakStarLimit {α : Type*} [MeasurableSpace α] (m : Measure α)
    (f : ℕ → α → ℝ) (g : α → ℝ) : Prop :=
  ∀ φ : α → ℝ, Integrable φ m →
    Tendsto (fun n => ∫ z, φ z * f n z ∂m) atTop (𝓝 (∫ z, φ z * g z ∂m))

/-- For rate-problem data `D`, the mild state map takes each box control to `L¹` on every
finite time-age slab. On the box it preserves convex combinations almost everywhere. If a
sequence of box controls converges to a box control weak-star in both components (pairings with
every `L¹` test converge), the integrated absolute state difference tends to zero on every finite
slab. These are hypotheses on the map, not consequences asserted for every boundary inflow.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Remark 3.1 and Theorem 4.3. -/
def HasContinuousAffineState (D : RateProblem) : Prop :=
  (∀ v ∈ D.box, ∀ T > 0, IntegrableOn (stateOf D v) (slab D.A T)) ∧
  (∀ u ∈ D.box, ∀ v ∈ D.box, ∀ θ ∈ Icc (0 : ℝ) 1,
    stateOf D (blend θ u v) =ᵐ[volume.restrict (cylinder D.A)]
      fun z => (1 - θ) * stateOf D u z + θ * stateOf D v z) ∧
  ∀ (v : ℕ → RateControl) (u : RateControl), (∀ n, v n ∈ D.box) → u ∈ D.box →
    weakStarLimit (volume.restrict (cylinder D.A)) (fun n => (v n).1) u.1 →
    weakStarLimit (volume.restrict (Ioi 0)) (fun n => (v n).2) u.2 →
    ∀ T > 0, Tendsto (fun n => ∫ z in slab D.A T, |stateOf D (v n) z - stateOf D u z|) atTop (𝓝 0)

/-- For rate-problem data (positive finite age, caps and discount, bounded nonnegative mortality,
harvest value and inflow cost, nonnegative integrable initial density), suppose the nonnegative-
state feasible set is nonempty and the mild state map into local `L¹` is affine and sequentially
continuous from the weak-star box. Then some feasible rate and inflow maximize the infinite-
horizon discounted harvest revenue minus inflow cost among all feasible controls.

Hypothesis: `D` satisfies the rate-data bounds, positivity and integrability above.
Hypothesis: each box state is locally `L¹`, and the map preserves convex combinations.
Hypothesis: weak-star sequential convergence in the box gives `L¹` convergence on finite slabs.
Hypothesis: at least one box control has nonnegative stock almost everywhere.
Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Theorem 4.3, Problem 4.1. -/
theorem_wanted exists_rate_optimum (D : RateProblem) (hstate : D.HasContinuousAffineState)
    (hne : D.admissible.Nonempty) : ∃ v ∈ D.admissible, IsMaxOn (payoffOf D) D.admissible v

/-- Sequential weak-star closedness of the state-admissible set relative to the rate box:
if box controls converge weak-star in both components, and every approximating control has a
nonnegative characteristic state almost everywhere, the limit does too. This asks for preservation
of a sign, not for convergence in norm of the transported boundary values. The bounded box has a
separable `L¹` predual, so sequences suffice here.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Remark 3.1 and the proof of Theorem 4.3. -/
def AdmissibleWeakStarClosed (D : RateProblem) : Prop :=
  ∀ (v : ℕ → RateControl) (u : RateControl), (∀ n, v n ∈ D.admissible) → u ∈ D.box →
    weakStarLimit (volume.restrict (cylinder D.A)) (fun n => (v n).1) u.1 →
    weakStarLimit (volume.restrict (Ioi 0)) (fun n => (v n).2) u.2 → u ∈ D.admissible

/-- Concrete transport target: the nonnegative-state feasible set for the characteristic formula
is weak-star closed relative to the control box. It is the closedness used in the direct method,
not continuity into the norm topology of local `L¹`.

Hypothesis: positive finite age, caps and discount; nonnegative bounded mortality, value and
inflow cost; nonnegative integrable initial profile, as specified in `RateProblem`.
Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Remark 3.1 (closedness assertion);
the separate transport target does not assume strong convergence of states. -/
theorem_wanted admissible_weakStarClosed (D : RateProblem) : D.AdmissibleWeakStarClosed

/-- If the nonnegative-state feasible set of a rate problem is nonempty and relatively weak-star
closed in the bounded control box, discounted net revenue attains its maximum on that set.
The objective pairs the two controls with the `L¹` weights `exp(-rt)c` and `exp(-rt)k`.
No norm convergence of the state map, or compactness of transported inflows in `L¹`, is required.

Hypothesis: positive finite age, caps and discount, with the bounded data and initial profile of
`RateProblem`.
Hypothesis: membership of the nonnegative-state feasible set is preserved by weak-star box limits.
Hypothesis: there exists a feasible control.
Sources: Yu, Wang and Liang, arXiv:2603.09767v3, proof of Theorem 4.3 (direct-method step,
separated here from the stated state-map hypothesis). -/
theorem_wanted exists_rate_optimum_of_weakStarClosed (D : RateProblem)
    (hclosed : D.AdmissibleWeakStarClosed) (hne : D.admissible.Nonempty) :
    ∃ v ∈ D.admissible, IsMaxOn (payoffOf D) D.admissible v

/-- On a time-age region `Q`, `ft,fa` are the weak partial derivatives of `f` if all three
are locally integrable, and every smooth real test function with compact support in `Q` satisfies
`∫ f ∂tφ = -∫ ft φ` and `∫ f ∂aφ = -∫ fa φ`. All four integrals use Lebesgue measure on `Q`.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (R5)–(R6) (local Sobolev regularity). -/
def weakGradient (Q : Set (ℝ × ℝ)) (f ft fa : ℝ × ℝ → ℝ) : Prop :=
  LocallyIntegrableOn f Q ∧ LocallyIntegrableOn ft Q ∧ LocallyIntegrableOn fa Q ∧
  ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
    (∫ z in Q, f z * (fderiv ℝ φ z) (1, 0)) = -(∫ z in Q, ft z * φ z) ∧
    (∫ z in Q, f z * (fderiv ℝ φ z) (0, 1)) = -(∫ z in Q, fa z * φ z)

/-- For rate-problem data, every box control has a locally `L¹` characteristic state and an
absolutely integrable discounted absolute payoff. On each segment from a box control `u` to a
box control `v`, the state increment is exactly the segment parameter times the zero-initial-data
linearized state with inputs `v-u` (an a.e. identity). Hence this is also its one-sided
Gâteaux variation. The characteristic formula fixes the mild solution and its initial/inflow data.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (R2)–(R4), (22)–(23);
exact segment identity uses the affine rate equation. -/
def HasRateVariations (D : RateProblem) : Prop :=
  ∀ u ∈ D.box,
    (∀ T > 0, IntegrableOn (stateOf D u) (slab D.A T)) ∧
    IntegrableOn (fun t => Real.exp (-D.r * t) *
      ((∫ a in Ioo 0 D.A, |D.c (t, a) * u.1 (t, a)|) + |D.k t * u.2 t|)) (Ioi 0) ∧
    ∀ v ∈ D.box, (∀ T > 0, IntegrableOn (D.variation u v) (slab D.A T)) ∧
      ∀ θ ∈ Icc (0 : ℝ) 1, stateOf D (blend θ u v) =ᵐ[volume.restrict (cylinder D.A)]
        fun z => stateOf D u z + θ * D.variation u v z

/-- For a feasible pair `u`, a qualified state-constraint density `η` is nonnegative and locally
integrable on the open cylinder, annihilates its stock almost everywhere, and is a Lagrange
multiplier for the reduced problem: against every box competitor `v` the discounted pairing of
`η` with the induced first variation `δx` is integrable and `J(v)-J(u)+∫ exp(-rt)η δx ≤ 0`.
This last inequality expresses multiplier stationarity *before* introducing an adjoint; mere
complementarity of an arbitrary nonnegative function is not a constraint qualification.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (R7), (21)–(25), Theorem 4.8(v). -/
def IsStateMultiplier (D : RateProblem) (u : RateControl) (η : ℝ × ℝ → ℝ) : Prop :=
  LocallyIntegrableOn η (cylinder D.A) ∧
  (∀ᵐ z ∂volume.restrict (cylinder D.A), 0 ≤ η z ∧ η z * stateOf D u z = 0) ∧
  ∀ v ∈ D.box,
    let term := fun z : ℝ × ℝ => Real.exp (-D.r * z.1) * η z * D.variation u v z
    IntegrableOn term (cylinder D.A) ∧
      payoffOf D v - payoffOf D u + (∫ z in cylinder D.A, term z) ≤ 0

/-- At a finite time `T`, the discounted terminal pairing of price `L` and variation `dx` is
`∫₀ᴬ exp(-rT)L(T,a)dx(T,a)da`. This real integral is totalized; the Green formula assumes
integrable trace products where it uses the pairing.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Lemma 4.6 and (27). -/
def terminalPairing (D : RateProblem) (L dx : ℝ × ℝ → ℝ) (T : ℝ) :=
  ∫ a in Ioo 0 D.A, Real.exp (-D.r * T) * L (T, a) * dx (T, a)

/-- The box comparison `v` generates a state-admissible first variation from `u` when there is
an `ε ∈ (0,1]` such that every control on the segment `u+θ(v-u)`, `0 ≤ θ ≤ ε`, has nonnegative
stock and belongs to the box. This is a one-sided direction at a binding constraint. Requiring
the entire segment up to `v` would exclude a direction that is feasible for small steps.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, §4.3 before (22), and Theorem 4.8(iii)–(iv). -/
def feasibleVariations (D : RateProblem) (u : RateControl) : Set RateControl := {v ∈ D.box |
  ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ θ ∈ Icc 0 ε, blend θ u v ∈ D.admissible}

/-- Combined characteristic duality for full-box comparisons. With `P=exp(-rt)λ` the discounted
backward price and `dx` the zero-initial-data mild variation induced by `v-u`, the discounted
state pairing `∫ exp(-rt)η dx` equals the inflow pairing `∫ P(t,0)δp` minus the removal pairing
`∫ P δu`. All three pairings are integrable. Together with the full-box reduced multiplier
inequality this gives the integrated switching inequality. The comparison state need not remain
nonnegative; no separate time or age derivative of `P dx` enters this identity.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (22)–(25); full-box pairing in characteristic
form for the multiplier inequality in the proof of Theorem 4.8. -/
def HasCharacteristicDuality (D : RateProblem) (u : RateControl) (η : ℝ × ℝ → ℝ) : Prop :=
  let P := fun z : ℝ × ℝ => Real.exp (-D.r * z.1) * ratePrice D.A D.r D.μ η z
  ∀ v ∈ D.box,
    let stateTerm := fun z : ℝ × ℝ => Real.exp (-D.r * z.1) * η z * D.variation u v z
    let inflow := fun t => P (t, 0) * (v.2 t - u.2 t)
    let removal := fun z => P z * (v.1 z - u.1 z)
    IntegrableOn stateTerm (cylinder D.A) ∧ IntegrableOn inflow (Ioi 0) ∧
    IntegrableOn removal (cylinder D.A) ∧
    (∫ z in cylinder D.A, stateTerm z) = (∫ t in Ioi 0, inflow t) - ∫ z in cylinder D.A, removal z

/-- Regularity and Green's formula for a multiplier `η` at control `u`. Its source is integrable
along almost every forward characteristic up to maximal age (including those entering at age
zero). The discounted characteristic price `P = exp(-rt)λ` has two locally `L¹` weak partials
`Pt,Pa`. Only for state-admissible first variations `dx` (the segment stays feasible for small
positive steps), the weighted weak partials `Bt=P ∂t dx` and `Ba=P ∂a dx`
are specified by the distributional product rule: `P dx` has weak gradient
`(Bt+Pt dx,Ba+Pa dx)`. Their sum is `P(-μ dx-δu)`. On each finite slab `P dx`, `Bt`, `Ba`,
`Pt dx` and `Pa dx` are separately integrable, as are the boundary trace products. Time
integration by parts gives the discounted final-time pairing (zero initial variation); age
integration by parts gives outflow minus inflow. The final pairing tends to zero. Thus the two
identities give the transport identity, without inferring separate integrability from that of a
sum or requiring an unweighted rough state to have classical partials.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (R5)–(R6), (22)–(24), (27). -/
def HasAdjointCalculus (D : RateProblem) (u : RateControl) (η : ℝ × ℝ → ℝ) : Prop :=
  let L := ratePrice D.A D.r D.μ η
  let P := fun z : ℝ × ℝ => Real.exp (-D.r * z.1) * L z
  (∀ᵐ z ∂volume.restrict (cylinder D.A),
    IntervalIntegrable (fun s => η (z.1 + (s - z.2), s)) volume z.2 D.A) ∧
  (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
    IntervalIntegrable (fun s => η (t + s, s)) volume 0 D.A) ∧
  ∃ Pt Pa, weakGradient (cylinder D.A) P Pt Pa ∧ ∀ v ∈ D.feasibleVariations u,
    let dx := D.variation u v
    let outflow := fun t => P (t, D.A) * dx (t, D.A)
    let inflow := fun t => P (t, 0) * (v.2 t - u.2 t)
    ∃ Bt Ba : ℝ × ℝ → ℝ,
      weakGradient (cylinder D.A) (fun z => P z * dx z)
        (fun z => Bt z + Pt z * dx z) (fun z => Ba z + Pa z * dx z) ∧
      (∀ᵐ z ∂volume.restrict (cylinder D.A),
        Bt z + Ba z = P z * (-D.μ z * dx z - (v.1 z - u.1 z))) ∧
      (∀ T > 0, let Q := slab D.A T
        IntegrableOn (fun z => P z * dx z) Q ∧ IntegrableOn Bt Q ∧ IntegrableOn Ba Q ∧
        IntegrableOn (fun z => Pt z * dx z) Q ∧ IntegrableOn (fun z => Pa z * dx z) Q ∧
        IntegrableOn (fun a => P (T, a) * dx (T, a)) (Ioo 0 D.A) ∧
        IntegrableOn outflow (Ioo 0 T) ∧ IntegrableOn inflow (Ioo 0 T) ∧
        (∫ z in Q, Bt z + Pt z * dx z) = D.terminalPairing L dx T ∧
        (∫ z in Q, Ba z + Pa z * dx z) = (∫ t in Ioo 0 T, outflow t) - ∫ t in Ioo 0 T, inflow t) ∧
      Tendsto (D.terminalPairing L dx) atTop (𝓝 0)

/-- A terminal-age mild costate for rate-problem data and density `η` vanishes at age `A` for
`t ≥ 0`. From almost every `(t,a)` the transport source `(r+μ)λ-η` is integrable along the
remaining characteristic and its integral up to every age `s ∈ [a,A]` equals the increment in
`λ`. This formulation fixes the outflow trace, not merely values on a two-dimensional null set.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Theorem 4.8(i)–(ii), (26)–(27). -/
def IsTerminalCostate (D : RateProblem) (η L : ℝ × ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, L (t, D.A) = 0) ∧
  ∀ᵐ z ∂volume.restrict (cylinder D.A),
    let path := fun s => (z.1 + (s - z.2), s)
    let rhs := fun s => (D.r + D.μ (path s)) * L (path s) - η (path s)
    IntervalIntegrable rhs volume z.2 D.A ∧
    ∀ s ∈ Icc z.2 D.A, L (path s) - L z = ∫ q in z.2..s, rhs q

/-- An optimal state-admissible pair `u` for rate data as in (R1), with the locally integrable
mild states, linearized variations and payoff integrability of (R2)–(R4), admits the following
necessary system under the following qualification: nonpositive payoff variation in every
feasible comparison direction supplies a state multiplier as in (R7) for which the weak
regularity, Green's formula and discounted transversality of (R5)–(R6) hold. The returned density
retains both the reduced multiplier inequality and this regularity for its own discounted price.
Separate time and age identities and transversality apply to state-admissible first variations.
For arbitrary box comparisons the combined characteristic identity converts the state pairing
in the multiplier inequality to inflow minus removal, without separate derivatives of `P dx`.
The density annihilates the stock almost everywhere. Its backward characteristic price `λ` is
the unique (up to a.e. equality) terminal-age mild solution of `Dλ=(r+μ)λ-η`, with zero outflow
trace and vanishing discounted terminal pairing for every feasible variation. Almost everywhere
`u` is zero where `c<λ` and maximal where `λ<c`; boundary inflow is zero where `λ(t,0)<k(t)` and
maximal where `k(t)<λ(t,0)`. No first-order restriction is imposed on a tie, and no independent
uniqueness of the state multiplier is asserted.

Hypothesis: `D` satisfies the rate-data bounds (R1), including positive age, caps and discount.
Hypothesis: `u` belongs to the box and its stock is nonnegative almost everywhere.
Hypothesis: `u` maximizes discounted net revenue among all such pairs.
Hypothesis: box states and their linearized variations are locally `L¹` and satisfy (R2)–(R4).
Hypothesis: nonpositive feasible variations of the payoff admit a qualified density satisfying
(R7) on the full box, (R5) for the price, and separate (R6) identities and limits for
state-admissible first variations.
Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Theorem 4.8, (26)–(30). -/
theorem_wanted rate_optimality_system (D : RateProblem) (u : RateControl)
    (hu : u ∈ D.admissible) (hopt : IsMaxOn (payoffOf D) D.admissible u) (hv : D.HasRateVariations)
    (hqualified : (∀ w ∈ D.admissible, ratePayoff D.A D.r D.c D.k
        (fun z => w.1 z - u.1 z) (fun t => w.2 t - u.2 t) ≤ 0) →
      ∃ η, D.IsStateMultiplier u η ∧ D.HasAdjointCalculus u η) :
    ∃ η : ℝ × ℝ → ℝ, let L := ratePrice D.A D.r D.μ η
      D.IsStateMultiplier u η ∧ D.HasAdjointCalculus u η ∧ D.HasCharacteristicDuality u η ∧
      (∀ᵐ z ∂volume.restrict (cylinder D.A),
        0 ≤ η z ∧ 0 ≤ stateOf D u z ∧ η z * stateOf D u z = 0) ∧
      D.IsTerminalCostate η L ∧
      (∀ K, D.IsTerminalCostate η K → K =ᵐ[volume.restrict (cylinder D.A)] L) ∧
      (∀ v ∈ D.feasibleVariations u,
        Tendsto (D.terminalPairing L (D.variation u v)) atTop (𝓝 0)) ∧
      (∀ᵐ z ∂volume.restrict (cylinder D.A),
        (D.c z < L z → u.1 z = 0) ∧ (L z < D.c z → u.1 z = D.uMax)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        (L (t, 0) < D.k t → u.2 t = 0) ∧ (D.k t < L (t, 0) → u.2 t = D.pMax))

end RateProblem

end AgeStructuredHarvesting
