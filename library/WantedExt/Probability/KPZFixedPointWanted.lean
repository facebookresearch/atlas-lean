/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace MathlibExt.Probability.KPZFixedPointWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction

noncomputable section

/-- The upper semicontinuous, nontrivial height profiles with at most linear growth. The
real upper bound also excludes the value `+∞`. -/
def UC := {h : ℝ → EReal // UpperSemicontinuous h ∧
  (∃ a b : ℝ, ∀ x, h x ≤ ((a + b * |x| : ℝ) : EReal)) ∧ ∃ x, h x ≠ ⊥}

/-- The exponential coordinate on `[-∞, ∞)`, sending `-∞` to zero. -/
def exponentialHeight (y : EReal) : ℝ := if y = ⊥ then 0 else Real.exp y.toReal

/-- A restricted hypograph in the exponential height coordinate used in MQR, §3.1. -/
def localHypograph (h : UC) (M : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ M ∧ 0 ≤ p.2 ∧ p.2 ≤ exponentialHeight (h.1 p.1)}

/-- Local `UC` convergence from MQR §3.1: one linear upper bound `a + b|x|` (`b > 0`) for the whole
sequence, and, for every `M ≥ 1`, Hausdorff convergence of the hypographs restricted to `[-M, M]` in
the exponential height coordinate. -/
def LocallyUCConverges (u : ℕ → UC) (h : UC) : Prop :=
  (∃ a b : ℝ, 0 < b ∧ ∀ n x, (u n).1 x ≤ ((a + b * |x| : ℝ) : EReal)) ∧
    ∀ M : ℝ, 1 ≤ M → Filter.Tendsto
      (fun n => Metric.hausdorffDist (localHypograph (u n) M) (localHypograph h M))
      Filter.atTop (𝓝 0)

/-- The topology specified by local `UC` convergence. A set is open when every locally
convergent sequence with limit in it is eventually in it; MQR's state space is sequential. -/
instance : TopologicalSpace UC where
  IsOpen U := ∀ (u : ℕ → UC) (h : UC), LocallyUCConverges u h → h ∈ U →
    ∀ᶠ n in Filter.atTop, u n ∈ U
  isOpen_univ := by
    intro u h _ _
    exact Filter.Eventually.of_forall fun _ => Set.mem_univ _
  isOpen_inter := by
    intro U V hU hV u h hu hh
    exact (hU u h hu hh.1).and (hV u h hu hh.2)
  isOpen_sUnion := by
    intro S hS u h hu hh
    obtain ⟨U, hUS, hhU⟩ := hh
    exact (hS U hUS u h hu hhU).mono fun _ hn => ⟨U, hUS, hn⟩

instance : MeasurableSpace UC := borel UC

instance : BorelSpace UC := ⟨rfl⟩

/-- The Airy contour integral along the rays of arguments `±π/3`, written as a real integral.
This is `Ai(z)` in MQR, §3.3. -/
def airy (z : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ r in Set.Ioi (0 : ℝ),
    Real.exp (-r ^ 3 / 3 - z * r / 2) *
      Real.sin (Real.pi / 3 - Real.sqrt 3 * z * r / 2)

/-- The Airy semigroup kernel `S_{t,x}(v,u) = t^{-1/3} exp(2x³/(3t²) - (v-u)x/t) Ai(-t^{-1/3}(v-u) +
t^{-4/3}x²)` for `t > 0`, MQR (3.11). -/
def airyKernel (t x v u : ℝ) : ℝ :=
  t ^ (-1 / 3 : ℝ) * Real.exp (2 * x ^ 3 / (3 * t ^ 2) - (v - u) * x / t) *
    airy (-t ^ (-1 / 3 : ℝ) * (v - u) + t ^ (-4 / 3 : ℝ) * x ^ 2)

/-- Brownian paths with diffusion coefficient two and starting height `v`. -/
def brownianPath (v : ℝ) (ω : C(ℝ≥0, ℝ)) (s : ℝ≥0) : ℝ :=
  v + Real.sqrt 2 * ω s

/-- First entrance into the hypograph; the infimum of the empty set is `∞`. -/
def hypographHittingTime (h : ℝ → EReal) (v : ℝ) (ω : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  ⨅ s : {s : ℝ≥0 // ((brownianPath v ω s : ℝ) : EReal) ≤ h s}, (s.1 : ℝ≥0∞)

/-- The integrand `S_{t,x-τ}(B(τ), u) 1_{τ<∞}` of MQR (3.12), where `B(s) = v + √2 ω(s)` and `τ` is
its hitting time of the hypograph of `h`; it is `0` when `τ = ∞`. -/
def brownianHittingIntegrand (h : ℝ → EReal) (t x v u : ℝ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  if hypographHittingTime h v ω = ∞ then 0 else
    airyKernel t (x - (hypographHittingTime h v ω).toReal)
      (brownianPath v ω (hypographHittingTime h v ω).toNNReal) u

/-- For a measure `W` on continuous paths, the `W`-integral of the hitting integrand; with `W` the
law of standard Brownian motion this is the Brownian hitting operator `S^{hypo(h)}_{t,x}(v,u)` of
MQR (3.12). -/
def brownianHittingKernel (W : Measure C(ℝ≥0, ℝ)) (h : ℝ → EReal)
    (t x v u : ℝ) : ℝ :=
  ∫ ω, brownianHittingIntegrand h t x v u ω ∂W

/-- The `z`-integrand `S^{hypo(h⁻)}_{t,-x}(z,u) S_{t,y}(z,v) + S_{t,-x}(z,u)
S^{hypo(h⁺)}_{t,y}(z,v) - S^{hypo(h⁻)}_{t,-x}(z,u) S^{hypo(h⁺)}_{t,y}(z,v)`, with `h⁻(r) = h(-r)`,
`h⁺` = `h` on `[0, ∞)`, and the hitting kernels taken under `W`: the second term of MQR (3.31),
with (3.30) expanded using `(S_{t,x})^* S_{t,-x} = I`. -/
def scatteringIntegrand (W : Measure C(ℝ≥0, ℝ)) (h : UC)
    (t x y u v z : ℝ) : ℝ :=
  brownianHittingKernel W (fun r => h.1 (-r)) t (-x) z u * airyKernel t y z v +
    airyKernel t (-x) z u * brownianHittingKernel W h.1 t y z v -
    brownianHittingKernel W (fun r => h.1 (-r)) t (-x) z u *
      brownianHittingKernel W h.1 t y z v

/-- The extended Brownian scattering kernel of MQR (3.31):
`-(4π(y-x))^{-1/2} exp(-(u-v)²/(4(y-x))) 1_{x<y}` plus the `z`-integral of the scattering integrand.
-/
def extendedScatteringKernel (W : Measure C(ℝ≥0, ℝ)) (h : UC)
    (t x y u v : ℝ) : ℝ :=
  (if x < y then
    -Real.exp (-(u - v) ^ 2 / (4 * (y - x))) / Real.sqrt (4 * Real.pi * (y - x))
  else 0) + ∫ z, scatteringIntegrand W h t x y u v z

/-- The determinant `det[K_ext(x_{i(j)}, u_j; x_{i(k)}, u_k)]_{j,k<n}` integrated in the `n`-th term
of the Fredholm series (MQR (A.1)) on `{x_1, …, x_m} × ℝ`. -/
def fredholmIntegrand (W : Measure C(ℝ≥0, ℝ)) (h : UC) (t : ℝ)
    (m : ℕ) (x : Fin m → ℝ) (n : ℕ) (i : Fin n → Fin m) (u : Fin n → ℝ) : ℝ :=
  Matrix.det (fun j k : Fin n =>
    extendedScatteringKernel W h t (x (i j)) (x (i k)) (u j) (u k))

/-- The `n`th coefficient of `det(I - χ_a K_ext χ_a)` on the extended space. -/
def fredholmCoefficient (W : Measure C(ℝ≥0, ℝ)) (h : UC) (t : ℝ)
    (m : ℕ) (x a : Fin m → ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n / (Nat.factorial n : ℝ) *
    ∑ i : Fin n → Fin m,
      ∫ u in Set.pi Set.univ (fun j => Set.Ioi (a (i j))),
        fredholmIntegrand W h t m x n i u
          ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))

/-- The sum over `n` of the Fredholm terms: the series (MQR (A.1)) of `det(I - χ_a K_ext χ_a)` on
`{x_1, …, x_m} × ℝ`, the right side of MQR (3.36); the sum is `0` when the series is not summable.
-/
def mqrProbability (W : Measure C(ℝ≥0, ℝ)) (h : UC) (t : ℝ)
    (m : ℕ) (x a : Fin m → ℝ) : ℝ :=
  ∑' n, fredholmCoefficient W h t m x a n

/-- A finite-dimensional lower cylinder of height profiles. -/
def heightCylinder (m : ℕ) (x a : Fin m → ℝ) : Set UC :=
  {h | ∀ i, h.1 (x i) ≤ (a i : EReal)}

/-- Real continuous profiles: `h = f` for some continuous `f : ℝ → ℝ`. -/
def IsContinuousProfile (h : UC) : Prop :=
  ∃ f : C(ℝ, ℝ), h.1 = fun x => (f x : EReal)

/-- Events determined by the profile process up to and including time `s`. -/
@[instance_reducible] def pastEvents (s : ℝ≥0) : MeasurableSpace (ℝ≥0 → UC) :=
  ⨆ t : Set.Iic s, MeasurableSpace.comap (fun ω : ℝ≥0 → UC => ω t.1) inferInstance

/-- Canonical process law started from `h₀`, with the Markov conditional transition identity
against every event in the past sigma algebra. -/
def IsMarkovLaw (K : ℝ≥0 → Kernel UC UC) (h₀ : UC) (P : Measure (ℝ≥0 → UC)) : Prop :=
  IsProbabilityMeasure P ∧ P.map (fun ω => ω 0) = Measure.dirac h₀ ∧
    ∀ (s t : ℝ≥0) (A : Set (ℝ≥0 → UC)) (B : Set UC),
      MeasurableSet[pastEvents s] A → MeasurableSet B →
        P (A ∩ {ω | ω (s + t) ∈ B}) = ∫⁻ ω in A, K t (ω s) B ∂P

/-- Data specifying the KPZ fixed point (MQR Definition 3.12): a standard Wiener law; Markov
transition kernels on `UC` with `transition 0 = id` and Chapman–Kolmogorov; for `t > 0` and
increasing points, lower cylinders get the MQR Fredholm determinant (3.36); positive-time
transitions are carried by real continuous profiles; the Brownian, scattering and Fredholm integrals
are integrable and the series summable; the kernels are Feller; each initial profile has a canonical
Markov law, and that law and the kernels (among those carried by continuous profiles) are unique. -/
structure KPZFixedPoint where
  /-- Standard Wiener law on continuous paths; scattering uses the diffusion-two rescaling. -/
  wiener : Measure C(ℝ≥0, ℝ)
  brownian : IsBrownianReal (fun s (ω : C(ℝ≥0, ℝ)) => ω s) wiener
  /-- Borel measurable transition kernels on the local hypograph state space. -/
  transition : ℝ≥0 → Kernel UC UC
  probability : ∀ t, IsMarkovKernel (transition t)
  initial : transition 0 = Kernel.id
  chapmanKolmogorov : ∀ s t, transition (s + t) = (transition t).comp (transition s)
  /-- Evaluation is Borel measurable, so the lower cylinders are events. -/
  measurable_eval : ∀ x : ℝ, Measurable (fun h : UC => h.1 x)
  /-- Finiteness of the Brownian expectations and kernel integrals, MQR Appendix A. -/
  integrable_hitting : ∀ (h : UC) (t : ℝ), 0 < t → ∀ x v u : ℝ,
    Integrable (brownianHittingIntegrand h.1 t x v u) wiener ∧
      Integrable (brownianHittingIntegrand (fun r => h.1 (-r)) t x v u) wiener
  integrable_scattering : ∀ (h : UC) (t : ℝ), 0 < t → ∀ x y u v : ℝ,
    Integrable (scatteringIntegrand wiener h t x y u v)
  integrable_fredholm : ∀ (h : UC) (t : ℝ), 0 < t →
    ∀ (m : ℕ) (x a : Fin m → ℝ), StrictMono x → ∀ (n : ℕ) (i : Fin n → Fin m),
      IntegrableOn (fredholmIntegrand wiener h t m x n i)
        (Set.pi Set.univ (fun j => Set.Ioi (a (i j))))
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
  /-- The Fredholm series converges for every ordered finite set of spatial points. -/
  summable : ∀ (h : UC) (t : ℝ≥0), 0 < t →
    ∀ (m : ℕ) (x a : Fin m → ℝ), StrictMono x →
      Summable (fredholmCoefficient wiener h t m x a)
  formula : ∀ (h : UC) (t : ℝ≥0), 0 < t →
    ∀ (m : ℕ) (x a : Fin m → ℝ), StrictMono x →
      (transition t h (heightCylinder m x a)).toReal = mqrProbability wiener h t m x a
  continuous_profiles : ∀ (h : UC) (t : ℝ≥0), 0 < t →
    ∀ᵐ g ∂transition t h, IsContinuousProfile g
  /-- Feller continuity, as stated in MQR, Definition 3.12. -/
  feller : ∀ (t : ℝ≥0) (f : UC →ᵇ ℝ), Continuous (fun h => ∫ g, f g ∂transition t h)
  /-- The canonical laws for all initial profiles, including time zero. -/
  law : UC → Measure (ℝ≥0 → UC)
  markov : ∀ h₀, IsMarkovLaw transition h₀ (law h₀)
  unique_law : ∀ (h₀ : UC) (P : Measure (ℝ≥0 → UC)),
    IsMarkovLaw transition h₀ P → P = law h₀
  /-- The cylindrical formula uniquely determines its extension to all Borel events. -/
  unique_transition : ∀ K : ℝ≥0 → Kernel UC UC,
    (∀ t, IsMarkovKernel (K t)) → K 0 = Kernel.id →
    (∀ (h : UC) (t : ℝ≥0), 0 < t → ∀ᵐ g ∂K t h, IsContinuousProfile g) →
    (∀ (h : UC) (t : ℝ≥0), 0 < t →
      ∀ (m : ℕ) (x a : Fin m → ℝ), StrictMono x →
        (K t h (heightCylinder m x a)).toReal = mqrProbability wiener h t m x a) →
    K = transition

/-- **The KPZ fixed point.** Construct the `UC`-valued Markov process whose transitions are the
Matetski–Quastel–Remenik Fredholm determinants built from Brownian scattering operators.
`UC` has upper semicontinuous profiles `ℝ → [-∞, ∞)`, a real linear upper bound, excludes the
identically `-∞` profile, and carries the local hypograph topology in the exponential height
coordinate, with the common linear bound on converging sequences required in MQR §3.1.
The construction supplies its Wiener law rather than assuming a missing prerequisite.
For each initial profile, `law` is the canonical process law, with initial state at time zero
and the transition formula at every positive time. Ordered, distinct spatial points give every
finite lower cylinder after sorting and consolidating repetitions. Integrability and summability
ensure that the displayed integrals and Fredholm series converge. Positive-time transitions
are supported on real continuous profiles (MQR §3.4); this source-backed condition is
included in the uniqueness characterization. Uniqueness and the Feller property are included
as stated in the source definition.

Source: K. Matetski, J. Quastel and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021),
115–203, Definition 3.12; §§3.1, 3.3 and 4.1 for the topology and scattering kernels. -/
def_wanted kpzFixedPoint : KPZFixedPoint

end

end MathlibExt.Probability.KPZFixedPointWanted
