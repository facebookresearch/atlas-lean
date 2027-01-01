/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Flow.MassCoordinates
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Tactic.FieldSimp

/-!
# Squared Bessel masses, Jacobi frequencies and the primitive Eve

The white noise is represented by its cumulative rectangles (`W t a` for `[0,a] × [0,t]`).
The stochastic equation is expressed using left-endpoint sums converging in probability.
This distinguishes a common driving noise from a collection of one-point diffusion laws.
All time changes are taken on the positive-mass component of the origin.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace JacobiFlow

/-- At frequency `v` the Jacobi drift with real dimensions `d,e` is `d(1-v)-ev`.
Sources: Aïdékon, Hu and Shi, *The stochastic Jacobi flow*, arXiv:2306.12716v1, (1.1). -/
def drift (d e v : ℝ) : ℝ := d * (1 - v) - e * v

/-- For positive total mass `z`, the quotient-rule drift of a mass `a` of dimension `d`
inside a mass of dimension `d+e` is the Jacobi drift divided by the clock denominator `z`.
The two second-order terms cancel, since the mass and its covariation with the total have
respective bracket densities `4z` (total with itself) and `4a` (part with total).
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, proof of Theorem 4.6 after (4.15). -/
theorem ratio_drift {z : ℝ} (hz : 0 < z) (a d e : ℝ) :
    d / z - a * (d + e) / z ^ 2 + a * (4 * z) / z ^ 3 - 4 * a / z ^ 2 = drift d e (a / z) / z := by
  unfold drift
  field_simp [hz.ne']
  ring

/-- With total mass `z > 0`, and ordered nested masses `a ≤ b`, projecting their common white
noise off the total and dividing by `z` gives the frequency covariance `u(1-v)`, where
`u = a/z`, `v = b/z`. This is the algebraic identity before the factor four from the SDE.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Definition 4.1 and (4.14); derived here. -/
theorem ratio_covariance {z a b : ℝ} (hz : 0 < z) (hab : a ≤ b) :
    (min a b - a / z * b - b / z * a + a / z * (b / z) * z) / z = a / z * (1 - b / z) := by
  rw [min_eq_left hab]
  field_simp [hz.ne']
  ring

/-- Complementing the frequency exchanges the two dimensions and negates the drift for all
real `d,e,v`.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, (1.1) and proof of Proposition 5.10. -/
theorem drift_complement (d e v : ℝ) : drift e d (1 - v) = -drift d e v := by unfold drift; ring

/-- The inverse clock at `t` is the infimum of all `x` with clock value `t` and strictly
positive mass between zero and `x`. If `f` is continuous on that positive-mass component
and `t` is in its clock image, this set consists of a unique `x`. The real infimum of the
empty set is zero.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Definitions 3.1 and 3.3. -/
noncomputable def inverseClock (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf {x | (∀ y ∈ uIcc 0 x, 0 < f y) ∧ MassCoordinates.clock f 0 x = t}

/-- The inverse clock recovers `x` from its clock value on any mass profile continuous on the
positive-mass component containing zero, when the mass is positive between zero and `x`.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Definition 3.1; derived here. -/
theorem inverseClock_clock {f : ℝ → ℝ}
    (hf : ContinuousOn f {z | ∀ y ∈ uIcc 0 z, 0 < f y}) {x : ℝ}
    (hx : ∀ y ∈ uIcc 0 x, 0 < f y) : inverseClock f (MassCoordinates.clock f 0 x) = x := by
  unfold inverseClock
  suffices {z | (∀ y ∈ uIcc 0 z, 0 < f y) ∧ MassCoordinates.clock f 0 z =
      MassCoordinates.clock f 0 x} = {x} by rw [this, csInf_singleton]
  ext z
  constructor
  · rintro ⟨hz, he⟩
    let I := uIcc 0 z ∪ uIcc 0 x
    have h0z : (0 : ℝ) ∈ uIcc 0 z := left_mem_uIcc
    have h0x : (0 : ℝ) ∈ uIcc 0 x := left_mem_uIcc
    have hi : OrdConnected I := ordConnected_of_uIcc_subset_left (x := 0) fun y hy ↦ by
      rcases hy with hy | hy
      · exact (uIcc_subset_uIcc_left hy).trans subset_union_left
      · exact (uIcc_subset_uIcc_left hy).trans subset_union_right
    have hpos (y : ℝ) (hy : y ∈ I) : 0 < f y := hy.elim (hz y) (hx y)
    have h0 : 0 ∈ I := Or.inl h0z
    have hm := MassCoordinates.strictMonoOn_clock hi h0
      (hf.mono (fun y hy u hu ↦ hpos u (hi.uIcc_subset h0 hy hu))) hpos
    exact hm.injOn (Or.inl right_mem_uIcc) (Or.inr right_mem_uIcc) he
  · rintro rfl
    exact ⟨hx, rfl⟩

/-- A squared Bessel line is followed until its first meeting with the total profile `f`;
from then on it equals `f`. The formula is used for `0 ≤ r ≤ x` and `a ∈ [0,f(r)]`.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Definition 4.4. -/
noncomputable def followTotal (S : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ) (r x a : ℝ) : ℝ := by
  classical
  exact if ∃ y ∈ Icc r x, S r y a = f y then f x else S r x a

/-- If the line meets the total mass at `y ∈ [r,x]`, and `f(x)>0`, the transformed
frequency at `x` is one. The starting label in mass coordinates is `v f(r)`.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Definition 4.4 and (4.11); derived here. -/
theorem transform_eq_one_of_meeting {S : ℝ → ℝ → ℝ → ℝ} {f q : ℝ → ℝ} {s t v y : ℝ}
    (hy : y ∈ Icc (q s) (q t)) (hm : S (q s) y (v * f (q s)) = f y) (hp : 0 < f (q t)) :
    MassCoordinates.transform (followTotal S f) f q s t v = 1 := by
  apply (MassCoordinates.transform_eq_one_iff hp).2
  exact ite_eq_left ⟨y, hy, hm⟩

/-- The primitive Eve at `r` is the infimum in the complete interval `[0,1]` of labels
whose line attains one at some strictly earlier level `x < r`. Equivalently take the real
infimum after adjoining one, so an empty hitting set has threshold one.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Lemma 5.2, (5.4). -/
noncomputable def eve (Y : ℝ → ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  sInf (insert 1 {v : ℝ | v ∈ Icc 0 1 ∧ ∃ x < r, Y r x v = 1})

/-- Every label `v ∈ [0,1]` whose line reached one at some `x < r` bounds the Eve from above.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Lemma 5.2; derived here. -/
theorem eve_le_of_hit {Y : ℝ → ℝ → ℝ → ℝ} {r x v : ℝ} (hv : v ∈ Icc 0 1)
    (hx : x < r) (hh : Y r x v = 1) : eve Y r ≤ v := by
  apply csInf_le (s := insert 1 {w : ℝ | w ∈ Icc 0 1 ∧ ∃ t < r, Y r t w = 1})
  · refine ⟨0, fun w hw ↦ ?_⟩
    rcases hw with rfl | hw
    · exact zero_le_one
    · exact hw.1.1
  · exact Or.inr ⟨hv, x, hx, hh⟩

/-- For a two-sided Brownian path `B` with signed zero local time `L`, the perturbed reflecting
path of parameter `μ > 0` is `|B(t)| - μ L(t)`. The formula itself accepts any real `μ`.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, (1.2). -/
noncomputable def perturbedPath (μ : ℝ) (B L : ℝ → ℝ) (t : ℝ) : ℝ := |B t| - μ * L t

/-- The local-time flow of a path stopped at `T`, given its occupation density `L(t,x)`,
reads `L` at the first time the local time at `r` exceeds `a`, or uses `L(T,x)` if the set
is empty (in particular at `a = L(T,r)`). The bounded-time search includes the negative past.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, §3.2, Remark 4.8. -/
noncomputable def stoppedLocalFlow (L : ℝ → ℝ → ℝ) (T r x a : ℝ) : ℝ := by
  classical
  exact if ∃ t ≤ T, a < L t r then L (sInf {t | t ≤ T ∧ a < L t r}) x else L T x

/-- The two-sided normalized local-time flow at mass `b > 0`: stop when local time at zero
first exceeds `b`, put `f(x)=L(T,x)`, and transform the stopped local-time flow by `f` and
its inverse clock. The formula uses real infima and is intended for paths attaining the level.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Remark 4.8 and (4.11). -/
noncomputable def localJacobiFlow (b : ℝ) (L : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  let T := sInf {t | b < L t 0}
  MassCoordinates.transform (stoppedLocalFlow L T) (L T) (inverseClock (L T))

/-- Jacobi labels lie in `[0,1]`, while squared Bessel mass labels lie in `[0,∞)`.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Definitions 2.2 and 4.2. -/
def labels (bridge : Bool) : Set ℝ := if bridge then Icc 0 1 else Ici 0

/-- For two cumulative labels `a,b`, the unit-time covariance is `min(a,b)` for the white
noise and `min(a,b)-ab` for its projection on unit-interval labels. Outside the respective
label domains these are just real formulas.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Definition 4.1. -/
noncomputable def covKernel (bridge : Bool) (a b : ℝ) : ℝ := min a b - if bridge then a * b else 0

/-- A cumulative Gaussian driver on nonnegative times has continuous sample paths on its
rectangle domain. Each finite linear combination is centered normal with variance given by
`min(s,t) K(a,b)`, with `K=min(a,b)` on nonnegative labels for white noise, and
`K=min(a,b)-ab` on unit labels for projected noise. Only these rectangles drive the SDEs.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Definition 4.1, (4.1)–(4.2). -/
def IsDriver {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (bridge : Bool)
    (W : ℝ → ℝ → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 ω) (Ici 0 ×ˢ labels bridge)) ∧
  ∀ (n : ℕ) (t a c : Fin n → ℝ), (∀ i, 0 ≤ t i) → (∀ i, a i ∈ labels bridge) →
    HasLaw (fun ω ↦ ∑ i, c i * W (t i) (a i) ω)
      (gaussianReal 0
        (∑ i, ∑ j, c i * c j * min (t i) (t j) * covKernel bridge (a i) (a j)).toNNReal) P

/-- The `i`th point of the uniform mesh of `n+1` subintervals from `s` to `t` is
`s + (t-s)i/(n+1)`; indices above `n+1` extrapolate the same formula.
Sources: Riemann-sum formulation here of the stochastic integral in Aïdékon, Hu and Shi,
arXiv:2306.12716v1, (2.5) and (4.3). -/
noncomputable def grid (s t : ℝ) (n i : ℕ) : ℝ := s + (t - s) * i / (n + 1 : ℕ)

/-- A line is at a killing boundary if its height is one in the Jacobi case, or is zero when
the killed convention is selected. There is no upper killing for a squared Bessel mass.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Definitions 2.2–2.3 and Theorem 4.6, fn. 5. -/
def atBoundary (bridge killed : Bool) (y : ℝ) : Prop :=
  (bridge = true ∧ y = 1) ∨ (killed = true ∧ y = 0)

/-- On `n+1` uniform subintervals of `[s,t]`, sum twice the driver increment below the
left-endpoint height and the corresponding drift times the mesh width. A summand vanishes
if a killing boundary has already been reached. For the BESQ equation the drift is `d`,
and for Jacobi it is `d(1-x)-ex`. This sum alone makes no stochastic convergence assertion.
Sources: Left-endpoint sums for Aïdékon, Hu and Shi, arXiv:2306.12716v1, (2.5) and (4.3). -/
noncomputable def stepSum {Ω : Type*} (bridge killed : Bool) (d e s t : ℝ)
    (W : ℝ → ℝ → Ω → ℝ) (X : ℝ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := by
  classical
  exact ∑ i ∈ Finset.range (n + 1),
    let l := grid s t n i
    let r := grid s t n (i + 1)
    let x := X l ω
    if ∃ u ∈ Icc s l, atBoundary bridge killed (X u ω) then 0 else
      2 * (W r x ω - W l x ω) + (r - l) * (if bridge then drift d e x else d)

/-- A line of the common-noise equation starts at `v` at time `s`, is continuous from `s`
onward, stays in the allowed label interval, and remains fixed on reaching a killing boundary.
For each `t ≥ s`, sums of twice the noise increment below the left-endpoint height plus the
left-endpoint drift converge in probability to `X(t)-v`. The drift is `d` for BESQ and
`d(1-X)-eX` for Jacobi. Upper killing is only for Jacobi; zero killing is optional for both.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, (2.5), (4.3), Theorem 4.6, footnote 5. -/
def IsLine {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (bridge killed : Bool) (d e s v : ℝ)
    (W : ℝ → ℝ → Ω → ℝ) (X : ℝ → Ω → ℝ) : Prop :=
  (∀ t ≥ s, AEMeasurable (X t) P) ∧
  (∀ᵐ ω ∂P, X s ω = v ∧ ContinuousOn (fun t ↦ X t ω) (Ici s) ∧
    (∀ t ≥ s, X t ω ∈ labels bridge) ∧ ∀ u ≥ s, atBoundary bridge killed (X u ω) →
      ∀ t ≥ u, X t ω = X u ω) ∧
  ∀ t ≥ s, TendstoInMeasure P (stepSum bridge killed d e s t W X) atTop (fun ω ↦ X t ω - v)

/-- Strong dependence from `s` to `t`: `X(t)` is almost surely a measurable function of the
noise increments over `[s,r]`, `s ≤ r ≤ t`, at every allowed label (unit labels for a bridge,
nonnegative labels otherwise).
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, footnote 4 and Theorem 4.6. -/
def StrongFrom {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (bridge : Bool) (s : ℝ)
    (W : ℝ → ℝ → Ω → ℝ) (X : ℝ → Ω → ℝ) : Prop :=
  ∀ t ≥ s, ∃ F : ((Icc s t × labels bridge) → ℝ) → ℝ, Measurable F ∧
    X t =ᵐ[P] fun ω ↦ F fun p ↦ W p.1 p.2 ω - W s p.2 ω

/-- On nonnegative times, each deterministic starting pair gives a strong solution with the
same driver. On one full event the diagonal is the identity, label maps are càdlàg (for Jacobi
only on `[0,1)`), strict initial ordering in either direction forbids later crossing, and a
Jacobi line that has reached one stays at one. Non-killed dimensions are positive, killed
dimensions less than two.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Definitions 2.2–2.3 and 4.2–4.3; for Jacobi
flows, both directions of the ordering and the last condition are those of Definition 5.3 in the
authors' version for the Annals of Probability. -/
def IsFlow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (bridge killed : Bool) (d e : ℝ)
    (W : ℝ → ℝ → Ω → ℝ) (Y : Ω → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (if killed then d < 2 else 0 < d) ∧
  (∀ s ≥ 0, ∀ v ∈ labels bridge,
    IsLine P bridge killed d e s v W (fun t ω ↦ Y ω s t v) ∧
    StrongFrom P bridge s W (fun t ω ↦ Y ω s t v)) ∧
  ∀ᵐ ω ∂P, (∀ s ≥ 0, ∀ v ∈ labels bridge, Y ω s s v = v) ∧
    (∀ s ≥ 0, ∀ t ≥ s, IsCadlag (fun v : ↥(if bridge then Ico (0 : ℝ) 1 else Ici 0) ↦
      Y ω s t v)) ∧
    (∀ s ≥ 0, ∀ r ≥ s, ∀ t ≥ r, ∀ a ∈ labels bridge, ∀ b ∈ labels bridge,
      (b < Y ω s r a → Y ω r t b ≤ Y ω s t a) ∧
      (Y ω s r a < b → Y ω s t a ≤ Y ω r t b)) ∧
    (bridge = true → ∀ s ≥ 0, ∀ r ≥ s, ∀ t ≥ r, ∀ v ∈ Icc 0 1,
      Y ω s r v = 1 → Y ω s t v = 1)

/-- Almost surely all label maps of a common-noise flow are nondecreasing on their natural
domain, simultaneously over `0 ≤ s ≤ t`. This holds for both families, for either admissible
boundary convention, and for all dimensions appearing in the flow assumption.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Definitions 2.2 and 4.2; comparison at `s`. -/
theorem IsFlow.monotoneOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {bridge killed : Bool}
    {d e : ℝ} {W : ℝ → ℝ → Ω → ℝ} {Y : Ω → ℝ → ℝ → ℝ → ℝ}
    (h : IsFlow P bridge killed d e W Y) :
    ∀ᵐ ω ∂P, ∀ s ≥ 0, ∀ t ≥ s, MonotoneOn (Y ω s t) (labels bridge) := by
  filter_upwards [h.2.2] with ω hω
  intro s hs t ht a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  · apply (hω.2.2.1 s hs s le_rfl t ht b hb a ha).1
    rwa [hω.1 s hs b hb]

/-- Compatibility for a competing solution: at each `t ≥ s` future driver increments are
independent of the history of the line from `s` and of the driver from zero through `t`.
This permits extra adapted randomness; the candidate need not be a function of the noise.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, Theorem 4.6 (pathwise uniqueness). -/
def Compatible {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (W : ℝ → ℝ → Ω → ℝ) (X : ℝ → Ω → ℝ) : Prop :=
  ∀ t ≥ s, IndepFun (fun ω (p : Ici t × Icc (0 : ℝ) 1) ↦ W p.1 p.2 ω - W t p.2 ω)
    (fun ω ↦ ((fun u : Icc s t ↦ X u ω), (fun p : Icc 0 t × Icc (0 : ℝ) 1 ↦ W p.1 p.2 ω))) P

/-- The transformed projected driver on `[0,a] × [0,t]`, `a ∈ [0,1]`, is the probability
limit of weighted rectangle sums in original time. On consecutive inverse-clock mesh points
`l,r`, the increment is `(ΔW(a f(l)) - a ΔW(f(l))) / f(l)`. This specifies the coupling
with the original noise, not just the marginal law of a fresh driver.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, (4.5)–(4.7). -/
def IsProjectedDriver {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W M : ℝ → ℝ → Ω → ℝ) (f : Ω → ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ a ∈ Icc 0 1, TendstoInMeasure P (fun n ω ↦ ∑ i ∈ Finset.range (n + 1),
    let q := inverseClock (f ω)
    let l := q (grid 0 t n i)
    let r := q (grid 0 t n (i + 1))
    let z := f ω l
    ((W r (a * z) ω - W l (a * z) ω) - a * (W r z ω - W l z ω)) / z) atTop (M t a)

/-- The signed local time of the two-sided Brownian path at zero uses symmetric occupation
windows of radius `1/(n+1)` and oriented integration from zero to `t`. The limit is used for
Brownian paths, on which it exists; `limUnder` is total on other paths.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, (1.2) and §3.2 (occupation convention). -/
noncomputable def signedZeroTime (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  atTop.limUnder fun n : ℕ ↦ ((n : ℝ) + 1) / 2 *
    ∫ s in (0 : ℝ)..t, if |B s| < 1 / ((n : ℝ) + 1) then (1 : ℝ) else 0

/-- The local time at level `x` through time `t`, including the entire negative past, is the
limit of the time spent in `[x,x+1/(n+1)]` divided by that window's width. It is used for
perturbed reflecting paths with bicontinuous occupation densities; `limUnder` and the real
measure are total outside that domain.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, displayed definition immediately before (1.3). -/
noncomputable def occupationLocalTime (X : ℝ → ℝ) (t x : ℝ) : ℝ :=
  atTop.limUnder fun n : ℕ ↦ ((n : ℝ) + 1) *
    volume.real {s : ℝ | s ≤ t ∧ X s ∈ Icc x (x + 1 / ((n : ℝ) + 1))}

/-- For a Brownian path, positive perturbation `μ` and positive initial mass `b`, take the
local-time flow of `|B|-μL`, stopped at inverse local time `b` at zero, and normalize it.
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, (1.2), Corollary 4.7 and Remark 4.8. -/
noncomputable def fromBrownian (μ b : ℝ) (B : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  localJacobiFlow b (occupationLocalTime (perturbedPath μ B (signedZeroTime B)))

/-- The one-point Jacobi martingale problem, without artificial killing: continuous unit-valued
paths and, for `g(y)=y,y²`, zero mean compensated increments against every event in the natural
past. The generator is `drift d e · g' + 2y(1-y)g''`. Time starts at zero; the initial law is
not prescribed. This is used for the two Eve halves (upper parameter two or zero).
Sources: Aïdékon, Hu and Shi, arXiv:2306.12716v1, (1.1) and Proposition 5.10. -/
def IsJacobiProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (d e : ℝ)
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t, Measurable (X t)) ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧ ∀ t, X t ω ∈ Icc 0 1) ∧
  ∀ (s t : ℝ≥0), s ≤ t → ∀ A : Set Ω,
    MeasurableSet[⨆ u : Iic s, MeasurableSpace.comap (X u) inferInstance] A →
    (∫ ω in A, X t ω - X s ω - ∫ r in (s : ℝ)..(t : ℝ), drift d e (X r.toNNReal ω) ∂volume ∂P) = 0 ∧
    (∫ ω in A, X t ω ^ 2 - X s ω ^ 2 - ∫ r in (s : ℝ)..(t : ℝ),
      2 * X r.toNNReal ω * drift d e (X r.toNNReal ω) +
        4 * X r.toNNReal ω * (1 - X r.toNNReal ω) ∂volume ∂P) = 0

end JacobiFlow
