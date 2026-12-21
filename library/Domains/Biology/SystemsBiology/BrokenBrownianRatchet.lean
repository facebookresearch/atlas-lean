/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Measure.Prod
public import MathlibExt.Probability.Process.PoissonRandomMeasure

/-!
# Broken Brownian ratchets for protein translocation

Both models use the same reflected motion between jumps. Model I remembers all molecules
that have not dissociated, whereas Model II samples a fresh downward jump on dissociation.
The graphical constructions below specify the paths almost surely, not just at each fixed time.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Biology.BrokenBrownianRatchet

/-- **Reflection between changes of the active molecule.** The position `X` starts at `x₀ ≥ 0`
and the lower boundary `R` at zero. The strictly increasing times `T` start at zero, tend to
infinity and list actual changes of `R` after time zero. On each interval `R` is constant up to
but not including the next change. With `r = R (T n)`, the gap is the absolute value of its
initial value plus the driving path `B n` run from time zero. The formula for `X` includes
both endpoints: the old segment supplies the starting position for the new one.

Source: [A. Depperschmidt, N. Ketterer and P. Pfaffelhuber, *Realistic extensions of a Brownian
ratchet for protein translocation* (Definitions 2.1 and 2.5, (2.3), (2.6), and Remark 2.2,
pp. 4–5, 7–8)][depperschmidt2011ratchet]. -/
def ReflectedSegments (x₀ : ℝ) (X R : ℝ≥0 → ℝ) (B : ℕ → ℝ≥0 → ℝ) (T : ℕ → ℝ≥0) : Prop :=
  0 ≤ x₀ ∧ X 0 = x₀ ∧ R 0 = 0 ∧ T 0 = 0 ∧ StrictMono T ∧ Tendsto T atTop atTop ∧
    ∀ n, R (T (n + 1)) ≠ R (T n) ∧
      (∀ t ∈ Ico (T n) (T (n + 1)), R t = R (T n)) ∧
      ∀ t ∈ Icc (T n) (T (n + 1)), X t = R (T n) + |B n (t - T n) + X (T n) - R (T n)|

theorem reflectedSegments_iff {x₀ : ℝ} {X R : ℝ≥0 → ℝ} {B : ℕ → ℝ≥0 → ℝ} {T : ℕ → ℝ≥0} :
    ReflectedSegments x₀ X R B T ↔
      0 ≤ x₀ ∧ X 0 = x₀ ∧ R 0 = 0 ∧ T 0 = 0 ∧ StrictMono T ∧ Tendsto T atTop atTop ∧
        ∀ n, R (T (n + 1)) ≠ R (T n) ∧
          (∀ t ∈ Ico (T n) (T (n + 1)), R t = R (T n)) ∧
          ∀ t ∈ Icc (T n) (T (n + 1)), X t = R (T n) + |B n (t - T n) + X (T n) - R (T n)| :=
  Iff.rfl

/-- **Bound sites in Model I.** Start with a molecule at zero with lifetime `z₀`. A marked
point `(s,y,z)` binds at time `s ≥ 0` if `y ≤ X s`, and stays until, but not including, `s + z`.
At dissociation rate `δ = 0` no molecule leaves and the lifetime marks are ignored. In
particular, a site can remain bound while another site is the reflection boundary.

Source: [A. Depperschmidt, N. Ketterer and P. Pfaffelhuber, *Realistic extensions of a Brownian
ratchet for protein translocation* (§2, Definition 2.1 and Remark 2.2,
pp. 4–5)][depperschmidt2011ratchet]. -/
def boundSites (δ z₀ : ℝ) (N : Measure (ℝ × ℝ × ℝ)) (X : ℝ≥0 → ℝ) (t : ℝ≥0) : Set ℝ :=
  {y | (y = 0 ∧ (δ = 0 ∨ (t : ℝ) < z₀)) ∨
    ∃ (s : ℝ≥0) (z : ℝ), 0 < N {((s : ℝ), y, z)} ∧ s ≤ t ∧ y ≤ X s ∧
      (δ = 0 ∨ (t : ℝ) < (s : ℝ) + z)}

theorem mem_boundSites_iff {δ z₀ y : ℝ} {N : Measure (ℝ × ℝ × ℝ)} {X : ℝ≥0 → ℝ} {t : ℝ≥0} :
    y ∈ boundSites δ z₀ N X t ↔ (y = 0 ∧ (δ = 0 ∨ (t : ℝ) < z₀)) ∨
      ∃ (s : ℝ≥0) (z : ℝ), 0 < N {((s : ℝ), y, z)} ∧ s ≤ t ∧ y ≤ X s ∧
        (δ = 0 ∨ (t : ℝ) < (s : ℝ) + z) :=
  Iff.rfl

/-- **Next boundary in Model II.** For consecutive change times `u < v`, no Poisson point
falls in the open gap strictly between those times. Either a new point in the gap becomes the
boundary at `v`, before the dissociation clock `z` rings, or the clock rings at `v` and the
boundary drops by `e`. The ordering `u < v` comes from `ReflectedSegments`. In (2.4) we
count only fresh arrivals strictly above the old boundary: the active point at `u` cannot
trigger its own replacement. When `δ = 0` only the first alternative is available, with no
time limit.

Source: [A. Depperschmidt, N. Ketterer and P. Pfaffelhuber, *Realistic extensions of a Brownian
ratchet for protein translocation* (Definition 2.5, (2.4)–(2.5),
p. 7)][depperschmidt2011ratchet]. -/
def EquilibriumJump (δ z e : ℝ) (N : Measure (ℝ × ℝ)) (X R : ℝ≥0 → ℝ) (u v : ℝ≥0) : Prop :=
  (∀ s ∈ Ioo u v, ∀ y ∈ Ioo (R u) (X s), N {((s : ℝ), y)} = 0) ∧
    (((δ = 0 ∨ (v : ℝ) < (u : ℝ) + z) ∧ R v ∈ Ioo (R u) (X v) ∧ 0 < N {((v : ℝ), R v)}) ∨
      (0 < δ ∧ (v : ℝ) = (u : ℝ) + z ∧ R v = R u - e))

theorem equilibriumJump_iff {δ z e : ℝ} {N : Measure (ℝ × ℝ)} {X R : ℝ≥0 → ℝ} {u v : ℝ≥0} :
    EquilibriumJump δ z e N X R u v ↔
      (∀ s ∈ Ioo u v, ∀ y ∈ Ioo (R u) (X s), N {((s : ℝ), y)} = 0) ∧
        (((δ = 0 ∨ (v : ℝ) < (u : ℝ) + z) ∧ R v ∈ Ioo (R u) (X v) ∧ 0 < N {((v : ℝ), R v)}) ∨
          (0 < δ ∧ (v : ℝ) = (u : ℝ) + z ∧ R v = R u - e)) :=
  Iff.rfl

variable {Ω : Type*} [_mΩ : MeasurableSpace Ω]

/-- **Broken Brownian ratchet, Model I.** Under the probability measure `P`, the position `X`
and boundary `R` have almost surely measurable coordinates. For binding rate `γ > 0` and
dissociation rate `δ ≥ 0`, the proposed binding points have Poisson intensity `γ` per unit
time and length on the nonnegative time half-plane, with independent rate-`δ` exponential
lifetime marks. The initial point at `(0,0)` is supplied separately with an independent mark
of the same law. For `δ = 0` the unused marks are zero. Independent standard Brownian motions,
independent also of all the points and marks, drive `ReflectedSegments` from position `x₀ ≥ 0`.
At all times `R` is the greatest site still bound, with binding determined by `boundSites`.
The body is exposed so proofs can extract the marked process and the pathwise maximum rule.

Source: [A. Depperschmidt, N. Ketterer and P. Pfaffelhuber, *Realistic extensions of a Brownian
ratchet for protein translocation* (§2, Definition 2.1, (2.1)–(2.3), and Remark 2.2,
pp. 4–5)][depperschmidt2011ratchet]. -/
@[expose] def IsModelI (γ δ x₀ : ℝ) (X R : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] : Prop :=
  let life := if 0 < δ then expMeasure δ else Measure.dirac (0 : ℝ)
  letI _hLife : IsProbabilityMeasure life := by
    unfold life
    split
    · exact isProbabilityMeasure_expMeasure ‹0 < δ›
    · infer_instance
  0 < γ ∧ 0 ≤ δ ∧ (∀ t, AEMeasurable (X t) P ∧ AEMeasurable (R t) P) ∧
    ∃ (N : Ω → Measure (ℝ × ℝ × ℝ)) (Z : Ω → ℝ) (B : ℕ → ℝ≥0 → Ω → ℝ),
      (IsPoissonRandomMeasure.{_, _, 0}
        (γ.toNNReal • (volume.restrict (Ici (0 : ℝ))).prod ((volume : Measure ℝ).prod life))
        P).val N ∧
      HasLaw Z life P ∧ IndepFun N Z P ∧
      (∀ n, IsBrownianReal (B n) P) ∧ iIndepFun (fun n ω t ↦ B n t ω) P ∧
      IndepFun (fun ω n t ↦ B n t ω) (fun ω ↦ (N ω, Z ω)) P ∧
      ∀ᵐ ω ∂P, (∃ T, ReflectedSegments x₀ (X · ω) (R · ω) (fun n t ↦ B n t ω) T) ∧
        ∀ t, IsGreatest (boundSites δ (Z ω) (N ω) (X · ω) t) (R t ω)

/-- **Broken Brownian ratchet, Model II.** Under the probability measure `P`, `X` and `R` have
almost surely measurable coordinates. For `γ > 0` and `δ ≥ 0`, start at `(x₀,0)` with `x₀ ≥ 0`.
Use mutually independent inputs: Poisson arrivals with intensity `γ` per unit time and length
on the nonnegative time half-plane, a sequence of independent standard Brownian motions and a
sequence of independent pairs of dissociation times and drop sizes. Within each pair the laws
are independent exponentials of rates `δ` and `γ / δ` when `δ > 0`; when `δ = 0` both are unused
and set to zero. The position follows `ReflectedSegments`, and `EquilibriumJump` determines
each change of boundary using the next pair and the arrivals. The initial boundary is supplied
separately from the arrivals.
The body is exposed so proofs can extract the jump times and their paired clocks and drops.

Source: [A. Depperschmidt, N. Ketterer and P. Pfaffelhuber, *Realistic extensions of a Brownian
ratchet for protein translocation* (Remark 2.4 and Definition 2.5, (2.4)–(2.6),
pp. 6–8)][depperschmidt2011ratchet]. -/
@[expose] def IsModelII (γ δ x₀ : ℝ) (X R : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] : Prop :=
  0 < γ ∧ 0 ≤ δ ∧ (∀ t, AEMeasurable (X t) P ∧ AEMeasurable (R t) P) ∧
    ∃ (N : Ω → Measure (ℝ × ℝ)) (H : ℕ → Ω → ℝ × ℝ) (B : ℕ → ℝ≥0 → Ω → ℝ),
      (IsPoissonRandomMeasure.{_, _, 0}
        (γ.toNNReal • (volume.restrict (Ici (0 : ℝ))).prod volume) P).val N ∧
      (∀ n, HasLaw (H n) (if 0 < δ then (expMeasure δ).prod (expMeasure (γ / δ))
        else Measure.dirac (0, 0)) P) ∧
      iIndepFun H P ∧ IndepFun N (fun ω n ↦ H n ω) P ∧
      (∀ n, IsBrownianReal (B n) P) ∧ iIndepFun (fun n ω t ↦ B n t ω) P ∧
      IndepFun (fun ω n t ↦ B n t ω) (fun ω ↦ (N ω, fun n ↦ H n ω)) P ∧
      ∀ᵐ ω ∂P, ∃ T, ReflectedSegments x₀ (X · ω) (R · ω) (fun n t ↦ B n t ω) T ∧
        ∀ n, EquilibriumJump δ (H n ω).1 (H n ω).2 (N ω) (X · ω) (R · ω) (T n) (T (n + 1))

end Biology.BrokenBrownianRatchet
