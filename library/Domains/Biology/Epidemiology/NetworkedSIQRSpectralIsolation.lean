/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Matrix.Block

/-!
# The networked SIQR model with isolation controls and its infected subsystem

A network of regions `ι` carries susceptible, asymptomatic infected, symptomatic infected and
isolated population proportions `s_i`, `x^a_i`, `x^s_i`, `k_i`. With a nonnegative infection-flow
matrix `A`, time-varying transmission rates `β^a(t)`, `β^s(t)`, symptom-onset rate `ε`, recovery
rates `r^a`, `r^s`, `r^q` and time-varying isolation rates `q^a_i(t)`, `q^s_i(t)`, the model is

`s_i' = -s_i ∑_j a_ij (β^a x^a_j + β^s x^s_j)`, `x^a_i' = -s_i' - (ε + r^a + q^a_i) x^a_i`,
`x^s_i' = ε x^a_i - (r^s + q^s_i) x^s_i`, `k_i' = q^a_i x^a_i + q^s_i x^s_i - r^q k_i`.

The infected state `y = (x^a, x^s)` on `ι ⊕ ι` then solves the linear time-varying system
`y' = M(s, q | β) y` with the infected-subsystem matrix `M` of `infectedMatrix`.

## Main results

* `IsSolution`: the model, as continuity on `[0, ∞)` together with a right derivative at every
  `t ≥ 0`, so that the isolation rates and the transmission rates may jump.
* `infectedMatrix`: the `2n × 2n` matrix
  `M(σ, q | β) = [[β^a diag(σ) A - (ε + r^a) I - diag(q^a), β^s diag(σ) A],
  [ε I, -(r^s I + diag(q^s))]]`.
* `infectedMatrix_mulVec`: `M(σ, q | β)` applied to a stacked infected state gives the
  right-hand sides of the two infected equations with `s = σ`.
* `IsSolution.hasDerivWithinAt_infected`: along a solution, the stacked infected state has the
  right derivative `M(s(t), q(t) | β(t))` applied to it.
* `infectedMatrix_offDiag_nonneg`: `M(σ, q | β)` is Metzler for nonnegative data.
* `infectedMatrix_le`: `M(σ, q | β)` is entrywise nondecreasing in `σ`.

## References

* M. Talaei, A. Olshevsky, L. F. White and I. Ch. Paschalidis, "Network Epidemic Control via
  Model Predictive Control", IEEE Control Systems Letters 10 (2026), 1597–1602. Extended version:
  arXiv:2604.13357, Section II-A, Eqs. (1a)–(1d), and Section II-B, Eq. (2) with its structural
  properties; locators refer to the extended version.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace Domains.Biology.Epidemiology.NetworkedSIQRSpectralIsolation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Networked SIQR model with isolation controls.** On regions `ι` with infection-flow matrix
`A`, `s t i`, `xa t i`, `xs t i` and `k t i` are the susceptible, asymptomatic infected,
symptomatic infected and isolated proportions of region `i` at time `t`. With transmission rates
`βa t`, `βs t`, symptom-onset rate `ε`, recovery rates `ra`, `rs`, `rq` and isolation rates
`qa t i`, `qs t i`, the quadruple solves on `[0, ∞)`
`s_i' = -s_i ∑_j a_ij (βa xa_j + βs xs_j)`, `xa_i' = -s_i' - (ε + ra + qa_i) xa_i`,
`xs_i' = ε xa_i - (rs + qs_i) xs_i` and `k_i' = qa_i xa_i + qs_i xs_i - rq k_i`.

The four proportions are continuous on `[0, ∞)` and each equation holds as a right derivative
at every `t ≥ 0`: a continuous function whose right derivative is prescribed on `[0, ∞)` is
determined by its value at `0`, and right derivatives let the isolation rates and the
transmission rates jump, as a control that is constant on each sampling interval does. A
two-sided derivative at a time where a rate jumps would force the two one-sided limits of the
right-hand side to agree, which rules such a control out.

Source: M. Talaei, A. Olshevsky, L. F. White and I. Ch. Paschalidis, "Network Epidemic Control
via Model Predictive Control", IEEE Control Systems Letters 10 (2026), 1597–1602; extended
version arXiv:2604.13357, Section II-A, Eqs. (1a)–(1d), with the piecewise-constant controls of
Section II-B, Assumption 1. -/
structure IsSolution (A : Matrix ι ι ℝ) (ε ra rs rq : ℝ) (βa βs : ℝ → ℝ)
    (qa qs s xa xs k : ℝ → ι → ℝ) : Prop where
  /-- The susceptible proportions are continuous on `[0, ∞)`. -/
  continuousOn_s : ContinuousOn s (Set.Ici 0)
  /-- The asymptomatic proportions are continuous on `[0, ∞)`. -/
  continuousOn_xa : ContinuousOn xa (Set.Ici 0)
  /-- The symptomatic proportions are continuous on `[0, ∞)`. -/
  continuousOn_xs : ContinuousOn xs (Set.Ici 0)
  /-- The isolated proportions are continuous on `[0, ∞)`. -/
  continuousOn_k : ContinuousOn k (Set.Ici 0)
  /-- Susceptibles are infected at rate `s_i ∑_j a_ij (βa xa_j + βs xs_j)`. -/
  hasDerivWithinAt_s : ∀ t, 0 ≤ t →
    HasDerivWithinAt s (fun i => -(s t i * (A *ᵥ (βa t • xa t + βs t • xs t)) i)) (Set.Ici t) t
  /-- New infections enter the asymptomatic class, which loses `(ε + ra + qa_i) xa_i` to symptom
  onset, recovery and isolation. -/
  hasDerivWithinAt_xa : ∀ t, 0 ≤ t →
    HasDerivWithinAt xa (fun i => s t i * (A *ᵥ (βa t • xa t + βs t • xs t)) i -
      (ε + ra + qa t i) * xa t i) (Set.Ici t) t
  /-- Symptoms appear at rate `ε`, and the symptomatic class loses `(rs + qs_i) xs_i` to recovery
  and isolation. -/
  hasDerivWithinAt_xs : ∀ t, 0 ≤ t →
    HasDerivWithinAt xs (fun i => ε * xa t i - (rs + qs t i) * xs t i) (Set.Ici t) t
  /-- Isolation moves `qa_i xa_i + qs_i xs_i` into the isolated class, which recovers at rate
  `rq`. -/
  hasDerivWithinAt_k : ∀ t, 0 ≤ t →
    HasDerivWithinAt k (fun i => qa t i * xa t i + qs t i * xs t i - rq * k t i) (Set.Ici t) t

/-- **Infected-subsystem matrix of the networked SIQR model.** For an infection-flow matrix `A`,
symptom-onset rate `ε`, recovery rates `ra`, `rs`, transmission rates `βa`, `βs`, isolation rates
`qa`, `qs` and susceptible proportions `σ`, the matrix `M(σ, q | β)` on `ι ⊕ ι` (asymptomatic
block first, then symptomatic) is
`M(σ, q | β) = [[βa diag(σ) A - (ε + ra) I - diag(qa), βs diag(σ) A], [ε I, -(rs I + diag(qs))]]`.

Source: M. Talaei, A. Olshevsky, L. F. White and I. Ch. Paschalidis, "Network Epidemic Control
via Model Predictive Control", IEEE Control Systems Letters 10 (2026), 1597–1602; extended
version arXiv:2604.13357, Section II-B, Eq. (2). -/
def infectedMatrix (A : Matrix ι ι ℝ) (ε ra rs βa βs : ℝ) (qa qs σ : ι → ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (βa • (diagonal σ * A) - (ε + ra) • 1 - diagonal qa) (βs • (diagonal σ * A))
    (ε • 1) (-(rs • 1 + diagonal qs))

/-- **The infected classes evolve by `M(σ, q | β)`.** For every stacked infected state `(ya, ys)`,
`M(σ, q | β)` applied to it gives `σ_i ∑_j a_ij (βa ya_j + βs ys_j) - (ε + ra + qa_i) ya_i` on the
asymptomatic block and `ε ya_i - (rs + qs_i) ys_i` on the symptomatic block, the right-hand sides
of the two infected equations of the networked SIQR model with `s = σ`.

Source: M. Talaei, A. Olshevsky, L. F. White and I. Ch. Paschalidis, "Network Epidemic Control
via Model Predictive Control", IEEE Control Systems Letters 10 (2026), 1597–1602; extended
version arXiv:2604.13357, Section II-B, Eqs. (1b), (1c) and (2). -/
theorem infectedMatrix_mulVec (A : Matrix ι ι ℝ) (ε ra rs βa βs : ℝ) (qa qs σ ya ys : ι → ℝ) :
    infectedMatrix A ε ra rs βa βs qa qs σ *ᵥ Sum.elim ya ys =
      Sum.elim (fun i => σ i * (A *ᵥ (βa • ya + βs • ys)) i - (ε + ra + qa i) * ya i)
        (fun i => ε * ya i - (rs + qs i) * ys i) := by
  ext p
  rcases p with i | i
  · simp only [infectedMatrix, fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, sub_mulVec,
      smul_mulVec, ← mulVec_mulVec, mulVec_diagonal, one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, mulVec_add, mulVec_smul, Sum.elim_comp_inl, Sum.elim_comp_inr]
    ring
  · simp only [infectedMatrix, fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply, neg_mulVec,
      add_mulVec, smul_mulVec, one_mulVec, mulVec_diagonal, Pi.neg_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl, Sum.elim_comp_inr]
    ring

/-- **The stacked infected state solves `y' = M(s, q | β) y`.** Along a solution of the networked
SIQR model, the stacked infected state `y = (xa, xs)` on `ι ⊕ ι` has, at every `t ≥ 0`, the right
derivative `M(s t, q t | β t)` applied to `y t`.

Source: M. Talaei, A. Olshevsky, L. F. White and I. Ch. Paschalidis, "Network Epidemic Control
via Model Predictive Control", IEEE Control Systems Letters 10 (2026), 1597–1602; extended
version arXiv:2604.13357, Section II-B, the linear time-varying system before Eq. (2). -/
theorem IsSolution.hasDerivWithinAt_infected {A : Matrix ι ι ℝ} {ε ra rs rq : ℝ} {βa βs : ℝ → ℝ}
    {qa qs s xa xs k : ℝ → ι → ℝ} (hsol : IsSolution A ε ra rs rq βa βs qa qs s xa xs k)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => Sum.elim (xa τ) (xs τ))
      (infectedMatrix A ε ra rs (βa t) (βs t) (qa t) (qs t) (s t) *ᵥ
        Sum.elim (xa t) (xs t)) (Set.Ici t) t := by
  rw [infectedMatrix_mulVec]
  refine hasDerivWithinAt_pi.2 fun p => ?_
  rcases p with i | i
  · simpa using hasDerivWithinAt_pi.1 (hsol.hasDerivWithinAt_xa t ht) i
  · simpa using hasDerivWithinAt_pi.1 (hsol.hasDerivWithinAt_xs t ht) i

/-- **The infected-subsystem matrix is Metzler.** For an infection-flow matrix `A` with
nonnegative entries, nonnegative transmission rates `βa`, `βs`, a nonnegative symptom-onset rate
`ε` and nonnegative susceptible proportions `σ`, every off-diagonal entry of `M(σ, q | β)` is
nonnegative, whatever the isolation rates `qa`, `qs` and recovery rates `ra`, `rs` are.

Source: M. Talaei, A. Olshevsky, L. F. White and I. Ch. Paschalidis, "Network Epidemic Control
via Model Predictive Control", IEEE Control Systems Letters 10 (2026), 1597–1602; extended
version arXiv:2604.13357, Section II-B, Structural Properties. -/
theorem infectedMatrix_offDiag_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {ε ra rs βa βs : ℝ} (hβa : 0 ≤ βa) (hβs : 0 ≤ βs) (hε : 0 ≤ ε) {qa qs σ : ι → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (p q : ι ⊕ ι) (hpq : p ≠ q) :
    0 ≤ infectedMatrix A ε ra rs βa βs qa qs σ p q := by
  rcases p with i | i <;> rcases q with j | j
  · have hij : i ≠ j := fun h => hpq (by rw [h])
    simpa [infectedMatrix, diagonal_mul, diagonal_apply_ne _ hij, Matrix.one_apply_ne hij] using
      mul_nonneg hβa (mul_nonneg (hσ i) (hA i j))
  · simpa [infectedMatrix, diagonal_mul] using mul_nonneg hβs (mul_nonneg (hσ i) (hA i j))
  · simp only [infectedMatrix, fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> simp [hε]
  · have hij : i ≠ j := fun h => hpq (by rw [h])
    simp [infectedMatrix, hij]

/-- **The infected-subsystem matrix is entrywise nondecreasing in the susceptible proportions.**
For an infection-flow matrix `A` with nonnegative entries and nonnegative transmission rates
`βa`, `βs`, if `σ i ≤ σ' i` for every region `i`, then every entry of `M(σ, q | β)` is at most
the corresponding entry of `M(σ', q | β)`.

Source: M. Talaei, A. Olshevsky, L. F. White and I. Ch. Paschalidis, "Network Epidemic Control
via Model Predictive Control", IEEE Control Systems Letters 10 (2026), 1597–1602; extended
version arXiv:2604.13357, Section II-B, Structural Properties. -/
theorem infectedMatrix_le {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {ε ra rs βa βs : ℝ}
    (hβa : 0 ≤ βa) (hβs : 0 ≤ βs) {qa qs σ σ' : ι → ℝ} (hσ : ∀ i, σ i ≤ σ' i) (p q : ι ⊕ ι) :
    infectedMatrix A ε ra rs βa βs qa qs σ p q ≤
      infectedMatrix A ε ra rs βa βs qa qs σ' p q := by
  have hrow : ∀ i j, σ i * A i j ≤ σ' i * A i j := fun i j =>
    mul_le_mul_of_nonneg_right (hσ i) (hA i j)
  rcases p with i | i <;> rcases q with j | j
  · simpa [infectedMatrix, diagonal_mul] using
      mul_le_mul_of_nonneg_left (hrow i j) hβa
  · simpa [infectedMatrix, diagonal_mul] using mul_le_mul_of_nonneg_left (hrow i j) hβs
  · simp [infectedMatrix]
  · simp [infectedMatrix]

end Domains.Biology.Epidemiology.NetworkedSIQRSpectralIsolation
