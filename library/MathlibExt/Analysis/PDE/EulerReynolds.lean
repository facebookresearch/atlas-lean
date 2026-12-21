/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euler as a differential inclusion and the Euler–Reynolds equations

We put the pressure into the momentum flux. This makes the change of pressure in the
weak equations an almost-everywhere identity of matrices. For the unit-speed relaxation,
we split the mass assigned to each eigenvector of the stress between its two signs.
The sum of the masses controls the stress and their difference controls the velocity.

The whole-space equations use space-time coordinates `(x, t)`. On the three-torus we
use periodic lifts for differentiation and the torus volume measure for the pressure gauge.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.PDE.EulerReynolds

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator ContDiff

local notation "V" n:max => EuclideanSpace ℝ (Fin n)
local notation "M" n:max => Matrix (Fin n) (Fin n) ℝ

/-- The real vector space `𝒮₀ⁿ` of symmetric matrices of trace zero. -/
def symmetricTraceFree (n : ℕ) : Submodule ℝ (M n) where
  carrier := {A | A.IsSymm ∧ A.trace = 0}
  zero_mem' := ⟨isSymm_zero, trace_zero _ _⟩
  add_mem' := fun {A B} hA hB => ⟨hA.1.add hB.1, by rw [trace_add, hA.2, hB.2, add_zero]⟩
  smul_mem' := fun c A hA => ⟨hA.1.smul c, by rw [trace_smul, hA.2, smul_zero]⟩

variable {n : ℕ}

/-- The unit-speed constraint `K`: the velocity has norm one and the trace-free stress
is its outer square minus `I/n`.

Source: [C. De Lellis and L. Székelyhidi Jr., *The Euler equations as a differential
inclusion* (§4)][delellis2009euler] (not read; unverified). -/
def unitSpeedStates (n : ℕ) : Set (V n × symmetricTraceFree n) :=
  {z | ‖z.1‖ = 1 ∧ z.2.val = vecMulVec z.1 z.1 - (n : ℝ)⁻¹ • (1 : M n)}

/-- The relaxation `U` is the interior of `conv K × [-1,1]`. Interior is taken in the
product of velocity, *symmetric trace-free* stress and scalar pressure spaces.

Source: [C. De Lellis and L. Székelyhidi Jr., *The Euler equations as a differential
inclusion* (§4)][delellis2009euler] (not read; unverified). -/
def openRelaxation (n : ℕ) : Set ((V n × symmetricTraceFree n) × ℝ) :=
  interior (convexHull ℝ (unitSpeedStates n) ×ˢ Icc (-1 : ℝ) 1)

/-- In dimension at least two, zero is in the open relaxation of the unit-speed constraint.

Source: [C. De Lellis and L. Székelyhidi Jr., *The Euler equations as a differential
inclusion* (§4, Lemma 4.2)][delellis2009euler] (not read; unverified). -/
theorem zero_mem_openRelaxation (hn : 2 ≤ n) : 0 ∈ openRelaxation n := by
  have hn' : 0 < n := by omega
  have : NeZero n := NeZero.of_gt hn'
  have hnℝ : (n : ℝ) ≠ 0 := by positivity
  rw [openRelaxation, interior_prod_eq, interior_Icc]
  refine ⟨?_, show (0 : ℝ) ∈ Ioo (-1) 1 from ⟨by norm_num, by norm_num⟩⟩
  change (0 : V n × symmetricTraceFree n) ∈ interior _
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨(n : ℝ)⁻¹ / 2, by positivity, ?_⟩
  rintro ⟨v, A⟩ hvA
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hvA
  have hA : A.val.IsHermitian := isHermitian_iff_isSymm.mpr A.property.1
  let b := hA.eigenvectorBasis
  let a (i : Fin n) := (n : ℝ)⁻¹ + hA.eigenvalues i
  let d (i : Fin n) := b.repr v i
  have ha : ∑ i, a i = 1 := by
    have ht : ∑ i, hA.eigenvalues i = 0 := by
      simpa using hA.trace_eq_sum_eigenvalues.symm.trans A.property.2
    simp [a, Finset.sum_add_distrib, ht, hnℝ]
  have hd (i : Fin n) : |d i| ≤ a i := by
    have hv : |d i| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs, LinearIsometryEquiv.norm_map] using
        PiLp.norm_apply_le (b.repr v) i
    have he : |hA.eigenvalues i| ≤ ‖A.val‖ := by
      rw [← Real.norm_eq_abs]
      exact spectrum.norm_le_norm_of_mem (hA.eigenvalues_mem_spectrum_real i)
    have hu : ‖A.val‖ < (n : ℝ)⁻¹ / 2 := hvA.2
    unfold a
    linarith [hvA.1, (abs_le.mp he).1]
  let u (i : Fin n) : symmetricTraceFree n :=
    ⟨vecMulVec (b i) (b i) - (n : ℝ)⁻¹ • (1 : M n), by
      refine ⟨(IsSymm.ext fun j k => mul_comm _ _).sub (isSymm_one.smul _), ?_⟩
      rw [trace_sub, trace_vecMulVec, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
        inv_mul_cancel₀ hnℝ]
      simp only [dotProduct, ← sq, ← EuclideanSpace.real_norm_sq_eq, b.norm_eq_one, one_pow,
        sub_self]⟩
  let z : Fin n × Bool → V n × symmetricTraceFree n := fun (i, s) =>
    (if s then b i else -b i, u i)
  let w : Fin n × Bool → ℝ := fun (i, s) => (a i + if s then d i else -d i) / 2
  have hw (i : Fin n) : w (i, true) + w (i, false) = a i := by simp [w]; ring
  have hsum : ∑ p, w p • z p = (v, A) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    apply Prod.ext
    · rw [Prod.fst_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (b.sum_repr v)
      change w (i, true) • b i + w (i, false) • (-b i) = d i • b i
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
      congr 1
      simp [w]
      ring
    · rw [Prod.snd_sum]
      have hpair (i : Fin n) : (w (i, true) • z (i, true) + w (i, false) • z (i, false)).2 =
          a i • u i := by
        change w (i, true) • u i + w (i, false) • u i = _
        rw [← add_smul, hw]
      simp only [hpair]
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, u, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ha,
        one_smul]
      have hdiag : ∑ i, a i • vecMulVec (b i) (b i) =
          Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary (diagonal a) := by
        ext j k
        rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        change a i * (b i j * b i k) = _
        simp only [mul_diagonal, star_apply, star_trivial, IsHermitian.eigenvectorUnitary_apply, b]
        ring
      have hsplit : diagonal a = (n : ℝ)⁻¹ • (1 : M n) + diagonal hA.eigenvalues := by
        ext j k
        by_cases h : j = k <;> simp [h, a]
      rw [hdiag, hsplit, map_add, map_smul, map_one, add_comm, add_sub_cancel_right]
      simpa using hA.spectral_theorem.symm
  rw [← hsum]
  refine (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
  · rintro ⟨i, s⟩ _
    obtain ⟨hl, hu⟩ := abs_le.mp (hd i)
    cases s <;> simp only [w, Bool.false_eq_true, ↓reduceIte] <;> linarith
  · simpa only [Fintype.sum_prod_type, Fintype.sum_bool, hw] using ha
  · rintro ⟨i, s⟩ _
    apply subset_convexHull ℝ _
    cases s <;> simp [unitSpeedStates, z, u, b.norm_eq_one, neg_vecMulVec, vecMulVec_neg]

/-- Distributional incompressibility and momentum balance `∂ₜv + div F = 0` on all of
space-time, with locally integrable velocity and total momentum flux. Scalar test functions
probe the divergence and each row of the momentum equation separately. -/
def IsWeakBalance (v : V n × ℝ → V n) (F : V n × ℝ → M n) : Prop :=
  LocallyIntegrable v volume ∧ LocallyIntegrable F volume ∧
  ∀ φ : V n × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ z, ∑ j, v z j * fderiv ℝ φ z (EuclideanSpace.single j 1, 0)) = 0 ∧
    ∀ i, (∫ z, v z i * fderiv ℝ φ z (0, 1) +
      ∑ j, F z i j * fderiv ℝ φ z (EuclideanSpace.single j 1, 0)) = 0

/-- For an essentially bounded triple in dimension `n ≥ 2`, the linear system with flux
`u + qI` and the almost-everywhere constraint `u = v ⊗ v - (|v|²/n)I` is equivalent to
incompressible Euler with pressure `q - |v|²/n` together with the same constraint.
The dimension and boundedness hypotheses specify the setting; the proof only uses the
almost-everywhere equality of the two total fluxes under the constraint.

Source: [C. De Lellis and L. Székelyhidi Jr., *The Euler equations as a differential
inclusion* (§2, Lemma 2.1)][delellis2009euler] (not read; unverified). -/
theorem differentialInclusion_iff (_hn : 2 ≤ n) (v : V n × ℝ → V n)
    (u : V n × ℝ → symmetricTraceFree n) (q : V n × ℝ → ℝ)
    (_hb : MemLp (fun z => ((v z, u z), q z)) ⊤ volume) :
    let constraint := ∀ᵐ z ∂volume, (u z).val = vecMulVec (v z) (v z) -
      (‖v z‖ ^ 2 / n) • (1 : M n)
    (IsWeakBalance v (fun z => (u z).val + q z • (1 : M n)) ∧ constraint) ↔
      (IsWeakBalance v (fun z => vecMulVec (v z) (v z) +
        (q z - ‖v z‖ ^ 2 / n) • (1 : M n)) ∧ constraint) := by
  dsimp only
  apply and_congr_left
  intro hc
  have he : (fun z => (u z).val + q z • (1 : M n)) =ᵐ[volume]
      (fun z => vecMulVec (v z) (v z) + (q z - ‖v z‖ ^ 2 / n) • (1 : M n)) := by
    filter_upwards [hc] with z hz
    rw [hz, sub_smul, sub_add_eq_add_sub, add_sub_assoc]
  unfold IsWeakBalance
  rw [locallyIntegrable_congr he]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun φ =>
    forall_congr' fun _ => forall_congr' fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  apply iff_of_eq
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz]

/-- The subsolution set `X₀` on a bounded open space-time region `Ω`: smooth triples with
support contained in `Ω`, satisfying the linear balance and taking values in `U` everywhere.
The first two components are grouped as the velocity–stress pair, the last is `q`.

Source: [C. De Lellis and L. Székelyhidi Jr., *The Euler equations as a differential
inclusion* (§4.2)][delellis2009euler] (not read; unverified). -/
def subsolutions (Ω : Set (V n × ℝ)) : Set (V n × ℝ → (V n × symmetricTraceFree n) × ℝ) :=
  {f | IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ContDiff ℝ ∞ f ∧ tsupport f ⊆ Ω ∧
    IsWeakBalance (fun z => (f z).1.1) (fun z => (f z).1.2.val + (f z).2 • (1 : M n)) ∧
    ∀ z, f z ∈ openRelaxation n}

/-- The Euler–Reynolds equations on the unit three-torus over `[0,T]`. We require smooth
periodic lifts up to the time endpoints, symmetric trace-free `R` and zero spatial mean of
`p` at each time. In each component the time derivative of `v` is the row divergence of
`R - v ⊗ v` minus the pressure derivative; the spatial divergence of `v` is zero.

Source: [T. Buckmaster, C. De Lellis, L. Székelyhidi Jr. and V. Vicol,
*Onsager's conjecture for admissible weak solutions*
(§2.1, (2.2)–(2.4))][buckmaster2019onsager] (not read; unverified). -/
def IsEulerReynolds (T : ℝ) (v : UnitAddTorus (Fin 3) × ℝ → V 3)
    (p : UnitAddTorus (Fin 3) × ℝ → ℝ) (R : UnitAddTorus (Fin 3) × ℝ → M 3) : Prop :=
  let liftX (x : V 3) : UnitAddTorus (Fin 3) := fun i => (x i : UnitAddCircle)
  let liftXT (z : V 3 × ℝ) := (liftX z.1, z.2)
  let slab : Set (V 3 × ℝ) := univ ×ˢ Icc 0 T
  let e (j : Fin 3) := EuclideanSpace.single j (1 : ℝ)
  ContDiffOn ℝ ∞ (v ∘ liftXT) slab ∧ ContDiffOn ℝ ∞ (p ∘ liftXT) slab ∧
  ContDiffOn ℝ ∞ (R ∘ liftXT) slab ∧
  ∀ t ∈ Icc 0 T, (∫ x, p (x, t)) = 0 ∧
    (∀ x, R (x, t) ∈ symmetricTraceFree 3) ∧
    ∀ x : V 3, (∑ j, fderiv ℝ (fun y => v (liftX y, t) j) x (e j)) = 0 ∧
      ∀ i, HasDerivWithinAt (fun s => v (liftX x, s) i)
        ((∑ j, fderiv ℝ (fun y => R (liftX y, t) i j -
            v (liftX y, t) i * v (liftX y, t) j) x (e j)) -
          fderiv ℝ (fun y => p (liftX y, t)) x (e i)) (Icc 0 T) t

end MathlibExt.Analysis.PDE.EulerReynolds
