/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Normed.Operator.Compact.EssentialSpectrum
public import MathlibExt.Analysis.Normed.Operator.CompleteContinuity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Data.List.TFAE
import MathlibExt.Analysis.InnerProductSpace.OrthonormalWeakConvergence
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Tactic.TFAE

/-!
# Weyl's criterion for the essential spectrum

For a bounded self-adjoint operator on a complex Hilbert space, membership in the
spectrum modulo compact operators is equivalent to the existence of a weakly null
sequence of unit approximate eigenvectors. Equivalently, there is a unit approximate
eigenvector sequence with no norm-convergent subsequence, or the point lies in the
spectrum but is not an isolated eigenvalue of finite multiplicity.
-/

public section

open Filter Topology
open scoped InnerProductSpace
open MathlibExt.Analysis.Normed.Operator.CompleteContinuity

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- Lift a left inverse in the Calkin algebra to a left inverse modulo a compact error.
private theorem exists_left_inverse_modulo_compact (T : H →L[ℂ] H) (z : ℂ)
    (hz : z ∉ T.essentialSpectrum) :
    ∃ B : H →L[ℂ] H, IsCompactOperator (B * (T - z • 1) - 1 : H →L[ℂ] H) := by
  let q := CalkinAlgebra.classMap (𝕜 := ℂ) (E := H)
  obtain ⟨u, hu⟩ := (T.notMem_essentialSpectrum_iff_isUnit z).mp hz
  obtain ⟨B, hB⟩ := CalkinAlgebra.classMap_surjective (↑u⁻¹ : CalkinAlgebra ℂ H)
  refine ⟨B, (CalkinAlgebra.classMap_eq_zero_iff _).mp ?_⟩
  change q (B * (T - z • 1) - 1) = 0
  rw [map_sub, map_mul, map_one, hB, ← hu, Units.inv_mul, sub_self]

/-- **Weakly null approximate eigenvectors and the essential spectrum.** Let $T$ be a
bounded operator on a complex Hilbert space $H$, and let $z\in\mathbb C$. If there is a
sequence $(x_n)$ in $H$ with $\|x_n\|=1$, $\|(T-zI)x_n\|\to0$, and
$\langle y,x_n\rangle\to0$ for every $y\in H$, then $z$ is in the spectrum of the
class of $T$ in the Calkin algebra. No normality is assumed.

Source: Derived here using a left inverse modulo the compact operators. -/
theorem mem_essentialSpectrum_of_singularSequence (T : H →L[ℂ] H) (z : ℂ)
    (x : ℕ → H) (hn : ∀ n, ‖x n‖ = 1)
    (ha : Tendsto (fun n => ‖(T - z • (1 : H →L[ℂ] H)) (x n)‖) atTop (𝓝 0))
    (hw : ∀ y : H, Tendsto (fun n => ⟪y, x n⟫_ℂ) atTop (𝓝 0)) :
    z ∈ T.essentialSpectrum := by
  by_contra hz
  let A := T - z • (1 : H →L[ℂ] H)
  obtain ⟨B, hK⟩ := exists_left_inverse_modulo_compact T z hz
  let K := B * A - 1
  change IsCompactOperator K at hK
  have hweak (f : StrongDual ℂ H) : Tendsto (fun n => f (x n)) atTop (𝓝 0) := by
    obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective f
    exact hw y
  have hk := tendsto_apply_of_isCompactOperator_of_tendsto_zero hK hweak
  have hAx : Tendsto (fun n => A (x n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr ha
  have hb : Tendsto (fun n => B (A (x n))) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using (B.continuous.tendsto 0).comp hAx
  have hx : Tendsto x atTop (𝓝 0) := by
    simpa [K, mul_apply_eq_comp] using hb.sub hk
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique
    (by simpa only [norm_zero] using hx.norm : Tendsto (fun n => ‖x n‖) atTop (𝓝 0))
    (by simpa only [hn] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  exact zero_ne_one h01

-- A lower bound on a finite-codimension subspace gives a closed range.
private theorem isClosed_range_of_boundedBelow_orthogonal (A : H →L[ℂ] H)
    (F : Submodule ℂ H) [FiniteDimensional ℂ F] {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ Fᗮ, c * ‖x‖ ≤ ‖A x‖) : IsClosed (A.range : Set H) := by
  let D : Fᗮ →L[ℂ] H := A.domRestrict Fᗮ
  have hD : AntilipschitzWith ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ D := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    change ‖((x - y : Fᗮ) : H)‖ ≤ c⁻¹ * ‖A ((x - y : Fᗮ) : H)‖
    exact (le_inv_mul_iff₀ hc).mpr (h _ (x - y).property)
  have hset : (Fᗮ.map A.toLinearMap : Set H) = Set.range D := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, hx⟩, hxy⟩
    · rintro ⟨⟨x, hx⟩, hxy⟩
      exact ⟨x, hx, hxy⟩
  have hclosed : IsClosed (Fᗮ.map A.toLinearMap : Set H) := by
    rw [hset]
    exact hD.isClosed_range D.uniformContinuous
  rw [← Submodule.map_top, ← F.isCompl_orthogonal.sup_eq_top, Submodule.map_sup, sup_comm]
  exact Submodule.isClosed_sup_finiteDimensional _ _ hclosed

omit [CompleteSpace H] in
private theorem finiteDimensional_ker_of_boundedBelow_orthogonal (A : H →L[ℂ] H)
    (F : Submodule ℂ H) [FiniteDimensional ℂ F] {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ Fᗮ, c * ‖x‖ ≤ ‖A x‖) : FiniteDimensional ℂ A.ker := by
  apply FiniteDimensional.of_injective (F.orthogonalProjectionOnto.domRestrict A.ker).toLinearMap
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  have hx' := h x (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hx)
  have hAx : A x = 0 := x.property
  rw [hAx, norm_zero] at hx'
  by_contra hn
  exact (not_lt_of_ge hx') (mul_pos hc (norm_pos_iff.mpr hn))

private theorem bijective_add_kerProjection (A : H →L[ℂ] H)
    (hr : A.range = A.kerᗮ) : Function.Bijective (A + A.ker.starProjection) := by
  let P : H →L[ℂ] H := A.ker.starProjection
  have hp_fix {x : H} (hx : x ∈ A.ker) : P x = x :=
    A.ker.starProjection_mem_subspace_eq_self ⟨x, hx⟩
  have hpA (x : H) : P (A x) = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff (K := A.ker)).mpr
    rw [← hr]
    exact ⟨x, rfl⟩
  have hAp (x : H) : A (P x) = 0 := A.ker.starProjection_apply_mem x
  constructor
  · change Function.Injective (A + P).toLinearMap
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change A x + P x = 0 at hx
    have hPP : P (P x) = P x := hp_fix (x := P x) (A.ker.starProjection_apply_mem x)
    have hpx : P x = 0 := by
      simpa only [map_add, map_zero, hpA, zero_add, hPP] using congrArg P hx
    have hxk : x ∈ A.ker := by
      change A x = 0
      simpa only [hpx, add_zero] using hx
    exact (hp_fix hxk).symm.trans hpx
  · intro y
    have hy : y - P y ∈ A.range := hr.symm ▸ A.ker.sub_starProjection_mem_orthogonal y
    obtain ⟨x, hx⟩ := hy
    change A x = y - P y at hx
    refine ⟨x - P x + P y, ?_⟩
    change A (x - P x + P y) + P (x - P x + P y) = y
    rw [map_add, map_sub, hAp, hAp, sub_zero, add_zero,
      map_add, map_sub, hp_fix (A.ker.starProjection_apply_mem x),
      sub_self, zero_add, hp_fix (A.ker.starProjection_apply_mem y), hx, sub_add_cancel]

private theorem isUnit_classMap_of_closedRange (A : H →L[ℂ] H)
    (hA : IsStarNormal A) [FiniteDimensional ℂ A.ker] (hr : IsClosed (A.range : Set H)) :
    IsUnit (CalkinAlgebra.classMap A) := by
  have hr_eq : A.range = A.kerᗮ := by
    rw [← ContinuousLinearMap.IsStarNormal.orthogonal_range hA,
      Submodule.orthogonal_orthogonal_eq_closure, hr.submodule_topologicalClosure_eq]
  let P : H →L[ℂ] H := A.ker.starProjection
  let D : H →L[ℂ] H := A + P
  have hb : Function.Bijective D := bijective_add_kerProjection A hr_eq
  let e : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hD : IsUnit D := ⟨e.toUnit, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  have hP : IsCompactOperator P :=
    (isCompactOperator_of_locallyCompactSpace_dom A.ker.orthogonalProjectionOnto).clm_comp
      A.ker.subtypeL
  let q := CalkinAlgebra.classMap (𝕜 := ℂ) (E := H)
  have hqP : q P = 0 := (CalkinAlgebra.classMap_eq_zero_iff P).mpr hP
  have hqD : q D = q A := by
    change q (A + P) = q A
    rw [map_add, hqP, add_zero]
  exact hqD ▸ hD.map q

omit [CompleteSpace H] in
private theorem exists_orthonormal_of_small_on_orthogonal (A : H →L[ℂ] H)
    (h : ∀ (F : Submodule ℂ H), FiniteDimensional ℂ F →
      ∀ ε : ℝ, 0 < ε → ∃ x ∈ Fᗮ, ‖x‖ = 1 ∧ ‖A x‖ < ε) :
    ∃ x : ℕ → H, Orthonormal ℂ x ∧ Tendsto (fun n => ‖A (x n)‖) atTop (𝓝 0) := by
  classical
  let step (n : ℕ) (prev : ∀ i < n, H) :=
    h (Submodule.span ℂ (Set.range fun i : Fin n => prev i i.isLt))
      (FiniteDimensional.span_of_finite ℂ (Set.finite_range _))
      (1 / ((n : ℝ) + 1)) (by positivity)
  let x (n : ℕ) : H := Nat.strongRecOn n fun m prev => (step m prev).choose
  have hx (n : ℕ) : x n = (step n (fun i _ => x i)).choose :=
    Nat.strongRecOn_eq _ n
  have hspec (n : ℕ) :
      x n ∈ (Submodule.span ℂ (Set.range fun i : Fin n => x i))ᗮ ∧
      ‖x n‖ = 1 ∧ ‖A (x n)‖ < 1 / ((n : ℝ) + 1) := by
    rw [hx n]
    exact (step n (fun i _ => x i)).choose_spec
  have hinner {i j : ℕ} (hij : i < j) : ⟪x i, x j⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (hspec j).1 _
      (Submodule.subset_span ⟨⟨i, hij⟩, rfl⟩)
  refine ⟨x, ⟨fun n => (hspec n).2.1, ?_⟩, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hj | hj
    · exact hinner hj
    · rw [← inner_conj_symm, hinner hj, map_zero]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _)
      (fun n => (hspec n).2.2.le)

omit [CompleteSpace H] in
private theorem exists_unit_norm_of_not_boundedBelow_orthogonal (A : H →L[ℂ] H)
    (F : Submodule ℂ H) (ε : ℝ) (hb : ¬ ∀ x ∈ Fᗮ, ε * ‖x‖ ≤ ‖A x‖) :
    ∃ x ∈ Fᗮ, ‖x‖ = 1 ∧ ‖A x‖ < ε := by
  push Not at hb
  obtain ⟨x, hx, hAx⟩ := hb
  have hxn : 0 < ‖x‖ := by
    apply norm_pos_iff.mpr
    intro h
    simp [h] at hAx
  refine ⟨(‖x‖ : ℂ)⁻¹ • x, Fᗮ.smul_mem _ hx, ?_, ?_⟩
  · simp [norm_smul, norm_inv, Complex.norm_real, hxn.ne']
  · rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)]
    exact (inv_mul_lt_iff₀ hxn).mpr (by simpa only [mul_comm] using hAx)

private theorem isStarNormal_sub_scalar (T : H →L[ℂ] H) (hT : IsStarNormal T) (z : ℂ) :
    IsStarNormal (T - z • (1 : H →L[ℂ] H)) := by
  let : IsStarNormal T := hT
  apply Commute.isStarNormal_sub
  simp only [star_smul, star_one]
  exact (Commute.one_right T).smul_right _


/-- **Orthonormal approximate eigenvectors for a normal operator.** Let $T$ be bounded and
normal on a complex Hilbert space $H$. If $z\in\mathbb C$ lies in the spectrum of the Calkin
class of $T$, then there is an orthonormal sequence $(x_n)$ in $H$ with
$\|(T-zI)x_n\|\to0$.

Source: Derived here for normal operators. For the self-adjoint version, see
Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., Lemma 6.17. -/
theorem exists_orthonormal_approximateEigenvectors_of_mem_essentialSpectrum
    (T : H →L[ℂ] H) (hT : IsStarNormal T) {z : ℂ} (hz : z ∈ T.essentialSpectrum) :
    ∃ x : ℕ → H, Orthonormal ℂ x ∧
      Tendsto (fun n => ‖(T - z • (1 : H →L[ℂ] H)) (x n)‖) atTop (𝓝 0) := by
  let A := T - z • (1 : H →L[ℂ] H)
  have hA : IsStarNormal A := isStarNormal_sub_scalar T hT z
  apply exists_orthonormal_of_small_on_orthogonal A
  intro F hF ε hε
  have hb : ¬ ∀ x ∈ Fᗮ, ε * ‖x‖ ≤ ‖A x‖ := by
    intro h
    exact ((T.notMem_essentialSpectrum_iff_isUnit z).mpr
      (by
        let : FiniteDimensional ℂ A.ker := finiteDimensional_ker_of_boundedBelow_orthogonal A F hε h
        exact isUnit_classMap_of_closedRange A hA
          (isClosed_range_of_boundedBelow_orthogonal A F hε h))) hz
  exact exists_unit_norm_of_not_boundedBelow_orthogonal A F ε hb

/-- **Weyl's criterion for the essential spectrum.** Let $T$ be a bounded self-adjoint
operator on a complex Hilbert space $H$, and let $z\in\mathbb C$. Then $z$ lies in the
spectrum of the Calkin class of $T$ if and only if there is a sequence $(x_n)$ in $H$
with $\|x_n\|=1$, $\|(T-zI)x_n\|\to0$, and $\langle y,x_n\rangle\to0$ for every
$y\in H$. Neither separability nor infinite dimensionality is assumed.

Source: Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., Lemma 6.17
(Weyl's singular-sequence criterion); derived here in the Calkin-algebra formulation. -/
theorem mem_essentialSpectrum_iff_exists_singularSequence (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (z : ℂ) :
    z ∈ T.essentialSpectrum ↔
      ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
        Tendsto (fun n => ‖(T - z • (1 : H →L[ℂ] H)) (x n)‖) atTop (𝓝 0) ∧
        ∀ y : H, Tendsto (fun n => ⟪y, x n⟫_ℂ) atTop (𝓝 0) := by
  constructor
  · intro hz
    obtain ⟨x, ho, hlim⟩ :=
      T.exists_orthonormal_approximateEigenvectors_of_mem_essentialSpectrum hT.isStarNormal hz
    refine ⟨x, ho.norm_eq_one, hlim, fun y => ?_⟩
    exact MathlibExt.Analysis.InnerProductSpace.OrthonormalWeakConvergence.tendsto_apply_atTop_zero
      ho ((InnerProductSpace.toDual ℂ H) y)
  · rintro ⟨x, hn, ha, hw⟩
    exact T.mem_essentialSpectrum_of_singularSequence z x hn ha hw

private theorem exists_convergent_subsequence_of_notMem_essentialSpectrum
    (T : H →L[ℂ] H) (z : ℂ) (hz : z ∉ T.essentialSpectrum)
    (x : ℕ → H) (hn : ∀ n, ‖x n‖ = 1)
    (ha : Tendsto (fun n => ‖(T - z • (1 : H →L[ℂ] H)) (x n)‖) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ y : H, Tendsto (x ∘ φ) atTop (𝓝 y) := by
  let A := T - z • (1 : H →L[ℂ] H)
  obtain ⟨B, hK⟩ := exists_left_inverse_modulo_compact T z hz
  let K := B * A - 1
  change IsCompactOperator K at hK
  obtain ⟨S, hS, hs⟩ := hK.image_closedBall_subset_compact (1 : ℝ)
  have hmem (n : ℕ) : K (x n) ∈ S :=
    hs ⟨x n, by simp [Metric.mem_closedBall, dist_zero_right, hn], rfl⟩
  obtain ⟨a, -, φ, hφ, hφlim⟩ := hS.tendsto_subseq hmem
  have hAx : Tendsto (fun n => A (x n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr ha
  have hb : Tendsto (fun n => B (A (x (φ n)))) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using
      ((B.continuous.tendsto 0).comp hAx).comp hφ.tendsto_atTop
  refine ⟨φ, hφ, -a, ?_⟩
  simpa [K, mul_apply_eq_comp, Function.comp_def] using hb.sub hφlim

omit [CompleteSpace H] in
private theorem not_tendsto_subsequence_of_orthonormal {x : ℕ → H} (hx : Orthonormal ℂ x)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (y : H) : ¬ Tendsto (x ∘ φ) atTop (𝓝 y) := by
  intro h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h.cauchySeq 1 zero_lt_one
  have hd := hN N le_rfl (N + 1) (Nat.le_succ N)
  change dist (x (φ N)) (x (φ (N + 1))) < 1 at hd
  rw [dist_eq_norm] at hd
  have hs := norm_sub_sq (𝕜 := ℂ) (x (φ N)) (x (φ (N + 1)))
  rw [hx.inner_eq_zero (hφ (Nat.lt_succ_self N)).ne,
    hx.norm_eq_one, hx.norm_eq_one] at hs
  simp at hs
  nlinarith [norm_nonneg (x (φ N) - x (φ (N + 1)))]

private theorem exists_boundedBelow_orthogonal_of_notMem_essentialSpectrum
    (T : H →L[ℂ] H) (z : ℂ) (hz : z ∉ T.essentialSpectrum) :
    ∃ (F : Submodule ℂ H), FiniteDimensional ℂ F ∧ ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ Fᗮ, c * ‖x‖ ≤ ‖(T - z • (1 : H →L[ℂ] H)) x‖ := by
  let A := T - z • (1 : H →L[ℂ] H)
  by_contra! hnone
  have hsmall (F : Submodule ℂ H) (hF : FiniteDimensional ℂ F) (ε : ℝ) (hε : 0 < ε) :
      ∃ x ∈ Fᗮ, ‖x‖ = 1 ∧ ‖A x‖ < ε := by
    apply exists_unit_norm_of_not_boundedBelow_orthogonal A F ε
    intro h
    obtain ⟨x, hx, hAx⟩ := hnone F hF ε hε
    exact (not_lt_of_ge (h x hx)) hAx
  obtain ⟨x, ho, ha⟩ := exists_orthonormal_of_small_on_orthogonal A hsmall
  obtain ⟨φ, hφ, y, hy⟩ :=
    exists_convergent_subsequence_of_notMem_essentialSpectrum T z hz x ho.norm_eq_one ha
  exact not_tendsto_subsequence_of_orthonormal ho φ hφ y hy

private theorem isUnit_classMap_of_isolated_zero (A : H →L[ℂ] H) (hA : IsStarNormal A)
    [FiniteDimensional ℂ A.ker]
    (hiso : ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ spectrum ℂ A, ‖w‖ < ε → w = 0) :
    IsUnit (CalkinAlgebra.classMap A) := by
  have hc : ContinuousOn (fun w : ℂ => w⁻¹) (spectrum ℂ A) := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · obtain ⟨ε, hε, hε0⟩ := hiso
      refine (continuousWithinAt_const (b := (0 : ℂ))).congr_of_eventuallyEq_of_mem ?_ hw
      filter_upwards [Metric.nhdsWithin_basis_ball.mem_iff.mpr ⟨ε, hε, subset_rfl⟩] with v hv
      have he : v = 0 := hε0 v hv.2 (by simpa [Metric.mem_ball] using hv.1)
      simp [he]
    · exact (continuousAt_inv₀ hw0).continuousWithinAt
  let B := cfc (fun w : ℂ => w⁻¹) A
  have h1 : cfc (fun w : ℂ => w * w⁻¹) A = A * B := by
    rw [cfc_mul (fun w : ℂ => w) (fun w : ℂ => w⁻¹) A continuousOn_id hc, cfc_id' ℂ A hA]
  have h2 : cfc (fun w : ℂ => w⁻¹ * w) A = B * A := by
    rw [cfc_mul (fun w : ℂ => w⁻¹) (fun w : ℂ => w) A hc continuousOn_id, cfc_id' ℂ A hA]
  have hAB : A * B = B * A :=
    h1.symm.trans ((cfc_congr fun w _ => mul_comm w w⁻¹).trans h2)
  let K : H →L[ℂ] H := A * B - 1
  have hAK : A * K = 0 := by
    have hp : cfc (fun w : ℂ => w * (w * w⁻¹ - 1)) A = 0 := by
      rw [← cfc_const_zero ℂ A]
      apply cfc_congr
      intro w _
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · simp [mul_inv_cancel₀ hw]
    rw [cfc_mul (fun w : ℂ => w) (fun w : ℂ => w * w⁻¹ - 1) A continuousOn_id
        ((continuousOn_id.mul hc).sub continuousOn_const),
      cfc_sub (fun w : ℂ => w * w⁻¹) (fun _ : ℂ => 1) A
        (continuousOn_id.mul hc) continuousOn_const,
      cfc_id' ℂ A hA, cfc_const_one ℂ A hA, h1] at hp
    exact hp
  let K' : H →L[ℂ] A.ker := K.codRestrict A.ker (fun x => by
    change A (K x) = 0
    simpa only [mul_apply_eq_comp, zero_apply] using congrArg (fun f : H →L[ℂ] H => f x) hAK)
  have hK : IsCompactOperator K :=
    (isCompactOperator_of_locallyCompactSpace_dom K').clm_comp A.ker.subtypeL
  let q := CalkinAlgebra.classMap (𝕜 := ℂ) (E := H)
  have hkq : q K = 0 := (CalkinAlgebra.classMap_eq_zero_iff K).mpr hK
  change q (A * B - 1) = 0 at hkq
  rw [map_sub, map_mul, map_one, sub_eq_zero] at hkq
  apply isUnit_iff_exists_and_exists.mpr
  exact ⟨⟨q B, hkq⟩, ⟨q B, by rw [← map_mul, ← hAB, map_mul, hkq]⟩⟩

private theorem isolated_zero_of_closedRange (A : H →L[ℂ] H) (hA : IsStarNormal A)
    (hr : IsClosed (A.range : Set H)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ spectrum ℂ A, ‖w‖ < ε → w = 0 := by
  have hr_eq : A.range = A.kerᗮ := by
    rw [← ContinuousLinearMap.IsStarNormal.orthogonal_range hA,
      Submodule.orthogonal_orthogonal_eq_closure, hr.submodule_topologicalClosure_eq]
  let P : H →L[ℂ] H := A.ker.starProjection
  let Q : H →L[ℂ] H := 1 - P
  let D (w : ℂ) : H →L[ℂ] H := A + P - w • Q
  have hp (x : H) : P x ∈ A.ker := A.ker.starProjection_apply_mem x
  have hAp : A * P = 0 := by
    ext x
    exact hp x
  have hP2 : P * P = P := by
    ext x
    exact A.ker.starProjection_mem_subspace_eq_self ⟨P x, hp x⟩
  have hPQ : P * Q = 0 := by simp [Q, mul_sub, hP2]
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hP2]
  have hQ2 : Q * Q = Q := by
    change (1 - P) * Q = Q
    simp [sub_mul, hPQ]
  have hd0 : IsUnit (D 0) := by
    have hb : Function.Bijective (A + P) := bijective_add_kerProjection A hr_eq
    let e : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective (A + P)
      (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
    have he : IsUnit (A + P) := ⟨e.toUnit, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
    simpa [D] using he
  have hopen : IsOpen {w : ℂ | IsUnit (D w)} := by
    have hcont : Continuous D := continuous_const.sub (continuous_id.smul continuous_const)
    exact Units.isOpen.preimage hcont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hd0
  refine ⟨ε, hε, fun w hw hsmall => ?_⟩
  by_contra hw0
  have hd : IsUnit (D w) := hball (by simpa [Metric.mem_ball, dist_zero_right] using hsmall)
  have hprod (a b : ℂ) : (Q - a • P) * (Q - b • P) = Q + (a * b) • P := by
    simp [mul_sub, sub_mul, hQ2, hPQ, hQP, hP2, smul_smul, mul_comm b a]
  have he : IsUnit (Q - w • P) := by
    apply isUnit_iff_exists_and_exists.mpr
    refine ⟨⟨Q - w⁻¹ • P, ?_⟩, ⟨Q - w⁻¹ • P, ?_⟩⟩
    · simp [hprod, mul_inv_cancel₀ hw0, Q]
    · simp [hprod, inv_mul_cancel₀ hw0, Q]
  have hdP : D w * P = P := by
    simp [D, sub_mul, add_mul, hAp, hP2, hQP]
  have hdQ : D w * Q = A - w • Q := by
    change D w * (1 - P) = _
    rw [mul_sub, mul_one, hdP]
    dsimp only [D]
    abel
  have hfactor : D w * (Q - w • P) = A - w • 1 := by
    rw [mul_sub, mul_smul_comm, hdP, hdQ, sub_sub, ← smul_add]
    simp [Q]
  have hu : IsUnit (A - w • 1) := hfactor ▸ hd.mul he
  exact (spectrum.mem_iff.mp hw) (by
    simpa only [Algebra.algebraMap_eq_smul_one, neg_sub] using hu.neg)

omit [CompleteSpace H] in
private theorem mem_spectrum_sub_scalar_iff (T : H →L[ℂ] H) (z w : ℂ) :
    w ∈ spectrum ℂ (T - z • (1 : H →L[ℂ] H)) ↔ w + z ∈ spectrum ℂ T := by
  rw [spectrum.add_mem_iff]
  simp [sub_eq_add_neg, add_comm, Algebra.algebraMap_eq_smul_one]

omit [CompleteSpace H] in
private theorem eigenspace_eq_ker_sub_scalar (T : H →L[ℂ] H) (z : ℂ) :
    Module.End.eigenspace T.toLinearMap z = (T - z • (1 : H →L[ℂ] H)).ker := by
  rw [Module.End.eigenspace_def]
  rfl

private theorem notMem_essentialSpectrum_of_isolated_finite_eigenspace (T : H →L[ℂ] H)
    (hT : IsStarNormal T) (z : ℂ)
    (hiso : ∃ ε : ℝ, 0 < ε ∧ ∀ μ ∈ spectrum ℂ T, dist μ z < ε → μ = z)
    (hfin : FiniteDimensional ℂ (Module.End.eigenspace T.toLinearMap z)) :
    z ∉ T.essentialSpectrum := by
  let A := T - z • (1 : H →L[ℂ] H)
  have hker : FiniteDimensional ℂ A.ker := eigenspace_eq_ker_sub_scalar T z ▸ hfin
  apply (T.notMem_essentialSpectrum_iff_isUnit z).mpr
  apply isUnit_classMap_of_isolated_zero A (isStarNormal_sub_scalar T hT z)
  obtain ⟨ε, hε, h⟩ := hiso
  refine ⟨ε, hε, fun w hw hwε => ?_⟩
  have heq := h (w + z) ((mem_spectrum_sub_scalar_iff T z w).mp hw)
    (by simpa [dist_eq_norm] using hwε)
  exact add_right_cancel (show w + z = 0 + z by simpa only [zero_add] using heq)

private theorem isolated_finite_eigenvalue_of_mem_spectrum_of_notMem_essentialSpectrum
    (T : H →L[ℂ] H) (hT : IsStarNormal T) (z : ℂ)
    (hz : z ∈ spectrum ℂ T) (hess : z ∉ T.essentialSpectrum) :
    Module.End.HasEigenvalue T.toLinearMap z ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ μ ∈ spectrum ℂ T, dist μ z < ε → μ = z) ∧
      FiniteDimensional ℂ (Module.End.eigenspace T.toLinearMap z) := by
  let A := T - z • (1 : H →L[ℂ] H)
  have hA := isStarNormal_sub_scalar T hT z
  obtain ⟨F, hF, c, hc, hb⟩ := exists_boundedBelow_orthogonal_of_notMem_essentialSpectrum T z hess
  have hker := finiteDimensional_ker_of_boundedBelow_orthogonal A F hc hb
  have hr := isClosed_range_of_boundedBelow_orthogonal A F hc hb
  obtain ⟨ε, hε, hε0⟩ := isolated_zero_of_closedRange A hA hr
  refine ⟨?_, ⟨ε, hε, fun μ hμ hdist => ?_⟩, eigenspace_eq_ker_sub_scalar T z ▸ hker⟩
  · rw [Module.End.hasEigenvalue_iff, eigenspace_eq_ker_sub_scalar T z]
    intro hk
    change A.ker = ⊥ at hk
    have hnormal : A.rangeᗮ = A.ker := ContinuousLinearMap.IsStarNormal.orthogonal_range hA
    have hr_eq : A.range = A.kerᗮ := by
      rw [← hnormal, Submodule.orthogonal_orthogonal_eq_closure, hr.submodule_topologicalClosure_eq]
    have hr_top : A.range = ⊤ := by rw [hr_eq, hk, Submodule.bot_orthogonal_eq_top]
    let e := ContinuousLinearEquiv.ofBijective A hk hr_top
    have hu : IsUnit A := ⟨e.toUnit, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
    exact (spectrum.mem_iff.mp hz) (by
      simpa only [A, Algebra.algebraMap_eq_smul_one, neg_sub] using hu.neg)
  · have hm : μ - z ∈ spectrum ℂ A := (mem_spectrum_sub_scalar_iff T z (μ - z)).mpr
      (by simpa only [sub_add_cancel] using hμ)
    exact sub_eq_zero.mp (hε0 (μ - z) hm (by simpa only [dist_eq_norm] using hdist))

/-- **Singular sequences and the essential spectrum.** For a bounded self-adjoint operator
`T` on an arbitrary complex Hilbert space, the following are equivalent: membership in the
spectrum of its class modulo compact operators; existence of unit approximate eigenvectors
converging weakly to zero; existence of unit approximate eigenvectors with no norm-convergent
subsequence; and membership in the spectrum excluding isolated eigenvalues with
finite-dimensional eigenspaces. No separability or infinite-dimensionality is assumed.

The sequence conditions refine the unit-vector criterion in
`MathlibExt.Analysis.InnerProductSpace.NormalApproximateSpectrum.IsApproximateEigenvalue`:
normalization, residual convergence, and the additional condition concern the same sequence.
Weak convergence is tested by scalar products with every fixed vector. Isolation is relative
to the spectrum, and subsequences are indexed by strictly increasing maps.

Sources: Frédéric Paulin, *Compléments de théorie spectrale et d'analyse harmonique*
(2018–2019), §1.6, Proposition 1.48 and Lemma 1.49, pp. 58–60, and E.42(3–4), p. 143,
with its solution, pp. 179–180, for the sequence criteria and discrete spectrum.
For the identification with the quotient by compact operators, see Yuguang Bai,
*Fredholm Operators and Atkinson's Theorem*, Proposition 1 and Theorem 3, which give a
two-sided inverse modulo compact operators on arbitrary Hilbert spaces; see also
Fillmore–Stampfli–Williams, *On the essential numerical range, the essential spectrum,
and a problem of Halmos*, §1, Corollary 1, p. 181, under their separability hypothesis. -/
theorem mem_essentialSpectrum_tfae
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (z : ℂ) :
    List.TFAE [
      z ∈ T.essentialSpectrum,
      ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
        Tendsto (fun n => ‖(T - z • (1 : H →L[ℂ] H)) (x n)‖) atTop (𝓝 0) ∧
        ∀ y : H, Tendsto (fun n => ⟪y, x n⟫_ℂ) atTop (𝓝 0),
      ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
        Tendsto (fun n => ‖(T - z • (1 : H →L[ℂ] H)) (x n)‖) atTop (𝓝 0) ∧
        ∀ (φ : ℕ → ℕ), StrictMono φ →
          ∀ y : H, ¬ Tendsto (x ∘ φ) atTop (𝓝 y),
      z ∈ spectrum ℂ T ∧
        ¬ (Module.End.HasEigenvalue T.toLinearMap z ∧
          (∃ ε : ℝ, 0 < ε ∧
            ∀ μ : ℂ, μ ∈ spectrum ℂ T → dist μ z < ε → μ = z) ∧
          FiniteDimensional ℂ (Module.End.eigenspace T.toLinearMap z))] := by
  tfae_have 1 ↔ 2 := T.mem_essentialSpectrum_iff_exists_singularSequence hT z
  tfae_have 2 → 3 := by
    intro h
    obtain ⟨x, hx, hAx⟩ :=
      T.exists_orthonormal_approximateEigenvectors_of_mem_essentialSpectrum
        hT.isStarNormal (tfae_1_iff_2.mpr h)
    exact ⟨x, hx.norm_eq_one, hAx, not_tendsto_subsequence_of_orthonormal hx⟩
  tfae_have 3 → 1 := by
    rintro ⟨x, hn, ha, h⟩
    by_contra hz
    obtain ⟨φ, hφ, y, hy⟩ := exists_convergent_subsequence_of_notMem_essentialSpectrum
      T z hz x hn ha
    exact h φ hφ y hy
  tfae_have 1 → 4 := by
    intro hz
    refine ⟨AlgHom.spectrum_apply_subset (CalkinAlgebra.classMap (𝕜 := ℂ) (E := H)) T hz, ?_⟩
    rintro ⟨_, hiso, hfin⟩
    exact notMem_essentialSpectrum_of_isolated_finite_eigenspace T hT.isStarNormal z hiso hfin hz
  tfae_have 4 → 1 := by
    rintro ⟨hz, h⟩
    by_contra hess
    exact h (isolated_finite_eigenvalue_of_mem_spectrum_of_notMem_essentialSpectrum
      T hT.isStarNormal z hz hess)
  tfae_finish

end ContinuousLinearMap
