/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.MixedAffine
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling exact-order Sobolev seminorms

We evaluate mixed derivatives of a test function before and after transport. A chain rule
step replaces one reference derivative by a linear combination of target derivatives.
Bounding each coefficient by the operator norm gives a factor of at most d per step.

See J.-L. Guermond, *Local interpolation on affine meshes*, M661 (Fall 2015), Chapter 5,
Lemma 5.6, equations (5.6a)–(5.6b), pp. 61–62,
https://people.tamu.edu/~guermond/M661_FALL_2015/chap5.pdf.
-/

@[expose] public section

namespace MathlibExt.Analysis.ShapeRegularAffineScalingWanted

open MeasureTheory
open TestFunction (affineHomeomorph)
open scoped ENNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E mixedDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev (weakDerivNorm multiIndices MemSobolevOn sobolevNorm)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

/-- The sum of the weak derivative norms for multi-indices of exact order m. -/
noncomputable def sobolevSeminorm {d : ℕ} (m : ℕ) (p : ℝ≥0∞) (U : Set (E d))
    (v : E d → ℝ) : ℝ≥0∞ :=
  ∑ α ∈ (multiIndices d m).filter (fun α => ∑ i, α i = m),
    weakDerivNorm U p α v

variable {d : ℕ} {U V : Set (E d)} {p : ℝ≥0∞} {e : E d ≃L[ℝ] E d} {b : E d}
  {v : E d → ℝ}

noncomputable section

private lemma mem_multiIndices {α : Fin d → ℕ} {m : ℕ} (h : ∑ i, α i ≤ m) :
    α ∈ multiIndices d m := by
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, h⟩
  exact Nat.lt_succ_of_le ((Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans h)

private lemma weakDerivNorm_le_exact (V : Set (E d)) (p : ℝ≥0∞) (v : E d → ℝ)
    (γ : Fin d → ℕ) :
    weakDerivNorm V p γ v ≤ sobolevSeminorm (∑ j, γ j) p V v :=
  Finset.single_le_sum (f := fun β => weakDerivNorm V p β v) (fun _ _ => zero_le)
    (Finset.mem_filter.mpr ⟨mem_multiIndices le_rfl, rfl⟩)

/-- Action on a reference test function after transferring the derivatives indexed by γ. -/
private def action (e : E d ≃L[ℝ] E d) (b : E d) (V : Set (E d)) (v : E d → ℝ)
    (α γ : Fin d → ℕ) (ψ : E d → ℝ) : ℝ :=
  (volumeFactor e).toReal *
    ∫ y in V, v y * mixedDeriv γ (mixedDeriv α ψ ∘ (affineHomeomorph e b).symm) y

private lemma action_initial (hV : IsCompact V) (h : Set.BijOn (affineHomeomorph e b) U V)
    (v : E d → ℝ) (α : Fin d → ℕ) :
    action e b V v α 0 = fun ψ => ∫ x in U, (v ∘ affineHomeomorph e b) x * mixedDeriv α ψ x := by
  funext ψ
  unfold action
  rw [mixed_zero, ← integral_affine hV h (fun y =>
    v y * (mixedDeriv α ψ ∘ (affineHomeomorph e b).symm) y)]
  simp

private lemma action_final (hV : IsCompact V) (hp : 1 ≤ p)
    (h : Set.BijOn (affineHomeomorph e b) U V)
    (hv : MemLp v p (volume.restrict V)) (γ : Fin d → ℕ) :
    representationNorm U p (∑ j, γ j) (action e b V v 0 γ) ≤
      volumeFactor e ^ p.toReal⁻¹ * sobolevSeminorm (∑ j, γ j) p V v := by
  refine le_trans ?_ (mul_le_mul_right (weakDerivNorm_le_exact V p v γ) _)
  rw [weakDerivNorm_eq_representationNorm hV hp hv γ]
  apply representationNorm_affine hV h
  intro ψ _
  simp [action, mixed_zero]

private lemma action_step (hV : IsCompact V) (hp : 1 ≤ p) (hv : MemLp v p (volume.restrict V))
    (e : E d ≃L[ℝ] E d) (b : E d) (α γ : Fin d → ℕ) (i : Fin d)
    (ψ : E d → ℝ) (hψ : IsTestFunctionOn U ψ) :
    action e b V v (α + Pi.single i 1) γ ψ =
      ∑ j, affineEntry e i j * action e b V v α (γ + Pi.single j 1) ψ := by
  let φ := mixedDeriv α ψ ∘ (affineHomeomorph e b).symm
  have hφ : ContDiff ℝ ∞ φ := (smooth_mixed hψ.1 α).comp (contDiff_affine_symm e b)
  let g (j : Fin d) (y : E d) := v y * mixedDeriv (γ + Pi.single j 1) φ y
  have hg (j : Fin d) : IntegrableOn (g j) V :=
    (integrableOn_of_memLp hV hp hv).mul_continuousOn
      (smooth_mixed hφ _).continuous.continuousOn hV
  unfold action
  rw [mixed_affine_step e b i α γ hψ.1]
  have hmul (y : E d) :
      v y * (∑ j, affineEntry e i j * mixedDeriv (γ + Pi.single j 1) φ y) =
        ∑ j, affineEntry e i j * g j y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  change (volumeFactor e).toReal * (∫ y in V, v y *
    (∑ j, affineEntry e i j * mixedDeriv (γ + Pi.single j 1) φ y)) = _
  simp_rw [hmul]
  rw [integral_finsetSum _ (f := fun j y => affineEntry e i j * g j y)
    (fun j _ => (hg j).const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]
  exact mul_left_comm _ _ _

private lemma action_bound (hU : IsCompact U) (hV : IsCompact V) (hp : 1 ≤ p)
    (h : Set.BijOn (affineHomeomorph e b) U V) (hv : MemLp v p (volume.restrict V))
    (m : ℕ) (α γ : Fin d → ℕ) (hm : (∑ i, α i) + (∑ j, γ j) = m) :
    representationNorm U p m (action e b V v α γ) ≤
      (d * ENNReal.ofReal ‖e.toContinuousLinearMap‖) ^ (∑ i, α i) *
        volumeFactor e ^ p.toReal⁻¹ * sobolevSeminorm m p V v := by
  induction α using multiIndex_induction generalizing γ with
  | hzero =>
    have heq : ∑ j, γ j = m := by simpa using hm
    subst m
    simpa using action_final hV hp h hv γ
  | hstep β i ih =>
    rw [order_single] at hm ⊢
    let r := ENNReal.ofReal ‖e.toContinuousLinearMap‖
    let T := (d * r) ^ (∑ j, β j) * volumeFactor e ^ p.toReal⁻¹ * sobolevSeminorm m p V v
    have hstep (j : Fin d) :
        representationNorm U p m (action e b V v β (γ + Pi.single j 1)) ≤ T := by
      apply ih
      rw [order_single]
      exact (by omega)
    refine (representationNorm_sum hU hp Finset.univ (affineEntry e i)
      (fun j => action e b V v β (γ + Pi.single j 1)) (action_step hV hp hv e b β γ i)).trans ?_
    calc
      _ ≤ ∑ _j : Fin d, r * T := by
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul' (ENNReal.ofReal_le_ofReal (affineEntry_le e i j)) (hstep j)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
        dsimp [T, r]
        ac_rfl

/-- Each order-m weak derivative of the pullback is controlled by the order-m seminorm. -/
lemma weakDerivNorm_affine (hU : IsCompact U) (hV : IsCompact V) (hp : 1 ≤ p)
    (h : Set.BijOn (affineHomeomorph e b) U V) (hv : MemLp v p (volume.restrict V))
    (α : Fin d → ℕ) :
    weakDerivNorm U p α (v ∘ affineHomeomorph e b) ≤
      (d * ENNReal.ofReal ‖e.toContinuousLinearMap‖) ^ (∑ i, α i) *
        volumeFactor e ^ p.toReal⁻¹ * sobolevSeminorm (∑ i, α i) p V v := by
  rw [weakDerivNorm_eq_representationNorm hU hp (memLp_affine hV h hv) α,
    ← action_initial hV h v α]
  exact action_bound hU hV hp h hv _ α 0 (by simp)

/-- The number of order-m multi-indices times the maximal number of terms per expansion. -/
def scalingConstant (d m : ℕ) : ℝ :=
  (((multiIndices d m).filter (fun α => ∑ i, α i = m)).card : ℝ) * (d : ℝ) ^ m

lemma scalingConstant_nonneg (d m : ℕ) : 0 ≤ scalingConstant d m := by
  unfold scalingConstant
  positivity

/-- Sum the weak derivative estimates at exact order m. -/
lemma sobolevSeminorm_affine (hU : IsCompact U) (hV : IsCompact V) (hp : 1 ≤ p)
    (h : Set.BijOn (affineHomeomorph e b) U V) (hv : MemLp v p (volume.restrict V)) (m : ℕ) :
    sobolevSeminorm m p U (v ∘ affineHomeomorph e b) ≤
      ENNReal.ofReal (scalingConstant d m) * (ENNReal.ofReal ‖e.toContinuousLinearMap‖) ^ m *
        volumeFactor e ^ p.toReal⁻¹ * sobolevSeminorm m p V v := by
  let s := (multiIndices d m).filter (fun α => ∑ i, α i = m)
  calc
    _ ≤ ∑ _α ∈ s, (d * ENNReal.ofReal ‖e.toContinuousLinearMap‖) ^ m *
        volumeFactor e ^ p.toReal⁻¹ * sobolevSeminorm m p V v := by
      apply Finset.sum_le_sum
      intro α hα
      have horder : ∑ i, α i = m := (Finset.mem_filter.mp hα).2
      simpa only [horder] using weakDerivNorm_affine hU hV hp h hv α
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
      unfold scalingConstant
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      simp only [s, mul_assoc]

private lemma seminorm_lt_top {m n : ℕ} (hv : MemSobolevOn m p V v) (hn : n ≤ m) :
    sobolevSeminorm n p V v < ⊤ := by
  refine lt_of_le_of_lt ?_ hv.2
  unfold sobolevSeminorm sobolevNorm
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro α hα
    have horder : ∑ i, α i = n := (Finset.mem_filter.mp hα).2
    exact mem_multiIndices (horder.le.trans hn)
  · exact fun _ _ _ => zero_le

/-- Membership is preserved at every order up to m, including p equal to infinity. -/
lemma memSobolevOn_affine (hU : IsCompact U) (hV : IsCompact V) (hp : 1 ≤ p)
    (h : Set.BijOn (affineHomeomorph e b) U V) {m : ℕ} (hv : MemSobolevOn m p V v) :
    MemSobolevOn m p U (v ∘ affineHomeomorph e b) := by
  refine ⟨memLp_affine hV h hv.1, ENNReal.sum_lt_top.mpr ?_⟩
  intro α hα
  have horder : ∑ i, α i ≤ m := (Finset.mem_filter.mp hα).2
  refine lt_of_le_of_lt (weakDerivNorm_affine hU hV hp h hv.1 α)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) (seminorm_lt_top hv horder))
  · exact ENNReal.pow_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (volumeFactor_ne_top e)

end

end MathlibExt.Analysis.ShapeRegularAffineScalingWanted
