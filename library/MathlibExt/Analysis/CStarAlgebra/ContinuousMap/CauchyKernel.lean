/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Approximation by simple Cauchy kernels on the real line

After passing to a subsequence whose poles all differ from the limit, each fixed pole in the
family is distinct from all but finitely many poles of the converging sequence. Partial
fractions at just two poles therefore show that multiplication by the limiting kernel
preserves the closed linear span. The same holds at the conjugate limit. We apply
Stone–Weierstrass to the multipliers on the one-point compactification, without presupposing
that the linear span is an algebra.
-/

noncomputable section

open Filter Topology OnePoint ZeroAtInfty ComplexConjugate

namespace ZeroAtInftyContinuousMap

private theorem real_sub_pole_ne_zero {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) : (x : ℂ) - z ≠ 0 :=
  sub_ne_zero.mpr (ne_of_apply_ne Complex.im hz.symm)

/-- For a nonreal pole `z`, the Cauchy kernel on the real line is the function
`x ↦ (x - z)⁻¹`, continuous and vanishing at infinity. -/
@[expose] public def cauchyKernel (z : ℂ) (hz : z.im ≠ 0) : C₀(ℝ, ℂ) where
  toFun x := ((x : ℂ) - z)⁻¹
  continuous_toFun := (Complex.continuous_ofReal.sub continuous_const).inv₀
    (fun _ => sub_ne_zero.mpr (ne_of_apply_ne Complex.im hz.symm))
  zero_at_infty' := by
    refine tendsto_inv₀_cobounded.comp (f := fun x : ℝ => (x : ℂ) - z) ?_
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun x => ?_)
      (tendsto_atTop_add_const_right _ (-‖z‖) tendsto_norm_cocompact_atTop)
    simpa only [Complex.norm_real, sub_eq_add_neg] using norm_sub_norm_le (x : ℂ) z

/-- Evaluating the Cauchy kernel at a real argument gives the reciprocal of the argument
minus the nonreal pole. -/
@[simp] public theorem cauchyKernel_apply (z : ℂ) (hz : z.im ≠ 0) (x : ℝ) :
    cauchyKernel z hz x = ((x : ℂ) - z)⁻¹ := rfl

private theorem cauchyKernel_sub {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    cauchyKernel z hz - cauchyKernel w hw = (z - w) • (cauchyKernel z hz * cauchyKernel w hw) := by
  ext x
  change ((x : ℂ) - z)⁻¹ - ((x : ℂ) - w)⁻¹ = (z - w) * (((x : ℂ) - z)⁻¹ * ((x : ℂ) - w)⁻¹)
  rw [inv_sub_inv' (real_sub_pole_ne_zero hz x) (real_sub_pole_ne_zero hw x),
    sub_sub_sub_cancel_left, mul_comm _ (z - w), mul_assoc]

private theorem tendsto_cauchyKernel {z : ℕ → ℂ} {a : ℂ} (hz : ∀ n, (z n).im ≠ 0)
    (ha : a.im ≠ 0) (ht : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun n => cauchyKernel (z n) (hz n)) atTop (𝓝 (cauchyKernel a ha)) := by
  have bound (n : ℕ) : ‖cauchyKernel (z n) (hz n)‖ ≤ |(z n).im|⁻¹ := by
    rw [← norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
    intro x
    change ‖((x : ℂ) - z n)⁻¹‖ ≤ _
    rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr (real_sub_pole_ne_zero (hz n) x))
      (abs_pos.mpr (hz n))]
    simpa using Complex.abs_im_le_norm ((x : ℂ) - z n)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun n => ‖z n - a‖ * (|(z n).im|⁻¹ * ‖cauchyKernel a ha‖)) ?_ ?_
  · intro n
    rw [cauchyKernel_sub, norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _))) (norm_nonneg _)
  · have him := ((Complex.continuous_im.tendsto a).comp ht).abs.inv₀ (abs_ne_zero.mpr ha)
    simpa using (ht.sub_const a).norm.mul (him.mul_const ‖cauchyKernel a ha‖)

variable {U : Set ℂ} (hU : ∀ z ∈ U, z.im ≠ 0)

private theorem cauchyKernel_multiplier {z : ℕ → ℂ} {a : ℂ} (ha : a.im ≠ 0)
    (hz : ∀ n, z n ∈ U) (hne : ∀ n, z n ≠ a) (ht : Tendsto z atTop (𝓝 a)) :
    let V := (Submodule.span ℂ
      (Set.range fun w : U => cauchyKernel w (hU w w.property))).topologicalClosure
    ∀ g : C(OnePoint ℝ, ℂ), g.toZeroAtInfty ∈ V →
      ((cauchyKernel a ha).toOnePoint * g).toZeroAtInfty ∈ V := by
  let k (w : U) := cauchyKernel w (hU w w.property)
  let S := Submodule.span ℂ (Set.range k)
  let V := S.topologicalClosure
  let K := cauchyKernel a ha
  have hm (w : U) : k w ∈ S := Submodule.subset_span (Set.mem_range_self w)
  have hk := tendsto_cauchyKernel (fun n => hU _ (hz n)) ha ht
  have hK : K ∈ V := mem_closure_of_tendsto hk (.of_forall fun n => hm ⟨z n, hz n⟩)
  have hmul : Set.MapsTo (fun f => K * f) (S : Set C₀(ℝ, ℂ)) V := by
    intro f hf
    change K * f ∈ V
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨w, rfl⟩ := hf
      -- Eventually `z n ≠ w`: always if `w = a`, by convergence otherwise. So the two-pole
      -- identity applies eventually.
      apply mem_closure_of_tendsto (hk.mul_const (k w))
      have hev : ∀ᶠ n in atTop, z n ≠ w.val := by
        by_cases hw : a = w.val
        · exact .of_forall fun n => hw ▸ hne n
        · exact ht.eventually_ne hw
      filter_upwards [hev] with n hn
      have h := S.smul_mem (z n - w.val)⁻¹ (S.sub_mem (hm ⟨z n, hz n⟩) (hm w))
      change (z n - w.val)⁻¹ • (cauchyKernel (z n) (hU _ (hz n)) -
        cauchyKernel w (hU w w.property)) ∈ S at h
      rwa [cauchyKernel_sub, inv_smul_smul₀ (sub_ne_zero.mpr hn)] at h
    | zero => rw [mul_zero]; exact V.zero_mem
    | add _ _ _ _ hx hy => rw [mul_add]; exact V.add_mem hx hy
    | smul r _ _ hx => rw [mul_smul_comm]; exact V.smul_mem r hx
  have hmul' := hmul.closure (continuous_const.mul continuous_id)
  rw [S.isClosed_topologicalClosure.closure_eq] at hmul'
  intro _ g hg
  have he : (K.toOnePoint * g).toZeroAtInfty = K * g.toZeroAtInfty + g ∞ • K := by
    ext x
    simp [mul_sub, mul_comm]
  rw [he]
  exact V.add_mem (hmul' hg) (V.smul_mem _ hK)

private theorem continuous_toZeroAtInfty :
    Continuous (fun f : C(OnePoint ℝ, ℂ) => f.toZeroAtInfty) := by
  refine ((ContinuousMap.toZeroAtInftyLinearMap ℝ ℂ ℂ).mkContinuous 2 ?_).continuous
  intro f
  rw [← norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le (by positivity), two_mul]
  intro x
  exact (norm_sub_le (f x) (f ∞)).trans
    (add_le_add (f.norm_coe_le_norm x) (f.norm_coe_le_norm ∞))

/-- Suppose `U` consists of nonreal complex numbers, is closed under conjugation and contains
a sequence `z` converging to a nonreal point `a`, not necessarily in `U`, with `z n ≠ a` for
infinitely many `n` (equivalently, `a` is an accumulation point of `U`). Then the complex
linear span of the functions `x ↦ (x - w)⁻¹` with `w ∈ U` is uniformly dense among continuous
complex-valued functions on the real line vanishing at infinity. The approximants are finite
sums of scalar multiples of simple kernels, without products or higher poles.

The formulation with an injective sequence `z` is the special case where `z n ≠ a` for all but
at most one `n`; repeated poles in `z` are allowed here.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed.
(§1.7, Problem 1.23, p. 61)][teschl2014mathematical] (not read; unverified) -/
public theorem dense_span_cauchyKernel (hc : ∀ w ∈ U, conj w ∈ U) {z : ℕ → ℂ} {a : ℂ}
    (ha : a.im ≠ 0) (hz : ∀ n, z n ∈ U) (hi : ∃ᶠ n in atTop, z n ≠ a)
    (ht : Tendsto z atTop (𝓝 a)) :
    Dense (Submodule.span ℂ (Set.range fun w : U => cauchyKernel w (hU w w.property)) :
      Set C₀(ℝ, ℂ)) := by
  -- Pass to a subsequence whose terms all differ from `a`.
  obtain ⟨φ, hφ, hne⟩ := Filter.extraction_of_frequently_atTop hi
  replace hz : ∀ n, z (φ n) ∈ U := fun n => hz (φ n)
  replace ht : Tendsto (fun n => z (φ n)) atTop (𝓝 a) := ht.comp hφ.tendsto_atTop
  let S := Submodule.span ℂ (Set.range fun w : U => cauchyKernel w (hU w w.property))
  let V := S.topologicalClosure
  let K := (cauchyKernel a ha).toOnePoint
  let A := StarAlgebra.adjoin ℂ {K}
  have hinj : Function.Injective K := by
    intro x y
    induction x using OnePoint.rec <;> induction y using OnePoint.rec
    · exact fun _ => rfl
    · rename_i y
      exact fun h => (inv_ne_zero (real_sub_pole_ne_zero ha y) h.symm).elim
    · rename_i x
      exact fun h => (inv_ne_zero (real_sub_pole_ne_zero ha x) h).elim
    · rename_i x y
      intro h
      exact congrArg (fun t : ℝ => (t : OnePoint ℝ))
        (Complex.ofReal_injective (sub_left_inj.mp (inv_injective h)))
  have hsep : A.SeparatesPoints := fun _ _ h =>
    ⟨_, ⟨K, StarAlgebra.subset_adjoin ℂ {K} (Set.mem_singleton K), rfl⟩, hinj.ne h⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hca : (conj a).im ≠ 0 := by simp [ha]
  have hstar : star K = (cauchyKernel (conj a) hca).toOnePoint := by
    unfold K
    rw [← toOnePoint_star]
    congr 1
    ext x
    simp
  have stable (f : C(OnePoint ℝ, ℂ)) (hf : f ∈ A) :
      ∀ g : C(OnePoint ℝ, ℂ), g.toZeroAtInfty ∈ V → (f * g).toZeroAtInfty ∈ V := by
    change f ∈ (StarAlgebra.adjoin ℂ {K}).toSubalgebra at hf
    rw [StarAlgebra.adjoin_toSubalgebra] at hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      push _ ∈ _ at hf
      rw [star_eq_iff_star_eq] at hf
      obtain rfl | rfl := hf
      · exact cauchyKernel_multiplier hU ha hz hne ht
      · rw [hstar]
        exact cauchyKernel_multiplier hU hca (fun n => hc _ (hz n))
          (fun n h => hne n ((starRingEnd ℂ).injective h))
          ((Complex.continuous_conj.tendsto a).comp ht)
    | algebraMap r =>
      intro g hg
      rw [← Algebra.smul_def, ContinuousMap.toZeroAtInfty_smul]
      exact V.smul_mem r hg
    | add _ _ _ _ hx hy =>
      intro g hg
      rw [add_mul, ContinuousMap.toZeroAtInfty_add]
      exact V.add_mem (hx g hg) (hy g hg)
    | mul _ _ _ _ hx hy =>
      intro g hg
      rw [mul_assoc]
      exact hx _ (hy g hg)
  have hsub : (A : Set C(OnePoint ℝ, ℂ)) ⊆ ContinuousMap.toZeroAtInfty ⁻¹' (V : Set C₀(ℝ, ℂ)) := by
    intro f hf
    have h1 : (1 : C(OnePoint ℝ, ℂ)).toZeroAtInfty = 0 := by ext; simp
    change f.toZeroAtInfty ∈ V
    simpa only [mul_one] using stable f hf 1 (h1.symm ▸ V.zero_mem)
  intro f
  have hf : f.toOnePoint ∈ closure (A : Set C(OnePoint ℝ, ℂ)) := by
    change f.toOnePoint ∈ A.topologicalClosure
    rw [htop]
    exact StarSubalgebra.mem_top
  have h : f.toOnePoint.toZeroAtInfty ∈ V := closure_minimal hsub
    (S.isClosed_topologicalClosure.preimage continuous_toZeroAtInfty) hf
  have he : f.toOnePoint.toZeroAtInfty = f := by ext; simp
  rwa [he] at h

end ZeroAtInftyContinuousMap
