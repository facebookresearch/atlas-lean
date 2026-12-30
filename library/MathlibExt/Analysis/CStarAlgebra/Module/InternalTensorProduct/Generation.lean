/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.Module.Generation
public import MathlibExt.Analysis.CStarAlgebra.Module.Compact
public import MathlibExt.Analysis.CStarAlgebra.Module.InternalTensorProduct.Bounds
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Countable generation of coefficient base-change models

The same internal-tensor model supplies its pure map, Gram formula and dense
span. Only the target opposite order is required to be star-compatible: each
generator's pure vectors are approximated by right multiples of pure vectors,
using a continuous functional calculus regularisation of the image of its Gram
element. The target coefficient self-module need not be countably generated.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open scoped CStarModule.Right RightActions

namespace CStarModule.InternalTensorProduct.IsModel

universe uB₁ uB₂ uE uX

variable {B₁ : Type uB₁} {B₂ : Type uB₂} {E : Type uE} {X : Type uX}
variable [NonUnitalCStarAlgebra B₁] [PartialOrder B₁ᵐᵒᵖ]
variable [NonUnitalCStarAlgebra B₂] [PartialOrder B₂ᵐᵒᵖ] [StarOrderedRing B₂ᵐᵒᵖ]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B₁ᵐᵒᵖ E]
  [CStarModule B₁ᵐᵒᵖ E] [CompleteSpace E]
variable [NormedAddCommGroup X] [NormedSpace ℂ X] [SMul B₂ᵐᵒᵖ X]
  [CStarModule B₂ᵐᵒᵖ X] [CompleteSpace X]
variable {g : B₁ →⋆ₙₐ[ℂ] B₂} {pure : E → B₂ → X}

/-- Let `E'` and `X'` be complex modules carrying topologies, let `L : E' →L[ℂ] X'` be a
continuous complex-linear map, let `A ⊆ E'` be a set whose complex linear span is dense in `E'`,
and let `S` be a closed complex submodule of `X'`. If `L a ∈ S` for every `a ∈ A`, then
`L x ∈ S` for every `x ∈ E'`. -/
private lemma mem_of_dense_span_of_mapsTo {E' X' : Type*} [AddCommGroup E'] [Module ℂ E']
    [TopologicalSpace E'] [AddCommGroup X'] [Module ℂ X'] [TopologicalSpace X'] (A : Set E')
    (hA : Dense (Submodule.span ℂ A : Set E')) (L : E' →L[ℂ] X') (S : Submodule ℂ X')
    (hS : IsClosed (S : Set X')) (h : ∀ a ∈ A, L a ∈ S) (x : E') : L x ∈ S :=
  hA.induction (fun _ hy => Submodule.span_le (p := S.comap L.toLinearMap) |>.mpr h hy)
    (hS.preimage L.continuous) x

/-- The regularising function `s ↦ s² / (s² + t)`. -/
private def reg (t : ℝ) (s : ℝ) : ℝ := s ^ 2 / (s ^ 2 + t)

private theorem continuous_reg {t : ℝ} (ht : 0 < t) : Continuous (reg t) := by
  unfold reg
  exact (continuous_pow 2).div ((continuous_pow 2).add continuous_const)
    fun s => (add_pos_of_nonneg_of_pos (sq_nonneg s) ht).ne'

private theorem reg_zero (t : ℝ) : reg t 0 = 0 := by simp [reg]

private theorem scalar_bound {t : ℝ} (ht : 0 < t) (s : ℝ) :
    ‖(s - reg t s * s) - (s - reg t s * s) * reg t s‖ ≤ Real.sqrt t / 2 := by
  set u := Real.sqrt t with hu
  have hu0 : 0 < u := Real.sqrt_pos.mpr ht
  have htu : t = u ^ 2 := (Real.sq_sqrt ht.le).symm
  have hden : 0 < s ^ 2 + t := by positivity
  have hval : (s - reg t s * s) - (s - reg t s * s) * reg t s =
      s * t ^ 2 / (s ^ 2 + t) ^ 2 := by
    unfold reg
    field_simp
    ring
  rw [hval, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos ht 2),
    abs_of_pos (pow_pos hden 2), div_le_iff₀ (pow_pos hden 2)]
  set a := |s|
  have ha : 0 ≤ a := abs_nonneg s
  have hs2 : s ^ 2 = a ^ 2 := (sq_abs s).symm
  rw [hs2, htu]
  have key : 0 ≤ a ^ 4 + a ^ 2 * u ^ 2 + u ^ 2 * (u - a) ^ 2 := by positivity
  nlinarith [mul_nonneg hu0.le key]

section Main

variable (g pure)

/-- For x ∈ E, e ∈ B₂ and t > 0, the pure vector pure(x,e) is within ‖e‖·√(√t/2) of the right
multiple of pure(x,w) by e, where w regularises g(⟨x,x⟩) by s ↦ s²/(s²+t). -/
private theorem approx (hX : CStarModule.InternalTensorProduct.IsModel
      ((CStarModule.AdjointableOperator.leftRegular (B := B₂)).comp g) pure)
    (x : E) (e : B₂) {t : ℝ} (ht : 0 < t) :
    ‖pure x e - pure x (cfcₙ (reg t) (g (rightInner (B := B₁) x x))) <• e‖ ^ 2 ≤
      ‖e‖ * (Real.sqrt t / 2) * ‖e‖ := by
  set h : B₂ := g (rightInner (B := B₁) x x)
  set w : B₂ := cfcₙ (reg t) h
  have hsa : IsSelfAdjoint h := by
    change star (g (rightInner (B := B₁) x x)) = g (rightInner (B := B₁) x x)
    rw [← map_star, CStarModule.star_rightInner]
  have hw : star w = w := (cfcₙ_predicate (reg t) h : IsSelfAdjoint w).star_eq
  have hc := (continuous_reg ht).continuousOn (s := quasispectrum ℝ h)
  have h0 := reg_zero t
  -- linearity in the second slot
  let L : B₂ →ₗ[ℂ] X :=
    { toFun := pure x
      map_add' := hX.2.1 x
      map_smul' := fun c y => hX.2.2.2.1 c x y }
  have hright : pure x w <• e = pure x (w * e) := by
    rw [← hX.2.2.2.2.2.1 x w e, CStarModule.Right.right_smul_self]
  have hsub : pure x e - pure x (w * e) = pure x (e - w * e) :=
    (map_sub L e (w * e)).symm
  -- the cfc identity
  let G : ℝ → ℝ := fun s => s - reg t s * s
  have hGc : ContinuousOn G (quasispectrum ℝ h) :=
    (continuous_id.sub ((continuous_reg ht).mul continuous_id)).continuousOn
  have hG0 : G 0 = 0 := by simp [G, reg_zero]
  have hG : cfcₙ G h = h - w * h := by
    change cfcₙ (fun s => s - reg t s * s) h = h - w * h
    rw [cfcₙ_sub (fun s => s) (fun s => reg t s * s) h continuousOn_id rfl
        ((continuous_reg ht).mul continuous_id).continuousOn (by simp [reg_zero]),
      cfcₙ_mul (reg t) (fun s => s) h hc h0 continuousOn_id rfl, cfcₙ_id' ℝ h]
  have hF : cfcₙ (fun s => G s - G s * reg t s) h = h - w * h - h * w + w * h * w := by
    rw [cfcₙ_sub G (fun s => G s * reg t s) h hGc hG0 (hGc.mul hc) (by simp [hG0]),
      cfcₙ_mul G (reg t) h hGc hG0 hc h0, hG]
    noncomm_ring
  have hnorm : ‖cfcₙ (fun s => G s - G s * reg t s) h‖ ≤ Real.sqrt t / 2 :=
    norm_cfcₙ_le fun s _ => scalar_bound ht s
  rw [hright, hsub, ← CStarModule.norm_rightInner_self (B := B₂), hX.2.2.2.2.2.2.1]
  simp only [NonUnitalStarAlgHom.comp_apply, CStarModule.AdjointableOperator.leftRegular_apply,
    CStarModule.Right.rightInner_self]
  have halg : star (e - w * e) * (h * (e - w * e)) =
      star e * (h - w * h - h * w + w * h * w) * e := by
    rw [star_sub, star_mul, hw]
    noncomm_ring
  change ‖star (e - w * e) * (h * (e - w * e))‖ ≤ _
  rw [halg, ← hF]
  calc
    ‖star e * cfcₙ (fun s => G s - G s * reg t s) h * e‖ ≤
        ‖star e‖ * ‖cfcₙ (fun s => G s - G s * reg t s) h‖ * ‖e‖ := by
      refine (norm_mul_le _ _).trans ?_
      gcongr
      exact norm_mul_le _ _
    _ ≤ ‖e‖ * (Real.sqrt t / 2) * ‖e‖ := by
      rw [norm_star]
      gcongr

end Main

/--
Let B₁ and B₂ be possibly nonunital complex C*-algebras, each with a partial order on its
opposite algebra, the order on B₂ᵐᵒᵖ being star-compatible; the order on B₁ᵐᵒᵖ need not be
(the case where both orders are star-compatible is the special case). Let E and X be complete
normed right inner-product modules over B₁ and B₂, respectively, with compatible complex
normed-space structures. Let g : B₁ → B₂ be a nonunital complex star homomorphism, and suppose
pure : E × B₂ → X satisfies the internal-tensor laws for the left multiplication representation
induced by g and has dense complex-linear span.

If E is countably generated over B₁, then X is countably generated over B₂.
-/
theorem countablyGenerated_baseChange
    (hX : CStarModule.InternalTensorProduct.IsModel
      ((CStarModule.AdjointableOperator.leftRegular (B := B₂)).comp g) pure)
    (hE : CStarModule.IsCountablyGenerated (B := B₁) (E := E)) :
    CStarModule.IsCountablyGenerated (B := B₂) (E := X) := by
  classical
  rcases hE with ⟨s, hs⟩
  let tk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have htk (k : ℕ) : 0 < tk k := by positivity
  let z : ℕ → X := fun m =>
    pure (s m.unpair.1) (cfcₙ (reg (tk m.unpair.2)) (g (rightInner (B := B₁)
      (s m.unpair.1) (s m.unpair.1))))
  let T : Submodule ℂ X := Submodule.span ℂ
    (Set.range fun p : ℕ × B₂ => z p.1 <• p.2)
  let S : Submodule ℂ X := T.topologicalClosure
  have hSclosed : IsClosed (S : Set X) := T.isClosed_topologicalClosure
  have hbalance (x : E) (b : B₁) (d : B₂) :
      pure (x <• b) d = pure x (g b * d) := by
    simpa only [NonUnitalStarAlgHom.comp_apply,
      CStarModule.AdjointableOperator.leftRegular_apply] using
        hX.2.2.2.2.1 x b d
  have hgen (n : ℕ) (e : B₂) : pure (s n) e ∈ S := by
    change pure (s n) e ∈ closure (T : Set X)
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := ε ^ 2 / (‖e‖ ^ 2 + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (pow_pos hδ 2)
    have hk' : Real.sqrt (tk k) < δ := by
      rw [Real.sqrt_lt' hδ]
      exact hk
    refine ⟨z (Nat.pair n k) <• e, Submodule.subset_span ⟨(Nat.pair n k, e), rfl⟩, ?_⟩
    have hb := approx g pure hX (s n) e (htk k)
    simp only [z, Nat.unpair_pair]
    rw [dist_eq_norm]
    have hsq : ‖pure (s n) e - pure (s n) (cfcₙ (reg (tk k))
        (g (rightInner (B := B₁) (s n) (s n)))) <• e‖ ^ 2 < ε ^ 2 := by
      refine hb.trans_lt ?_
      have he : 0 ≤ ‖e‖ ^ 2 := by positivity
      have h1 : ‖e‖ * (Real.sqrt (tk k) / 2) * ‖e‖ = ‖e‖ ^ 2 * Real.sqrt (tk k) / 2 := by ring
      rw [h1]
      have h2 : ‖e‖ ^ 2 * Real.sqrt (tk k) ≤ ‖e‖ ^ 2 * δ :=
        mul_le_mul_of_nonneg_left hk'.le he
      have h3 : ‖e‖ ^ 2 * δ < ε ^ 2 := by
        simp only [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [pow_pos hε 2]
      linarith [pow_pos hε 2]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp hsq
  have hpure (x : E) (d : B₂) : pure x d ∈ S := by
    have hL : hX.pureLeftCLM d x ∈ S := by
      refine mem_of_dense_span_of_mapsTo _ hs (hX.pureLeftCLM d) S hSclosed ?_ x
      rintro _ ⟨⟨n, b⟩, rfl⟩
      rw [CStarModule.InternalTensorProduct.IsModel.pureLeftCLM_apply hX _ d]
      change pure (s n <• b) d ∈ S
      rw [hbalance]
      exact hgen n (g b * d)
    simpa only [CStarModule.InternalTensorProduct.IsModel.pureLeftCLM_apply] using hL
  have hStop : S = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    refine mem_of_dense_span_of_mapsTo _ hX.2.2.2.2.2.2.2 (ContinuousLinearMap.id ℂ X) S
      hSclosed ?_ x
    rintro _ ⟨⟨e, d⟩, rfl⟩
    exact hpure e d
  exact ⟨z, Submodule.dense_iff_topologicalClosure_eq_top.mpr hStop⟩

end CStarModule.InternalTensorProduct.IsModel
