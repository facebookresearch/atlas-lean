/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.Kirszbraun
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
import MathlibExt.Analysis.Convex.Straszewicz
import Mathlib.Analysis.Convex.Mul
import MathlibExt.Analysis.InnerProductSpace.ConvexProjection
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The finite minimax problem in the Kirszbraun–Valentine theorem

We use `kirszbraun_general` to obtain a feasible point for the finite problem. Projecting it
onto the convex hull of the centers gives a feasible comparison point for the minimum there.
This argument uses the extension theorem, not the converse direction of the usual reduction.
-/

namespace MathlibExt.Analysis.InnerProductSpace.KirszbraunWanted

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a nonempty finite family of pairs `(x i, y i)` in a normed additive commutative group,
the maximum over `i` of `‖z - y i‖² - ‖a - x i‖²`. -/
@[expose] public noncomputable def excess {ι : Type*} [Fintype ι] [Nonempty ι]
    (x y : ι → H) (a z : H) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => ‖z - y i‖ ^ 2 - ‖a - x i‖ ^ 2

variable [CompleteSpace H]

open MathlibExt.Analysis.InnerProductSpace.ConvexProjection in
private theorem exists_nonpos_excess {ι : Type*} [Fintype ι] [Nonempty ι] (x y : ι → H)
    (h : ∀ i j, ‖y i - y j‖ ≤ ‖x i - x j‖)
    (hc : IsCompact (convexHull ℝ (Set.range y))) (a : H) :
    ∃ z ∈ convexHull ℝ (Set.range y), excess x y a z ≤ 0 := by
  -- Coincident inputs must give the same output, even when `x` is not injective.
  have fac : Function.FactorsThrough y x := by
    intro i j hij
    have hij' := h i j
    rw [hij, sub_self, norm_zero] at hij'
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hij')
  let f := Function.extend x y (fun _ => 0)
  have he (i : ι) : f (x i) = y i := fac.extend_apply _ _
  have hf : LipschitzOnWith 1 f (Set.range x) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simpa only [he, NNReal.coe_one, one_mul, dist_eq_norm] using h i j
  obtain ⟨g, hg, heq⟩ := kirszbraun_general hf
  have hne := (Set.range_nonempty y).mono (subset_convexHull ℝ (Set.range y))
  have hv := convex_convexHull ℝ (Set.range y)
  let p := convexProjection (convexHull ℝ (Set.range y))
  have hp : LipschitzWith 1 p := lipschitzWith_convexProjection hne hc.isComplete hv
  refine ⟨p (g a), convexProjection_mem hne hc.isComplete hv _, Finset.sup'_le _ _ ?_⟩
  intro i _
  have hi : p (g (x i)) = y i := by
    rw [← heq (Set.mem_range_self i), he]
    exact convexProjection_eq_self_of_mem hne hc.isComplete hv
      (subset_convexHull ℝ (Set.range y) (Set.mem_range_self i))
  apply sub_nonpos.mpr
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hl := (hp.comp hg).dist_le_mul a (x i)
  simpa only [Function.comp_apply, hi, one_mul, NNReal.coe_one, dist_eq_norm] using hl

/-- **Finite Kirszbraun minimax lemma.** For a nonempty finite family of pairs `(x i, y i)`
in a real Hilbert space, suppose that each distance between the `y i` is at most the
corresponding distance between the `x i`. The convex hull of the `y i` is compact. For every
`a`, the maximum squared excess `excess x y a` is continuous and convex on the whole space.
It attains a minimum of value at most zero on the hull at a point in every closed ball with
center `y i` and radius `‖x i - a‖`. -/
public theorem finite_minimax {J : Type*} [Fintype J] [Nonempty J] (x y : J → H)
    (h : ∀ i j, ‖y i - y j‖ ≤ ‖x i - x j‖) :
    IsCompact (convexHull ℝ (Set.range y)) ∧ ∀ a : H,
      Continuous (excess x y a) ∧ ConvexOn ℝ Set.univ (excess x y a) ∧
      ∃ z ∈ convexHull ℝ (Set.range y), IsMinOn (excess x y a) (convexHull ℝ (Set.range y)) z ∧
        excess x y a z ≤ 0 ∧ ∀ i, z ∈ Metric.closedBall (y i) ‖x i - a‖ := by
  -- Only the span of the centers has to be finite-dimensional.
  have hc : IsCompact (convexHull ℝ (Set.range y)) := by
    let V := Submodule.span ℝ (Set.range y)
    let v : J → V := fun i => ⟨y i, Submodule.subset_span (Set.mem_range_self i)⟩
    have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
    have hv := MathlibExt.Analysis.Convex.Straszewicz.IsCompact.convexHull_of_compact
      (Set.finite_range v).isCompact
    have hi := hv.image V.subtypeL.continuous
    change IsCompact (V.subtype '' convexHull ℝ (Set.range v)) at hi
    rw [LinearMap.image_convexHull, ← Set.range_comp] at hi
    exact hi
  refine ⟨hc, fun a => ?_⟩
  have ht : Continuous (excess x y a) := by
    unfold excess
    apply Continuous.finset_sup'_apply
    intro i _
    fun_prop
  have hv : ConvexOn ℝ Set.univ (excess x y a) := by
    have term (i : J) : ConvexOn ℝ Set.univ (fun z => ‖z - y i‖ ^ 2 - ‖a - x i‖ ^ 2) := by
      simp_rw [← dist_eq_norm]
      exact ((convexOn_univ_dist (y i)).pow (fun _ _ => dist_nonneg) 2).sub
        (concaveOn_const _ convex_univ)
    refine ⟨convex_univ, fun u hu v hv r s hr hs hrs => ?_⟩
    apply Finset.sup'_le
    intro i hi
    apply ((term i).2 hu hv hr hs hrs).trans
    have hle (z : H) : ‖z - y i‖ ^ 2 - ‖a - x i‖ ^ 2 ≤ excess x y a z :=
      Finset.le_sup' (fun j => ‖z - y j‖ ^ 2 - ‖a - x j‖ ^ 2) hi
    exact add_le_add (smul_le_smul_of_nonneg_left (hle u) hr)
      (smul_le_smul_of_nonneg_left (hle v) hs)
  obtain ⟨w, hw, hw'⟩ := exists_nonpos_excess x y h hc a
  obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn ⟨w, hw⟩ ht.continuousOn
  have hle := (hmin hw).trans hw'
  refine ⟨ht, hv, z, hz, hmin, hle, fun i => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev (x i)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact sub_nonpos.mp ((Finset.le_sup' (fun j => ‖z - y j‖ ^ 2 - ‖a - x j‖ ^ 2)
    (Finset.mem_univ i)).trans hle)

end MathlibExt.Analysis.InnerProductSpace.KirszbraunWanted
