/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.CompactGeneration
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.LocallyConstant.Basic

/-! # Compact generation can change the homotopy type even for a Hausdorff space -/

open Set Topology CompactCoherentification
open scoped unitInterval Topology.Homotopy CompactCoherentification
noncomputable section
namespace CompactGenerationTest

-- Every point but the apex is isolated. A neighborhood of the apex omits only
-- countably many points. There are uncountably many isolated points.
private inductive Fort where
  | apex
  | dot (r : ℝ)

private instance instFortTopology : TopologicalSpace Fort where
  IsOpen S := Fort.apex ∈ S → Sᶜ.Countable
  isOpen_univ := by simp
  isOpen_inter U V hu hv h := by rw [compl_inter]; exact (hu h.1).union (hv h.2)
  isOpen_sUnion S h ha := by
    obtain ⟨U, hU, hu⟩ := mem_sUnion.mp ha
    exact (h U hU hu).mono (compl_subset_compl.mpr (subset_sUnion_of_mem hU))

private theorem isolated {x : Fort} (hx : x ≠ .apex) : IsOpen ({x} : Set Fort) :=
  fun h ↦ (hx (show Fort.apex = x from h).symm).elim

private theorem closedCountable {S : Set Fort} (h : S.Countable) : IsClosed S :=
  isOpen_compl_iff.mp (show IsOpen Sᶜ from fun _ ↦ by simpa only [compl_compl] using h)

private instance instFortT2 : T2Space Fort where
  t2 x y h := by
    by_cases hx : x = .apex
    · have hy : y ≠ .apex := fun e ↦ h (hx.trans e.symm)
      exact ⟨{y}ᶜ, {y},(closedCountable (countable_singleton y)).isOpen_compl, isolated hy,
        h, rfl, disjoint_compl_left⟩
    · exact ⟨{x}, {x}ᶜ, isolated hx,(closedCountable (countable_singleton x)).isOpen_compl,
        rfl, Ne.symm h, disjoint_compl_right⟩

private theorem compact_finite {K : Set Fort} (hc : IsCompact K) : K.Finite := by
  by_contra hi
  obtain ⟨S, hS, hcS, hiS⟩ := (show K.Infinite from hi).exists_subset_countable_infinite
  have compactS := hc.of_isClosed_subset (closedCountable hcS) hS
  exact hiS (compactS.finite (isDiscrete_iff_forall_mem_exists_isClosed.mpr
    (fun T hT ↦ ⟨T, closedCountable (hcS.mono hT), inter_eq_left.mpr hT⟩)))

private instance instFortRefinementDiscrete : DiscreteTopology (𝐤Fort) := by
  apply discreteTopology_iff_forall_isOpen.mpr; intro S
  apply CompactCoherentification.isOpen_iff.mpr; intro K hK
  have : Finite K := (compact_finite hK).to_subtype
  exact isOpen_discrete _

private theorem apex_not_open : ¬ IsOpen ({Fort.apex} : Set Fort) := by
  intro h
  have hc : ({Fort.apex}ᶜ : Set Fort).Countable := h rfl
  apply Cardinal.not_countable_real
  apply (hc.preimage (f := Fort.dot) (fun _ _ e ↦ Fort.dot.inj e)).mono
  exact fun x _ h ↦ Fort.noConfusion (show Fort.dot x = .apex from h)

-- Every path lifts through the discrete refinement and so has equal endpoints.
private theorem eq_of_path {a b : Fort} (p : Path a b) : a = b := by
  let f : C(I, 𝐤Fort) := ⟨CompactCoherentification.mk Fort ∘ p,
    continuous_mk_comp_iff_of_compactSpace.mpr p.continuous⟩
  have e := ((IsLocallyConstant.iff_continuous _).mpr f.continuous).apply_eq_of_preconnectedSpace
    (0 : I) 1
  exact p.source.symm.trans (((CompactCoherentification.mk Fort).injective e).trans p.target)

-- Not even a different homotopy equivalence can exist. A homotopy equivalence with
-- a discrete space would have to be a homeomorphism, since the homotopy tracks are constant.
example : MathlibExt.AlgebraicGeometry.SimplicialDerivedModels.IsWeakHomotopyEquivalence
    (TopCat.ofHom (CompactCoherentification.forget Fort)) ∧
    ¬ Nonempty (ContinuousMap.HomotopyEquiv (𝐤Fort) Fort) := by
  refine ⟨isWeakHomotopyEquivalence_forget Fort, ?_⟩
  rintro ⟨e⟩; apply apex_not_open
  have right (y : Fort) : e (e.symm y) = y := eq_of_path (e.right_inv.some.evalAt y)
  have hinj : Function.Injective e.symm := Function.LeftInverse.injective right
  have eq : e.symm ⁻¹' {e.symm Fort.apex} = {Fort.apex} := by
    ext x; exact hinj.eq_iff
  exact eq ▸ (isOpen_discrete _).preimage e.symm.continuous

-- A four-turn loop in the product with a circle retains its winding under the
-- fundamental-group comparison and the projection to the circle.
private instance instFactPosOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

example : ∃ (x : 𝐤(Fort × AddCircle (1 : ℝ))) (q : FundamentalGroup _ x),
    AddCircle.windingNumber (FundamentalGroup.map .snd _ (fundamentalGroupEquiv x q)) = 4 := by
  let j : C(AddCircle (1 : ℝ), Fort × AddCircle (1 : ℝ)) :=
    (ContinuousMap.const _ Fort.apex).prodMk (.id _)
  let a := ((0 : ℝ) : AddCircle (1 : ℝ))
  let x := CompactCoherentification.mk _ (j a)
  let loop := AddCircle.zsmulLoop 1 0 4
  let z := FundamentalGroup.map j a (FundamentalGroup.fromPath (.mk loop))
  have eq : CompactCoherentification.forget _ x = j a := forget_mk _
  have wind (y : Fort × AddCircle (1 : ℝ)) (ey : y = j a) :
      AddCircle.windingNumber (FundamentalGroup.map .snd y (ey.symm ▸ z)) = 4 := by
    subst y; exact AddCircle.windingNumber_zsmulLoop 0 4
  let b : FundamentalGroup _ (CompactCoherentification.forget _ x) := eq.symm ▸ z
  obtain ⟨q, hq⟩ := (fundamentalGroupEquiv x).surjective b
  refine ⟨x, q, ?_⟩; rw [hq]; exact wind _ eq

-- Lifting a nonconstant singular one-simplex retains its barycentric coordinates,
-- including off the vertices. Its image is not collapsed by the comparison.
example (t : Convexity.StdSimplex ℝ (Fin 2)) :
    let n := Opposite.op (SimplexCategory.mk 1)
    let a := ((TopCat.of ℝ).toSSetObjEquiv n).symm
      (⟨fun x ↦ x.weights 0, by fun_prop⟩ : C(Convexity.StdSimplex ℝ (Fin 2), ℝ))
    (TopCat.of (𝐤ℝ)).toSSetObjEquiv n ((singularIso ℝ).inv.app n a) t =
      CompactCoherentification.mk ℝ (t.weights 0) := by
  dsimp only; rw [singularIso_inv_apply, Equiv.apply_symm_apply]; rfl

end CompactGenerationTest
