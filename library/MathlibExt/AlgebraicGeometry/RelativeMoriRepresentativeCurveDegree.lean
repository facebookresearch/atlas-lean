/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.RelativeMoriContracts

import MathlibExt.AlgebraicGeometry.CurveAdeles.Degree
import MathlibExt.AlgebraicGeometry.LogPairDiscrepancyDiscrepancyAdjointIndependence
import MathlibExt.AlgebraicGeometry.Modules.PullbackStalk
import Mathlib.Tactic

/-!
# The degree of a real Cartier divisor on a curve depends only on its Weil divisor

Let `V` be a normal variety over a field and `C → V` a morphism from an integral proper curve. The
degree on `C` of a real combination of Cartier divisors on `V` is determined by the real Weil
divisor of the combination. No assumption on the characteristic of the field is needed.

## Main results

* `MathlibExt.AlgebraicGeometry.CartierCurveDegrees.combinationOnCurve_eq_of_divisor_eq`: the
  statement over any field.
* `WantedExt.AlgebraicGeometry.RelativeMoriContractionWanted.representative_curve_degree`: the same
  over a field of characteristic zero.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LogPairs
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)
open MathlibExt.AlgebraicGeometry.NumericalCurveCones
open MathlibExt.AlgebraicGeometry.RelativeMoriContracts
open WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted
open CurveAdeles

universe u

namespace MathlibExt.AlgebraicGeometry.CartierCurveDegrees

variable {k : Type u} [Field k] {n : ℕ} {V : NormalVariety k n}

/-- At a point of `V`, the product of powers of local equations of Cartier divisors, for exponents
with which their Weil divisors cancel, is the image of a unit of the local ring. -/
private theorem exists_unit_eq_prod {ι : Type*} [Fintype ι] (F : ι → CartierLine V) (z : ι →₀ ℤ)
    (hz : Finsupp.linearCombination ℤ (fun l ↦ (F l).divisor) z = 0) (y : V.X.left)
    (i : ∀ l, Fin (F l).size) (hi : ∀ l, y ∈ (F l).opens (i l)) :
    ∃ w : (LocalRing V y)ˣ, algebraMap _ (FunctionField V) (w : LocalRing V y) =
      ∏ l, ((F l).functions (i l) : FunctionField V) ^ z l := by
  let U : V.X.left.Opens := ⨅ l, (F l).opens (i l)
  have hy : y ∈ U := by
    change y ∈ ((⨅ l, (F l).opens (i l) : V.X.left.Opens) : Set V.X.left)
    rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    exact hi
  obtain ⟨w, hw, h⟩ := local_unit_of_ord_eq_zero k n V U y hy
    (∏ l, ((F l).functions (i l) : FunctionField V) ^ z l)
    (Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (Units.ne_zero _)) (by
      intro q hq
      have hzq := congrArg (fun d : IntegerWeil V ↦ d q) hz
      have hcq (l : ι) : (F l).divisor q = V.X.left.ord ((F l).functions (i l)) q.val :=
        (F l).toCartierAtlas.coefficient_eq q (i l) ((iInf_le (fun l ↦ (F l).opens (i l)) l) hq)
      simp only [V.X.left.ord_prod q.val Finset.univ _
        (fun l _ ↦ zpow_ne_zero _ (Units.ne_zero _)), V.X.left.ord_zpow]
      simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype, hcq] using hzq)
  exact ⟨hw.unit, h⟩

variable {S : Scheme.{u}} [IsIntegral S] (γ : S ⟶ V.X.left)

private theorem map_genericPoint_mem {U : V.X.left.Opens} {x : S} (hx : γ x ∈ U) :
    γ (genericPoint S) ∈ U :=
  ((genericPoint_specializes x).map γ.continuous).mem_open U.isOpen hx

/-- The germ at the image of the generic point of `S` of a transition function of a Cartier
divisor. -/
private noncomputable def transitionUnit (F : CartierLine V) {i j : Fin F.size}
    (hi : γ (genericPoint S) ∈ F.opens i) (hj : γ (genericPoint S) ∈ F.opens j) :
    (LocalRing V (γ (genericPoint S)))ˣ :=
  Units.map (V.X.left.presheaf.germ (F.opens i ⊓ F.opens j) (γ (genericPoint S)) ⟨hi, hj⟩).hom
    (F.transitions i j)

private theorem algebraMap_transitionUnit (F : CartierLine V) {i j : Fin F.size}
    (hi : γ (genericPoint S) ∈ F.opens i) (hj : γ (genericPoint S) ∈ F.opens j) :
    algebraMap _ (FunctionField V) (transitionUnit γ F hi hj : LocalRing V (γ (genericPoint S))) =
      (F.functions i : FunctionField V) / F.functions j := by
  have := F.overlapNonempty i j
  rw [← F.transitionFunctions i j]
  exact V.X.left.algebraMap_germ_eq_germToFunctionField (U := F.opens i ⊓ F.opens j) ⟨hi, hj⟩ _

/-- The product of powers of the transition functions, for exponents with which the Weil divisors
cancel, is a quotient of two germs of units, one of them independent of the point. -/
private theorem prod_transitionUnit {ι : Type*} [Fintype ι] (F : ι → CartierLine V) (z : ι →₀ ℤ)
    (i : ∀ l, S → Fin (F l).size) (hi : ∀ l x, γ x ∈ (F l).opens (i l x))
    (w : ∀ x, (LocalRing V (γ x))ˣ)
    (hw : ∀ x, algebraMap _ (FunctionField V) (w x : LocalRing V (γ x)) =
      ∏ l, ((F l).functions (i l x) : FunctionField V) ^ z l) (x : S) :
    ∏ l, transitionUnit γ (F l) (map_genericPoint_mem γ (hi l x)) (hi l (genericPoint S)) ^ z l =
      Units.map (V.X.left.presheaf.stalkSpecializes
        ((genericPoint_specializes x).map γ.continuous)).hom.toMonoidHom (w x) *
          (w (genericPoint S))⁻¹ := by
  let ψ : (LocalRing V (γ (genericPoint S)))ˣ →* (FunctionField V)ˣ :=
    Units.map (algebraMap (LocalRing V (γ (genericPoint S))) (FunctionField V)).toMonoidHom
  have hψ : Function.Injective ψ := Units.map_injective
    (IsFractionRing.injective (LocalRing V (γ (genericPoint S))) (FunctionField V))
  have h1 : ∀ l, ψ (transitionUnit γ (F l) (map_genericPoint_mem γ (hi l x))
      (hi l (genericPoint S))) =
        (F l).functions (i l x) / (F l).functions (i l (genericPoint S)) := fun l ↦
    Units.ext ((algebraMap_transitionUnit γ (F l) _ _).trans (Units.val_div_eq_div_val _ _).symm)
  have h2 : ψ (Units.map (V.X.left.presheaf.stalkSpecializes
      ((genericPoint_specializes x).map γ.continuous)).hom.toMonoidHom (w x)) =
        ∏ l, (F l).functions (i l x) ^ z l := by
    refine Units.ext ?_
    rw [Units.coe_prod]
    simp only [Units.val_zpow_eq_zpow_val]
    rw [← hw x]
    exact TopCat.Presheaf.stalkSpecializes_comp_apply V.X.left.presheaf
      (genericPoint_specializes (γ (genericPoint S)))
        ((genericPoint_specializes x).map γ.continuous) (w x : LocalRing V (γ x))
  have h3 : ψ (w (genericPoint S)) = ∏ l, (F l).functions (i l (genericPoint S)) ^ z l := by
    refine Units.ext ?_
    rw [Units.coe_prod]
    simp only [Units.val_zpow_eq_zpow_val]
    exact hw (genericPoint S)
  apply hψ
  rw [map_prod, map_mul, map_inv, h2, h3, ← div_eq_mul_inv, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [map_zpow, h1, div_zpow]

/-- The map from the units of the local ring at the image of the generic point of `S` to the units
of the function field of `S`. -/
private noncomputable def toFunctionFieldUnits :
    (LocalRing V (γ (genericPoint S)))ˣ →* S.functionFieldˣ :=
  Units.map (γ.stalkMap (genericPoint S)).hom.toMonoidHom

section Idele

variable {f : S ⟶ Spec (.of k)} [IsProperCurve f] [Algebra k S.functionField]
  (hf : ∀ c : k, algebraMap k S.functionField c =
    S.germToFunctionField ⊤ (globalScalarMap f c))

/-- The value of an idele at a point. -/
private noncomputable def evalIdele (x : S) : (adeles (localRings hf))ˣ →* S.functionFieldˣ :=
  Units.map ((Pi.evalMonoidHom (fun _ ↦ S.functionField) x).comp
    (adeles (localRings hf)).val.toMonoidHom)

/-- The degree of the pullback of the line bundle of a Cartier divisor is the degree of an idele
whose values are, up to a constant, the inverses of the pullbacks of transition functions. -/
private theorem exists_idele_pullback (F : CartierLine V) (i : S → Fin F.size)
    (hi : ∀ x, γ x ∈ F.opens (i x)) :
    ∃ (a : (adeles (localRings hf))ˣ) (κ : S.functionFieldˣ),
      (∀ x, evalIdele hf x a = (toFunctionFieldUnits γ
        (transitionUnit γ F (map_genericPoint_mem γ (hi x)) (hi (genericPoint S))))⁻¹ * κ) ∧
      degree f ((Scheme.Modules.pullback γ).obj F.line.val) (F.line.2.pullback γ) =
        ((isAdelic_localRings hf).degree a).toAdd := by
  let M := F.line.val
  let L := (Scheme.Modules.pullback γ).obj M
  have hL : IsLineBundle L := F.line.2.pullback γ
  let e : ∀ x, L.presheaf.stalk x := fun x ↦ L.presheaf.germ (γ ⁻¹ᵁ F.opens (i x)) x (hi x)
    (localPullback γ M (F.opens (i x)) (F.sections (i x)))
  have he : ∀ x, Submodule.span (S.presheaf.stalk x) {e x} = ⊤ := fun x ↦
    Scheme.Modules.span_germ_localPullback_eq_top γ M x (hi x) (F.sections (i x))
      (F.generators (i x) (γ x) (hi x))
  obtain ⟨c, a, ha, hdeg⟩ := exists_degree_eq hf hL e he
  refine ⟨a, evalIdele hf (genericPoint S) a, fun x ↦ Units.ext ?_, hdeg⟩
  have hx := map_genericPoint_mem γ (hi x)
  have hη := hi (genericPoint S)
  -- the generators at `x` and at the generic point differ by a transition function
  have h1 := Scheme.Modules.stalkMap_smul_germ_localPullback γ M (genericPoint S) hη hx
    (F.sections (i (genericPoint S))) (F.sections (i x)) ↑(transitionUnit γ F hx hη)⁻¹
    (F.transitionSections (i x) (i (genericPoint S)) (γ (genericPoint S)) hx hη).symm
  have h2 : ∀ y (hy : γ (genericPoint S) ∈ F.opens (i y)),
      ((evalIdele hf y a : S.functionFieldˣ) : S.functionField) =
        c (L.presheaf.germ (γ ⁻¹ᵁ F.opens (i y)) (genericPoint S) hy
          (localPullback γ M (F.opens (i y)) (F.sections (i y)))) := fun y _ ↦
    (ha y).trans (congrArg c (TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _))
  rw [h2 x hx, Units.val_mul, h2 _ hη, ← map_inv]
  exact (congrArg c h1).symm.trans (c.map_smul _ _)

end Idele

/-- Let `V` be a normal variety over a field `k`, let `γ` be a morphism to `V` from an integral
proper curve `S` over `k`, and let `F` be a finite family of Cartier divisors on `V`. Every integral
linear relation between the Weil divisors of the `F l` holds between the degrees of the pullbacks to
`S` of their line bundles. -/
private theorem linearCombination_degree_eq_zero (f : S ⟶ Spec (.of k)) [IsProperCurve f]
    {ι : Type*} [Finite ι] (F : ι → CartierLine V) (z : ι →₀ ℤ)
    (hz : Finsupp.linearCombination ℤ (fun l ↦ (F l).divisor) z = 0) :
    Finsupp.linearCombination ℤ (fun l ↦ degree f ((Scheme.Modules.pullback γ).obj (F l).line.val)
      ((F l).line.2.pullback γ)) z = 0 := by
  let := Fintype.ofFinite ι
  let : Algebra k S.functionField :=
    ((S.germToFunctionField ⊤).hom.comp (globalScalarMap f)).toAlgebra
  have hf : ∀ c : k, algebraMap k S.functionField c =
    S.germToFunctionField ⊤ (globalScalarMap f c) := fun _ ↦ rfl
  choose i hi using fun (l : ι) (x : S) ↦ (F l).covers (γ x)
  choose a κ ha hdeg using fun l ↦ exists_idele_pullback γ hf (F l) (i l) (hi l)
  choose w hw using fun x ↦ exists_unit_eq_prod F z hz (γ x) (fun l ↦ i l x) (fun l ↦ hi l x)
  let H := isAdelic_localRings hf
  have hA : H.degree (∏ l, a l ^ z l) = 1 := by
    let ρ : ∀ x, S.presheaf.stalk x →+* localRings hf x := fun x ↦
      (algebraMap (S.presheaf.stalk x) S.functionField).codRestrict (localRings hf x)
        fun s ↦ ⟨s, rfl⟩
    let v : ∀ x, (localRings hf x)ˣ := fun x ↦
      Units.map (ρ x).toMonoidHom (Units.map (γ.stalkMap x).hom.toMonoidHom (w x))
    refine H.degree_eq_one_of_forall_eq_mul _ (fun x ↦ (v x)⁻¹)
      (toFunctionFieldUnits γ (w (genericPoint S)) * ∏ l, κ l ^ z l) fun x ↦ ?_
    let vK : S.functionFieldˣ := Units.map (localRings hf x).val.toMonoidHom (v x)
    have h1 : toFunctionFieldUnits γ (Units.map (V.X.left.presheaf.stalkSpecializes
        ((genericPoint_specializes x).map γ.continuous)).hom.toMonoidHom (w x)) = vK :=
      Units.ext (γ.stalkSpecializes_stalkMap_apply (genericPoint S) x
        (genericPoint_specializes x) (w x : LocalRing V (γ x)))
    have h2 : ∀ l, evalIdele hf x (a l ^ z l) = (toFunctionFieldUnits γ (transitionUnit γ (F l)
        (map_genericPoint_mem γ (hi l x)) (hi l (genericPoint S)) ^ z l))⁻¹ * κ l ^ z l := by
      intro l
      rw [map_zpow, ha l x, mul_zpow, inv_zpow, map_zpow]
    have h3 : evalIdele hf x (∏ l, a l ^ z l) =
        vK⁻¹ * (toFunctionFieldUnits γ (w (genericPoint S)) * ∏ l, κ l ^ z l) := by
      rw [map_prod]
      simp only [h2]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← map_prod,
        prod_transitionUnit γ F z i hi w hw x, map_mul, map_inv, h1, mul_inv, inv_inv, mul_assoc]
    exact congrArg Units.val h3
  have h := congrArg Multiplicative.toAdd hA
  rw [map_prod, toAdd_prod, toAdd_one] at h
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) h
  rw [map_zpow, toAdd_zpow, hdeg l]

/-- Let `V` be a normal variety over a field `k`, and let `D` and `E` be real combinations of
Cartier divisors on `V` with the same real Weil divisor. Then `D` and `E` have the same degree on
every curve `C → V`. -/
theorem combinationOnCurve_eq_of_divisor_eq (D E : CartierCombination V)
    (same : D.divisor = E.divisor) (C : Curve V.X) :
    combinationOnCurve D C = combinationOnCurve E C := by
  let L : Fin D.size ⊕ Fin E.size → CartierLine V := Sum.elim D.components E.components
  let c : Fin D.size ⊕ Fin E.size → ℝ := Sum.elim D.coefficients fun i ↦ -E.coefficients i
  have hc : ∑ i, c i • realCast (L i).divisor = 0 := by
    simp only [Fintype.sum_sum_type, c, L, Sum.elim_inl, Sum.elim_inr, neg_smul,
      Finset.sum_neg_distrib]
    change D.divisor + -E.divisor = 0
    rw [same, add_neg_cancel]
  have H := real_relations k n V _ (fun i ↦ (L i).divisor)
    (fun i ↦ degree C.source.hom ((Scheme.Modules.pullback C.map.left).obj (L i).line.val)
      ((L i).line.2.pullback C.map.left))
    (linearCombination_degree_eq_zero C.map.left C.source.hom L) c hc
  simp only [Fintype.sum_sum_type, c, L, Sum.elim_inl, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib] at H
  exact sub_eq_zero.mp H

end MathlibExt.AlgebraicGeometry.CartierCurveDegrees

namespace WantedExt.AlgebraicGeometry.RelativeMoriContractionWanted

/-- The degree on curves of a real combination of Cartier divisors depends only on its Weil divisor:
for a field $k$ of characteristic zero, a normal variety $V$ over $k$ and real combinations $D$ and
$E$ of Cartier divisors on $V$ with the same real Weil divisor, $D·C = E·C$ for every curve
$C → V$. -/
public theorem representative_curve_degree (k : Type u) [Field k] [CharZero k]
    (n : ℕ) (V : NormalVariety k n) (D E : CartierCombination V)
    (same : D.divisor = E.divisor) (C : Curve V.X) :
    combinationOnCurve D C = combinationOnCurve E C :=
  MathlibExt.AlgebraicGeometry.CartierCurveDegrees.combinationOnCurve_eq_of_divisor_eq D E same C

end WantedExt.AlgebraicGeometry.RelativeMoriContractionWanted
