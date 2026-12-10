/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnRealization
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Actual integer and torsion negative-column tower clients

Each weight has two coefficient coordinates, internal differential 3τ
and an explicitly nonzero mixed operator τ. Here τ(a,b)=(b,0), so the
closedness and square-zero laws are earned on the actual operators.
The full negative differential is (3b_i+b_(i-1),0), with no incoming
coordinate at i=0. Its integer and ZMod 3 models have genuine finite
column towers and the proved strict cochain product-limit comparison.

The new incoming coordinate detects why zero extension across a cut is
not a chain map, although the bonding projection is a chain map. Actual
coefficient reduction commutes with every finite and limit map. An
everywhere-supported product state is recovered at every closing index.
No homology-limit, Milnor or periodic outcome is assumed or calculated.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open CochainComplex.HomComplex
open MathlibExt.Algebra.Homology
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

namespace MathlibExtTest.WeightedNegativeCyclicColumnTower

private abbrev pair (M : ModuleCat.{0} ℤ) := ModuleCat.of ℤ (M × M)

private def τ (M : ModuleCat.{0} ℤ) : pair M ⟶ pair M := ModuleCat.ofHom
  { toFun x := (x.2, 0)
    map_add' := by intro x y; simp
    map_smul' := by
      intro r x
      have hz : (0 : M) = r • (0 : M) := (zsmul_zero r).symm
      exact Prod.ext rfl hz }

private theorem τ_square (M : ModuleCat.{0} ℤ) : τ M ≫ τ M = 0 := by
  apply ModuleCat.hom_ext
  ext x <;> rfl

private theorem scaled_square (M : ModuleCat.{0} ℤ) :
    ((3 : ℤ) • τ M) ≫ ((3 : ℤ) • τ M) = 0 := by
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, τ_square, smul_zero, smul_zero]

private def factor (M : ModuleCat.{0} ℤ) : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun _ => pair M) (fun _ => (3 : ℤ) • τ M) (fun _ => scaled_square M)

private theorem factor_d (M : ModuleCat.{0} ℤ) (a b : ℤ) (h : a + 1 = b) :
    (factor M).d a b = (3 : ℤ) • τ M := by
  subst b
  simp only [factor, CochainComplex.of_d]

private def epsilon (M : ModuleCat.{0} ℤ) : Cochain (factor M) (factor M) (-1) :=
  Cochain.mk (fun _ _ _ => τ M)

private theorem epsilon_closed (M : ModuleCat.{0} ℤ) : δ (-1) 0 (epsilon M) = 0 := by
  apply Cochain.ext
  intro a b hab
  rw [δ_v (-1) 0 rfl (epsilon M) a b hab (a - 1) (a + 1) (by omega) rfl]
  let d₁ : pair M ⟶ pair M := (factor M).d (a - 1) b
  let d₂ : pair M ⟶ pair M := (factor M).d a (a + 1)
  have hd₁ : d₁ = (3 : ℤ) • τ M := factor_d M (a - 1) b (by omega)
  have hd₂ : d₂ = (3 : ℤ) • τ M := factor_d M a (a + 1) rfl
  change τ M ≫ d₁ + (0 : ℤ).negOnePow • (d₂ ≫ τ M) = (0 : pair M ⟶ pair M)
  rw [hd₁, hd₂]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, τ_square, smul_zero, add_zero]

private theorem epsilon_square (M : ModuleCat.{0} ℤ) :
    (epsilon M).comp (epsilon M) (show (-1 : ℤ) + -1 = -2 by omega) = 0 := by
  apply Cochain.ext
  intro a b hab
  rw [Cochain.comp_v _ _ (show (-1 : ℤ) + -1 = -2 by omega)
    a (a - 1) b (by omega) (by omega)]
  change τ M ≫ τ M = (0 : pair M ⟶ pair M)
  exact τ_square M

private def graded (M : ModuleCat.{0} ℤ) : GradedMixed ℤ where
  weight _ := factor M
  epsilon _ := epsilon M
  closed _ := epsilon_closed M
  square _ := epsilon_square M

private def previous (M : ModuleCat.{0} ℤ) (x : ℕ → pair M) : ℕ → M
  | 0 => 0
  | j + 1 => (x j).2

private theorem raw_apply (M : ModuleCat.{0} ℤ) (n : ℤ)
    (x : ℕ → pair M) (i : ℕ) :
    GradedMixedCochainModels.differential (graded M) 0 n x i =
      ((3 : ℤ) • (x i).2 + previous M x i, 0) := by
  let d : pair M ⟶ pair M := (factor M).d (n - 2 * (i : ℤ)) (n + 1 - 2 * (i : ℤ))
  let e : (ℕ → pair M) →ₗ[ℤ] pair M := incoming (graded M) 0 n i
  have hd : d = (3 : ℤ) • τ M := factor_d M _ _ (by omega)
  have hdApply : d.hom (x i) = ((3 : ℤ) • (x i).2, 0) := by
    rw [hd, ModuleCat.hom_zsmul]
    let eval : (pair M →ₗ[ℤ] pair M) →+ pair M := LinearMap.evalAddMonoidHom (x i)
    have hEval := eval.map_zsmul (3 : ℤ) (τ M).hom
    have hPair : ((3 : ℤ) • eval (τ M).hom : pair M) = ((3 : ℤ) • (x i).2, 0) :=
      Prod.ext rfl (zsmul_zero (3 : ℤ))
    exact hEval.trans hPair
  have hIncoming : e x = (previous M x i, 0) := by
    cases i with
    | zero =>
      change (0 : (ℕ → pair M) →ₗ[ℤ] pair M) x = 0
      exact LinearMap.zero_apply x
    | succ j =>
      change (eqToHom (rfl : pair M = pair M)).hom ((τ M).hom (x j)) = ((x j).2, 0)
      rfl
  change d.hom (x i) + e x = ((3 : ℤ) • (x i).2 + previous M x i, 0)
  rw [hdApply, hIncoming]
  change ((3 : ℤ) • (x i).2 + previous M x i, (0 : M) + 0) = _
  rw [add_zero]

private theorem raw_square (M : ModuleCat.{0} ℤ) (n : ℤ) :
    GradedMixedCochainModels.differential (graded M) 0 n ≫
      GradedMixedCochainModels.differential (graded M) 0 (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  let y : ℕ → pair M := GradedMixedCochainModels.differential (graded M) 0 n x
  have hzero (j : ℕ) : (y j).2 = 0 :=
    congrArg (fun z : pair M => z.2) (raw_apply M n x j)
  refine funext fun (i : ℕ) => ?_
  have hprev : previous M y i = 0 := by
    cases i with
    | zero => rfl
    | succ j => exact hzero j
  change GradedMixedCochainModels.differential (graded M) 0 (n + 1) y i = (0, 0)
  rw [raw_apply M (n + 1) y i, hzero i, hprev]
  have hz : (3 : ℤ) • (0 : M) + 0 = 0 :=
    (add_zero _).trans (zsmul_zero (3 : ℤ))
  have hPair : ((3 : ℤ) • (0 : M) + 0, (0 : M)) = (0, 0) := Prod.ext hz rfl
  exact hPair

private def fullComplex (M : ModuleCat.{0} ℤ) : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun n => GradedMixedCochainModels.term (graded M) 0 n)
    (fun n => GradedMixedCochainModels.differential (graded M) 0 n) (raw_square M)

/-- The concrete full model has the actual infinite products and mixed differential. -/
private def model (M : ModuleCat.{0} ℤ) : NegativeCyclicModel (graded M) 0 where
  complex := fullComplex M
  termIso _ := Iso.refl _
  differential_eq _ := by simp only [fullComplex, CochainComplex.of_d,
    Iso.refl_hom, Category.comp_id, Category.id_comp]

private def pairMap {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) : pair M ⟶ pair N := ModuleCat.ofHom
  { toFun x := (f x.1, f x.2)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp }

private theorem τ_naturality {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) :
    pairMap f ≫ τ N = τ M ≫ pairMap f := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  change (f.hom x.2, (0 : N)) = (f.hom x.2, f.hom 0)
  rw [map_zero]

private def factorMap {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) : factor M ⟶ factor N :=
  CochainComplex.ofHom (fun _ => pairMap f) (fun n => by
    let dM : pair M ⟶ pair M := (factor M).d n (n + 1)
    let dN : pair N ⟶ pair N := (factor N).d n (n + 1)
    have hM : dM = (3 : ℤ) • τ M := factor_d M n (n + 1) rfl
    have hN : dN = (3 : ℤ) • τ N := factor_d N n (n + 1) rfl
    change pairMap f ≫ dN = dM ≫ pairMap f
    rw [hM, hN, Preadditive.comp_zsmul, Preadditive.zsmul_comp, τ_naturality])

private def mixedMap {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) : MixedMap (graded M) (graded N) where
  map _ := factorMap f
  epsilon _ _ _ _ := by
    change τ M ≫ pairMap f = pairMap f ≫ τ N
    exact (τ_naturality f).symm

/-- Coefficient maps use the original mixed term-map formula in every product degree. -/
private def fullMap {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) : (model M).complex ⟶ (model N).complex :=
  CochainComplex.ofHom
    (fun n => GradedMixedCochainModels.termMap (mixedMap f) 0 n) (fun n => by
      simp only [model, fullComplex, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      refine DFunLike.ext _ _ fun x => ?_
      let y : ℕ → pair N := (GradedMixedCochainModels.termMap (mixedMap f) 0 n).hom x
      have hy (j : ℕ) : y j = (f.hom (x j).1, f.hom (x j).2) := rfl
      have hprev (j : ℕ) : previous N y j = f.hom (previous M x j) := by
        cases j with
        | zero =>
          change (0 : N) = f.hom 0
          exact (f.hom.map_zero).symm
        | succ j => exact congrArg (fun z : pair N => z.2) (hy j)
      refine funext fun (i : ℕ) => ?_
      change GradedMixedCochainModels.differential (graded N) 0 n y i =
        (pairMap f).hom (GradedMixedCochainModels.differential (graded M) 0 n x i)
      rw [raw_apply N n y i, raw_apply M n x i]
      change ((3 : ℤ) • (y i).2 + previous N y i, (0 : N)) =
        (f.hom ((3 : ℤ) • (x i).2 + previous M x i), f.hom 0)
      rw [hy i, hprev i]
      have hscale := f.hom.toAddMonoidHom.map_zsmul (3 : ℤ) (x i).2
      have hfirst : f.hom ((3 : ℤ) • (x i).2 + previous M x i) =
          (3 : ℤ) • f.hom (x i).2 + f.hom (previous M x i) :=
        (f.hom.map_add ((3 : ℤ) • (x i).2) (previous M x i)).trans
          (congrArg (fun z : N => z + f.hom (previous M x i)) hscale)
      exact Prod.ext hfirst.symm f.hom.map_zero.symm)

private theorem fullMap_normalized {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) :
    IsNegativeCyclicMap (mixedMap f) 0 (model M) (model N) (fullMap f) := by
  intro n
  change GradedMixedCochainModels.termMap (mixedMap f) 0 n ≫ 𝟙 _ =
    𝟙 _ ≫ GradedMixedCochainModels.termMap (mixedMap f) 0 n
  rw [Category.comp_id, Category.id_comp]

private abbrev integers : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev torsion : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 3)
private abbrev integralModel := model integers
private abbrev torsionModel := model torsion

private def reduction : integers ⟶ torsion := ModuleCat.ofHom
  { toFun z := (z : ZMod 3)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp [zsmul_eq_mul] }

private def constantState (M : ModuleCat.{0} ℤ) (m : M) : ℕ → pair M := fun _ => (0, m)

example : (graded integers).epsilon 0 ≠ 0 := by
  intro hzero
  have h := Cochain.congr_v hzero 0 (-1) (by omega)
  change τ integers = (0 : pair integers ⟶ pair integers) at h
  have hx := congrArg (fun f : pair integers ⟶ pair integers =>
    (f.hom ((0, 1) : pair integers)).1) h
  change (1 : ℤ) = 0 at hx
  exact (by decide : (1 : ℤ) ≠ 0) hx

example : (graded torsion).epsilon 0 ≠ 0 := by
  intro hzero
  have h := Cochain.congr_v hzero 0 (-1) (by omega)
  change τ torsion = (0 : pair torsion ⟶ pair torsion) at h
  have hx := congrArg (fun f : pair torsion ⟶ pair torsion =>
    (f.hom ((0, 1) : pair torsion)).1) h
  change (1 : ZMod 3) = 0 at hx
  exact (by decide : (1 : ZMod 3) ≠ 0) hx

example : GradedMixedCochainModels.differential (graded integers) 0 0
    (constantState integers 1) 0 = (3, 0) := by
  rw [raw_apply]
  change (((3 : ℤ) • (1 : ℤ) + 0, 0) : ℤ × ℤ) = (3, 0)
  decide

example (i : ℕ) : GradedMixedCochainModels.differential (graded integers) 0 0
    (constantState integers 1) (i + 1) = (4, 0) := by
  rw [raw_apply]
  change (((3 : ℤ) • (1 : ℤ) + 1, 0) : ℤ × ℤ) = (4, 0)
  decide

example : GradedMixedCochainModels.differential (graded torsion) 0 0
    (constantState torsion 1) 0 = (0, 0) := by
  rw [raw_apply]
  change (((3 : ℤ) • (1 : ZMod 3) + 0, 0) : ZMod 3 × ZMod 3) = (0, 0)
  decide

example (i : ℕ) : GradedMixedCochainModels.differential (graded torsion) 0 0
    (constantState torsion 1) (i + 1) = (1, 0) := by
  rw [raw_apply]
  change (((3 : ℤ) • (1 : ZMod 3) + 1, 0) : ZMod 3 × ZMod 3) = (1, 0)
  decide

/-- The integral column tower has an actual native limiting cone. -/
example : IsLimit (ColumnTower.projectionCone integralModel) := ColumnLimit.isLimit integralModel

/-- The torsion column tower has the same earned strict product-limit construction. -/
example : IsLimit (ColumnTower.projectionCone torsionModel) := ColumnLimit.isLimit torsionModel

example (k : ℕ) :
    (ColumnLimit.productLimitIso integralModel).hom ≫
      limit.π (ColumnTower.tower integralModel) (op k) = projection integralModel k :=
  ColumnLimit.productLimitIso_hom_π integralModel (op k)

example (i : ℕ) :
    ((limit.π (ColumnTower.tower integralModel) (op (i + 1))).f 0
      ((ColumnLimit.productLimitIso integralModel).hom.f 0 (constantState integers 1)))
      ⟨i, Nat.lt_succ_self i⟩ = (0, 1) := by
  have h := congrArg (fun f => f.f 0)
    (ColumnLimit.productLimitIso_hom_π integralModel (op (i + 1)))
  have hx := ConcreteCategory.congr_hom h (constantState integers 1)
  exact congrArg (fun y => y ⟨i, Nat.lt_succ_self i⟩) hx

example (i : ℕ) :
    ((limit.π (ColumnTower.tower torsionModel) (op (i + 1))).f 0
      ((ColumnLimit.productLimitIso torsionModel).hom.f 0 (constantState torsion 1)))
      ⟨i, Nat.lt_succ_self i⟩ = (0, 1) := by
  have h := congrArg (fun f => f.f 0)
    (ColumnLimit.productLimitIso_hom_π torsionModel (op (i + 1)))
  have hx := ConcreteCategory.congr_hom h (constantState torsion 1)
  exact congrArg (fun y => y ⟨i, Nat.lt_succ_self i⟩) hx

example (x : Fin 2 → pair integers) :
    (bonding integralModel (Nat.le_succ 1)).f 0 x (0 : Fin 1) = x (0 : Fin 2) := rfl

example (k : ℕ) : Epi (projection integralModel k) := inferInstance
example (k : ℕ) : Epi (projection torsionModel k) := inferInstance

/-- The mixed differential crosses the new integral boundary, so its degreewise section is not a chain map. -/
example :
    extendFinite (graded integers) 0 0 (Nat.le_succ 1) ≫ differential (graded integers) 0 0 2 ≠
      differential (graded integers) 0 0 1 ≫ extendFinite (graded integers) 0 1 (Nat.le_succ 1) := by
  intro h
  let x : FiniteColumns.Coefficients (graded integers) 0 0 1 := fun _ => (0, 1)
  have hx := ConcreteCategory.congr_hom h x
  have hlast := congrArg
    (fun v : FiniteColumns.Coefficients (graded integers) 0 1 2 => v (1 : Fin 2)) hx
  let y : ℕ → pair integers :=
    (FiniteColumns.extend (graded integers) 0 0 2).hom
      ((extendFinite (graded integers) 0 0 (Nat.le_succ 1)).hom x)
  change GradedMixedCochainModels.differential (graded integers) 0 0 y 1 =
    (0 : pair integers) at hlast
  rw [raw_apply] at hlast
  have hfirst := congrArg (fun v : pair integers => v.1) hlast
  change (3 : ℤ) • (0 : ℤ) + 1 = 0 at hfirst
  exact (by decide : (3 : ℤ) • (0 : ℤ) + 1 ≠ 0) hfirst

/-- Reduction modulo three retains the nonzero cut-boundary mixed contribution. -/
example :
    extendFinite (graded torsion) 0 0 (Nat.le_succ 1) ≫ differential (graded torsion) 0 0 2 ≠
      differential (graded torsion) 0 0 1 ≫ extendFinite (graded torsion) 0 1 (Nat.le_succ 1) := by
  intro h
  let x : FiniteColumns.Coefficients (graded torsion) 0 0 1 := fun _ => (0, 1)
  have hx := ConcreteCategory.congr_hom h x
  have hlast := congrArg
    (fun v : FiniteColumns.Coefficients (graded torsion) 0 1 2 => v (1 : Fin 2)) hx
  let y : ℕ → pair torsion :=
    (FiniteColumns.extend (graded torsion) 0 0 2).hom
      ((extendFinite (graded torsion) 0 0 (Nat.le_succ 1)).hom x)
  change GradedMixedCochainModels.differential (graded torsion) 0 0 y 1 =
    (0 : pair torsion) at hlast
  rw [raw_apply] at hlast
  have hfirst := congrArg (fun v : pair torsion => v.1) hlast
  change (3 : ℤ) • (0 : ZMod 3) + 1 = 0 at hfirst
  exact (by decide : (3 : ℤ) • (0 : ZMod 3) + 1 ≠ 0) hfirst

example (k : ℕ) :
    projection integralModel k ≫
      ColumnMaps.map (mixedMap reduction) integralModel torsionModel
        (fullMap reduction) (fullMap_normalized reduction) k =
      fullMap reduction ≫ projection torsionModel k :=
  ColumnMaps.projection_map (mixedMap reduction) integralModel torsionModel
    (fullMap reduction) (fullMap_normalized reduction) k

example (k : ℕ) :
    ColumnMaps.map (mixedMap reduction) integralModel torsionModel
        (fullMap reduction) (fullMap_normalized reduction) (k + 1) ≫
      bonding torsionModel (Nat.le_succ k) =
    bonding integralModel (Nat.le_succ k) ≫
      ColumnMaps.map (mixedMap reduction) integralModel torsionModel
        (fullMap reduction) (fullMap_normalized reduction) k :=
  ColumnMaps.map_bonding (mixedMap reduction) integralModel torsionModel
    (fullMap reduction) (fullMap_normalized reduction) (Nat.le_succ k)

example :
    (ColumnLimit.productLimitIso integralModel).hom ≫
        ColumnLimit.coefficientLimitMap integralModel torsionModel
          (mixedMap reduction) (fullMap reduction) (fullMap_normalized reduction) =
      fullMap reduction ≫ (ColumnLimit.productLimitIso torsionModel).hom :=
  ColumnLimit.productLimitIso_naturality integralModel torsionModel
    (mixedMap reduction) (fullMap reduction) (fullMap_normalized reduction)

example (k : ℕ) : (ColumnTails.quotientSequence integralModel k).ShortExact :=
  ColumnTails.quotientSequence_shortExact integralModel k

example (k : ℕ) : (ColumnTails.quotientSequence torsionModel k).ShortExact :=
  ColumnTails.quotientSequence_shortExact torsionModel k

example (k : ℕ) : (FiniteExtensions.sequence integralModel (Nat.le_succ k)).ShortExact :=
  FiniteExtensions.sequence_shortExact integralModel (Nat.le_succ k)

example (k : ℕ) : (FiniteExtensions.sequence torsionModel (Nat.le_succ k)).ShortExact :=
  FiniteExtensions.sequence_shortExact torsionModel (Nat.le_succ k)

example (k : ℕ) : (LastColumn.sequence integralModel k).ShortExact :=
  LastColumn.sequence_shortExact integralModel k

example (k : ℕ) : (LastColumn.sequence torsionModel k).ShortExact :=
  LastColumn.sequence_shortExact torsionModel k

example (k : ℕ) :
    (LastColumn.kernelIso integralModel k).hom ≫
        FiniteExtensions.inclusion integralModel (Nat.le_succ k) =
      LastColumn.injection integralModel k :=
  LastColumn.kernelIso_inclusion integralModel k

example (k : ℕ) (n : ℤ) :
    FiniteExtensions.connecting integralModel (Nat.le_succ k) n ≫
        homologyMap (FiniteExtensions.coefficientMap integralModel (Nat.le_succ k) torsionModel
          (mixedMap reduction) (fullMap reduction) (fullMap_normalized reduction)) (n + 1) =
      homologyMap (ColumnMaps.map (mixedMap reduction) integralModel torsionModel
        (fullMap reduction) (fullMap_normalized reduction) k) n ≫
        FiniteExtensions.connecting torsionModel (Nat.le_succ k) n :=
  FiniteExtensions.connecting_naturality integralModel (Nat.le_succ k) torsionModel
    (mixedMap reduction) (fullMap reduction) (fullMap_normalized reduction) n

example : projection integralModel 1 ≫ (FirstWeight.complexIso integralModel).hom =
    MathlibExt.Algebra.Homology.WeightedClosedFormSpaces.weightProjection integralModel :=
  FirstWeight.projection_complexIso integralModel

example (s : ℤ) (k : ℕ) :
    ColumnRealization.limitComparison integralModel s ≫
        limit.π (ColumnRealization.tower integralModel s) (op k) =
      (ColumnRealization.realization (R := ℤ) s).map (projection integralModel k) :=
  ColumnRealization.limitComparison_π integralModel s (op k)

end MathlibExtTest.WeightedNegativeCyclicColumnTower
