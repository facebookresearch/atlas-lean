/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.CochainChainGradedPairingHomology
import MathlibExt.Algebra.Homology.CochainChainPairingDinaturality
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.Ring
meta import Lean.Elab.Tactic.Omega

/-!
# Odd cap signs and a nonzero torsion class

Over ZMod 6, the cochain complex has constant terms and zero differentials.
The input chain has only d₂₁=-2 and the output chain has only d₁₀=2.
Multiplication in cochain degree one gives a cap pairing. Its two boundary
maps take 1⊗1 to 2 and -2, so the odd sign is visible in characteristic six.
The cycle 3 in input degree two pairs with the cochain unit to give the
nonzero output homology class represented by 3 in degree one.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct

noncomputable section

namespace CochainChainSignedZModTests

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} R
private abbrev V : C := ModuleCat.of R R

private def scale (r : R) : V ⟶ V := ModuleCat.ofHom (r • LinearMap.id)
private def product : V ⊗ V ⟶ V :=
  ModuleCat.ofHom (TensorProduct.lid R R).toLinearMap

private abbrev K : CochainComplex C ℕ where
  X _ := V
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private abbrev edge (n : ℕ) (r : R) : ChainComplex C ℕ where
  X _ := V
  d i j := if i = n + 1 ∧ j = n then scale r else 0
  shape i j hn := by
    by_cases h : i = n + 1 ∧ j = n
    · rcases h with ⟨hi, hj⟩
      subst i
      subst j
      exact False.elim (hn rfl)
    · exact ite_eq_right h
  d_comp_d' i j k _ _ := by
    by_cases h : i = n + 1 ∧ j = n
    · rcases h with ⟨hi, hj⟩
      subst i
      subst j
      have hkn : k ≠ n := by omega
      simp [hkn]
    · simp [h]

private abbrev L := edge 1 (-2 : R)
private abbrev M := edge 0 (2 : R)

private def cap : CochainChainGradedPairing K L M := by
  refine { pair := fun p _ => if p = 1 then product else 0, boundary := ?_ }
  intro p q
  by_cases hp : p = 1
  · subst p
    simp only [MonoidalPreadditive.zero_tensor, zero_comp, sub_zero]
    by_cases hq : q = 0
    · subst q
      change product ≫ scale (2 : R) =
        (-1 : ℤ) • ((𝟙 V ⊗ₘ scale (-2 : R)) ≫ product)
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.smul_apply,
        neg_one_smul, product, scale, ModuleCat.hom_ofHom, LinearMap.id_apply, smul_eq_mul]
      change (2 : R) * ((x : R) * (y : R)) =
        -((x : R) * ((-2 : R) * (y : R)))
      ring
    · simp [hq, MonoidalPreadditive.tensor_zero]
  · simp [hp, K, MonoidalPreadditive.zero_tensor]

private lemma scale_comp_zero (a b : R) (h : b * a = 0) :
    scale a ≫ scale b = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change b * (a * (x : R)) = 0
  rw [← mul_assoc, h, zero_mul]

private def cochainCycle : V ⟶ K.cycles 1 :=
  K.liftCycles (𝟙 V) 2
    ((ComplexShape.up ℕ).next_eq' rfl) (by simp)

private def inputCycle : V ⟶ L.cycles 2 :=
  L.liftCycles (scale (3 : R)) 1
    ((ComplexShape.down ℕ).next_eq' rfl)
    (scale_comp_zero 3 (-2) (by decide))

private def outputCycle : V ⟶ M.cycles 1 :=
  M.liftCycles (scale (3 : R)) 0
    ((ComplexShape.down ℕ).next_eq' rfl)
    (scale_comp_zero 3 2 (by decide))

private lemma cochainCycle_i : cochainCycle ≫ K.iCycles 1 = 𝟙 V :=
  K.liftCycles_i _ _ _ _

private lemma inputCycle_i : inputCycle ≫ L.iCycles 2 = scale (3 : R) :=
  L.liftCycles_i _ _ _ _

private lemma outputCycle_i : outputCycle ≫ M.iCycles 1 = scale (3 : R) :=
  M.liftCycles_i _ _ _ _

private lemma cycle_pair :
    (cochainCycle ⊗ₘ inputCycle) ≫ cap.pairCycles 1 1 = product ≫ outputCycle := by
  apply (cancel_mono (M.iCycles 1)).1
  rw [Category.assoc, cap.pairCycles_i, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, cochainCycle_i, inputCycle_i]
  change (𝟙 V ⊗ₘ scale (3 : R)) ≫ product =
    (product ≫ outputCycle) ≫ M.iCycles 1
  rw [Category.assoc, outputCycle_i]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change (x : R) * ((3 : R) * (y : R)) = (3 : R) * ((x : R) * (y : R))
  ring

private lemma quotient_mono_of_no_incoming (T : ChainComplex C ℕ) (q : ℕ)
    (hd : T.d (q + 1) q = 0) : Mono (T.homologyπ q) := by
  have ht : T.toCycles (q + 1) q = 0 := by
    apply (cancel_mono (T.iCycles q)).1
    rw [T.toCycles_i, zero_comp, hd]
  let : IsIso (T.homologyπ q) :=
    CokernelCofork.IsColimit.isIso_π
      (CokernelCofork.ofπ (T.homologyπ q) (T.toCycles_comp_homologyπ (q + 1) q))
      (T.homologyIsCokernel (i := q + 1) (j := q)
        ((ComplexShape.down ℕ).prev_eq' rfl)) ht
  infer_instance

private lemma output_class_nonzero : outputCycle ≫ M.homologyπ 1 ≠ 0 := by
  let : Mono (M.homologyπ 1) := quotient_mono_of_no_incoming M 1 rfl
  intro h
  have hc : outputCycle = 0 :=
    (cancel_mono (M.homologyπ 1)).1 (by simpa only [zero_comp] using h)
  have hi := congrArg (fun f : V ⟶ M.cycles 1 => f ≫ M.iCycles 1) hc
  rw [outputCycle_i, zero_comp] at hi
  have hv := congrArg (fun f : V ⟶ V => (show R from f.hom (1 : R))) hi
  change (3 : R) = 0 at hv
  exact (by decide : (3 : R) ≠ 0) hv

private lemma homology_pair :
    ((cochainCycle ≫ K.homologyπ 1) ⊗ₘ (inputCycle ≫ L.homologyπ 2)) ≫
      cap.pairHomology 1 1 = product ≫ (outputCycle ≫ M.homologyπ 1) := by
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
    cap.tensor_homologyπ_comp_pairHomology 1 1, ← Category.assoc, cycle_pair, Category.assoc]

/-- The output boundary has positive coordinate two on 1⊗1. -/
example : (cap.pair 1 1 ≫ M.d 1 0).hom ((1 : R) ⊗ₜ[R] (1 : R)) = (2 : R) := rfl

/-- The input boundary has the different coordinate minus two. -/
example : ((𝟙 (K.X 1) ⊗ₘ L.d 2 1) ≫ cap.pair 1 0).hom
    ((1 : R) ⊗ₜ[R] (1 : R)) = (-2 : R) := rfl

/-- These two coordinates genuinely distinguish the odd sign in ZMod 6. -/
example : (2 : R) ≠ (-2 : R) := by decide

/-- The cochain-side law compares the actual zero cochain face with the signed difference. -/
example :
    ((K.d 1 2 ⊗ₘ (L.XIsoOfEq (show (1 + 1) + 0 = 1 + (0 + 1) by decide)).inv) ≫
      cap.pair 2 0) =
    ((𝟙 (K.X 1) ⊗ₘ L.d 2 1) ≫ cap.pair 1 0) -
      (-1 : ℤ) • (cap.pair 1 1 ≫ M.d 1 0) :=
  cap.boundary_cochainSide 1 0

/-- The chain-side law retains the same nonzero boundary and odd sign. -/
example : ((𝟙 (K.X 1) ⊗ₘ L.d 2 1) ≫ cap.pair 1 0) =
    (-1 : ℤ) • (cap.pair 1 1 ≫ M.d 1 0) +
      ((K.d 1 2 ⊗ₘ
        (L.XIsoOfEq (show (1 + 1) + 0 = 1 + (0 + 1) by decide)).inv) ≫ cap.pair 2 0) :=
  cap.boundary_chainSide 1 0

/-- The represented output class three is nonzero, because there is no incoming boundary. -/
example : outputCycle ≫ M.homologyπ 1 ≠ 0 := output_class_nonzero

/-- The actual homology pairing carries the represented cochain–chain tensor to class three. -/
example :
    ((cochainCycle ≫ K.homologyπ 1) ⊗ₘ (inputCycle ≫ L.homologyπ 2)) ≫
      cap.pairHomology 1 1 = product ≫ (outputCycle ≫ M.homologyπ 1) :=
  homology_pair

/-- The cap map on these represented classes is nonzero. -/
example :
    ((cochainCycle ≫ K.homologyπ 1) ⊗ₘ (inputCycle ≫ L.homologyπ 2)) ≫
      cap.pairHomology 1 1 ≠ 0 := by
  intro h
  let : Epi product := (ModuleCat.epi_iff_surjective product).2 (TensorProduct.lid R R).surjective
  apply output_class_nonzero
  exact zero_of_epi_comp product (homology_pair.symm.trans h)


section ScalarFiveDinaturality

private lemma scale_comm (r : R) (f : V ⟶ V) : scale r ≫ f = f ≫ scale r := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact f.hom.map_smul r x

private def cochainFive : K ⟶ K where
  f _ := scale (5 : R)
  comm' i j _ := scale_comm 5 (K.d i j)

private def sourceChainFive : L ⟶ L where
  f _ := scale (5 : R)
  comm' i j _ := scale_comm 5 (L.d i j)

private lemma five_compatible (p q : ℕ) :
    (cochainFive.f p ⊗ₘ 𝟙 (L.X (p + q))) ≫ cap.pair p q =
      (𝟙 (K.X p) ⊗ₘ sourceChainFive.f (p + q)) ≫ cap.pair p q := by
  by_cases hp : p = 1
  · subst p
    change (scale (5 : R) ⊗ₘ 𝟙 V) ≫ product =
      (𝟙 V ⊗ₘ scale (5 : R)) ≫ product
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change ((5 : R) * (x : R)) * (y : R) = (x : R) * ((5 : R) * (y : R))
    ring
  · simp [cap, hp]

private lemma inputCycle_fixed : inputCycle ≫ L.cyclesMap sourceChainFive 2 = inputCycle := by
  apply (cancel_mono (L.iCycles 2)).1
  calc
    _ = inputCycle ≫ (L.cyclesMap sourceChainFive 2 ≫ L.iCycles 2) :=
      Category.assoc _ _ _
    _ = inputCycle ≫ (L.iCycles 2 ≫ sourceChainFive.f 2) :=
      congrArg (fun f : L.cycles 2 ⟶ L.X 2 => inputCycle ≫ f)
        (HomologicalComplex.cyclesMap_i sourceChainFive 2)
    _ = (inputCycle ≫ L.iCycles 2) ≫ sourceChainFive.f 2 :=
      (Category.assoc _ _ _).symm
    _ = scale (3 : R) ≫ scale (5 : R) :=
      congrArg (fun f : V ⟶ L.X 2 => f ≫ sourceChainFive.f 2) inputCycle_i
    _ = scale (3 : R) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (5 : R) * ((3 : R) * (x : R)) = (3 : R) * (x : R)
      rw [← mul_assoc, show (5 : R) * 3 = 3 by decide]
    _ = inputCycle ≫ L.iCycles 2 := inputCycle_i.symm

private lemma inputClass_fixed :
    (inputCycle ≫ L.homologyπ 2) ≫ L.homologyMap sourceChainFive 2 =
      inputCycle ≫ L.homologyπ 2 := by
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, inputCycle_fixed]

private def cochainRoute : V ⊗ V ⟶ M.homology 1 :=
  ((cochainCycle ≫ K.homologyπ 1) ⊗ₘ (inputCycle ≫ L.homologyπ 2)) ≫
    (K.homologyMap cochainFive 1 ⊗ₘ 𝟙 (L.homology 2)) ≫ cap.pairHomology 1 1

private def chainRoute : V ⊗ V ⟶ M.homology 1 :=
  ((cochainCycle ≫ K.homologyπ 1) ⊗ₘ (inputCycle ≫ L.homologyπ 2)) ≫
    (𝟙 (K.homology 1) ⊗ₘ L.homologyMap sourceChainFive 2) ≫ cap.pairHomology 1 1

private lemma five_routes_equal : cochainRoute = chainRoute := by
  have h := HomologicalComplex.CochainChainGradedPairing.pairHomology_dinaturality
    R cap cap cochainFive sourceChainFive five_compatible 1 1
  have hp := congrArg
    (fun f : K.homology 1 ⊗ L.homology 2 ⟶ M.homology 1 =>
      ((cochainCycle ≫ K.homologyπ 1) ⊗ₘ (inputCycle ≫ L.homologyπ 2)) ≫ f) h
  simpa only [cochainRoute, chainRoute, Category.assoc] using hp

private lemma chainRoute_class :
    chainRoute = product ≫ (outputCycle ≫ M.homologyπ 1) := by
  unfold chainRoute
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.comp_id, inputClass_fixed]
  exact homology_pair

private lemma represented_class_nonzero :
    product ≫ (outputCycle ≫ M.homologyπ 1) ≠ 0 := by
  intro h
  let : Epi product := (ModuleCat.epi_iff_surjective product).2 (TensorProduct.lid R R).surjective
  exact output_class_nonzero (zero_of_epi_comp product h)

/-- Both scalar-five maps are genuinely different from identity on the underlying unit. -/
example :
    (cochainFive.f 1).hom (1 : R) = (5 : R) ∧
    (sourceChainFive.f 2).hom (1 : R) = (5 : R) ∧ (5 : R) ≠ (1 : R) := by
  exact ⟨rfl, rfl, by decide⟩

/-- The two actual dinaturality routes retain the represented output class three. -/
example :
    cochainRoute = product ≫ (outputCycle ≫ M.homologyπ 1) ∧
    chainRoute = product ≫ (outputCycle ≫ M.homologyπ 1) :=
  ⟨five_routes_equal.trans chainRoute_class, chainRoute_class⟩

/-- Neither route kills the nonzero output class, despite the nonidentity input maps. -/
example : cochainRoute ≠ 0 ∧ chainRoute ≠ 0 := by
  constructor
  · intro h
    exact represented_class_nonzero
      ((five_routes_equal.trans chainRoute_class).symm.trans h)
  · intro h
    exact represented_class_nonzero (chainRoute_class.symm.trans h)

end ScalarFiveDinaturality

section ScalarTwoDinaturality

private def cochainTwo : K ⟶ K where
  f _ := scale (2 : R)
  comm' i j _ := scale_comm 2 (K.d i j)

private def sourceChainTwo : L ⟶ L where
  f _ := scale (2 : R)
  comm' i j _ := scale_comm 2 (L.d i j)

private lemma two_compatible (p q : ℕ) :
    (cochainTwo.f p ⊗ₘ 𝟙 (L.X (p + q))) ≫ cap.pair p q =
      (𝟙 (K.X p) ⊗ₘ sourceChainTwo.f (p + q)) ≫ cap.pair p q := by
  by_cases hp : p = 1
  · subst p
    change (scale (2 : R) ⊗ₘ 𝟙 V) ≫ product =
      (𝟙 V ⊗ₘ scale (2 : R)) ≫ product
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change ((2 : R) * (x : R)) * (y : R) = (x : R) * ((2 : R) * (y : R))
    ring
  · simp [cap, hp]

private lemma inputCycle_two_zero : inputCycle ≫ L.cyclesMap sourceChainTwo 2 = 0 := by
  apply (cancel_mono (L.iCycles 2)).1
  rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc, inputCycle_i,
    zero_comp]
  change scale (3 : R) ≫ scale (2 : R) = 0
  exact scale_comp_zero 3 2 (by decide)

private lemma inputClass_two_zero :
    (inputCycle ≫ L.homologyπ 2) ≫ L.homologyMap sourceChainTwo 2 = 0 := by
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    inputCycle_two_zero, zero_comp]

private lemma inputClass_nonzero : inputCycle ≫ L.homologyπ 2 ≠ 0 := by
  intro h
  apply represented_class_nonzero
  rw [← homology_pair, h, MonoidalPreadditive.tensor_zero, zero_comp]

private def cochainTwoRoute : V ⊗ V ⟶ M.homology 1 :=
  ((cochainCycle ≫ K.homologyπ 1) ⊗ₘ (inputCycle ≫ L.homologyπ 2)) ≫
    (K.homologyMap cochainTwo 1 ⊗ₘ 𝟙 (L.homology 2)) ≫ cap.pairHomology 1 1

private def chainTwoRoute : V ⊗ V ⟶ M.homology 1 :=
  ((cochainCycle ≫ K.homologyπ 1) ⊗ₘ (inputCycle ≫ L.homologyπ 2)) ≫
    (𝟙 (K.homology 1) ⊗ₘ L.homologyMap sourceChainTwo 2) ≫ cap.pairHomology 1 1

private lemma two_routes_equal : cochainTwoRoute = chainTwoRoute := by
  have h := HomologicalComplex.CochainChainGradedPairing.pairHomology_dinaturality
    R cap cap cochainTwo sourceChainTwo two_compatible 1 1
  have hp := congrArg
    (fun f : K.homology 1 ⊗ L.homology 2 ⟶ M.homology 1 =>
      ((cochainCycle ≫ K.homologyπ 1) ⊗ₘ (inputCycle ≫ L.homologyπ 2)) ≫ f) h
  simpa only [cochainTwoRoute, chainTwoRoute, Category.assoc] using hp

private lemma chainTwoRoute_zero : chainTwoRoute = 0 := by
  unfold chainTwoRoute
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
    inputClass_two_zero, MonoidalPreadditive.tensor_zero, zero_comp]

/-- The selected coefficient is moved by the source map, from nonzero three to zero. -/
example : (sourceChainTwo.f 2).hom (3 : R) = 0 ∧ (3 : R) ≠ 0 :=
  ⟨rfl, by decide⟩

/-- The same actual nonzero homology class is killed, so the induced map is detected. -/
example :
    (inputCycle ≫ L.homologyπ 2) ≫ L.homologyMap sourceChainTwo 2 = 0 ∧
      inputCycle ≫ L.homologyπ 2 ≠ 0 :=
  ⟨inputClass_two_zero, inputClass_nonzero⟩

/-- Both native dinaturality routes give zero, unlike the original nonzero pairing. -/
example : cochainTwoRoute = 0 ∧ chainTwoRoute = 0 ∧
    product ≫ (outputCycle ≫ M.homologyπ 1) ≠ 0 :=
  ⟨two_routes_equal.trans chainTwoRoute_zero, chainTwoRoute_zero, represented_class_nonzero⟩

end ScalarTwoDinaturality

end CochainChainSignedZModTests
