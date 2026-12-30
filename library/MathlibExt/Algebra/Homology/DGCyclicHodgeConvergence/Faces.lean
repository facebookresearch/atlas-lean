/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Words

/-!
# Bar faces with coefficients in an enveloping module

The initial face uses the right action. The middle faces use the given consecutive
products. The last face braids the last letter past the prefix and then uses the
left action.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory MonoidalCategory HomologicalComplex CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [CommRing k] (A : DGAlgebra k)

/-- A coefficient module is a right module over the native enveloping category. -/
abbrev Coeff := RightModule k (enveloping (algebraCategory A) (algebraCategory A))

variable (V : Coeff A) {p q r i j n m : ℤ}

/-- The coefficient complex at the unique pair of objects. -/
abbrev coeffValue := value (point A) V

/-- Length `l` bar chains with fixed coefficient module, in the internal grading. -/
abbrev block (l : ℕ) := coeffValue A V ⊗ tensorPower A.X l

/-- Right action as a bilinear map into the sum degree. -/
def rightPair (h : p + q = n) :
    (coeffValue A V).X p →ₗ[k] A.X.X q →ₗ[k] (coeffValue A V).X n :=
  LinearMap.mk₂ k (fun z a ↦ rightAct (point A) V z a h)
    (by intros; simp only [rightAct, act_eval, cochainEval_apply, map_add, smul_add])
    (by intros; simp only [rightAct, act_eval, cochainEval_apply, map_smul, smul_comm _ (_ : k)])
    (by
      intros
      simp only [rightAct, act_eval]
      erw [add_dgTensorHom, map_add, map_add, smul_add])
    (by
      intros
      simp only [rightAct, act_eval]
      erw [smul_dgTensorHom, map_smul, map_smul, smul_comm _ (_ : k)])

/-- Left action as a bilinear map into the sum degree. -/
def leftPair (h : p + q = n) :
    A.X.X p →ₗ[k] (coeffValue A V).X q →ₗ[k] (coeffValue A V).X n :=
  LinearMap.mk₂ k (fun a z ↦ leftAct (point A) V a z h)
    (by
      intros
      simp only [leftAct, act_eval]
      erw [dgTensorHom_add, map_add, map_add])
    (by
      intros
      simp only [leftAct, act_eval]
      erw [dgTensorHom_smul, map_smul, map_smul])
    (by intros; simp only [leftAct, act_eval, cochainEval_apply, map_add])
    (by intros; simp only [leftAct, act_eval, cochainEval_apply, map_smul])

/-- Right action as a chain map. -/
def rightAction : coeffValue A V ⊗ A.X ⟶ coeffValue A V where
  f _ := tensorLift _ _ (fun _ _ h ↦ rightPair A V h)
  comm' n m h := by
    change n + 1 = m at h
    subst m
    refine tensor_ext fun p q e x y ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, tensor_d e rfl,
      map_add, map_zsmul_unit, tensorLift_apply]
    exact d_right (point A) V x y e

/-- Left action as a chain map. -/
def leftAction : A.X ⊗ coeffValue A V ⟶ coeffValue A V where
  f _ := tensorLift _ _ (fun _ _ h ↦ leftPair A V h)
  comm' n m h := by
    change n + 1 = m at h
    subst m
    refine tensor_ext fun p q e x y ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, tensor_d e rfl,
      map_add, map_zsmul_unit, tensorLift_apply]
    exact d_left (point A) V x y e

/-- Use the first letter of a nonempty word to act on the right. -/
def initial (l : ℕ) : block A V (l + 1) ⟶ block A V l :=
  (α_ _ _ _).inv ≫ (rightAction A V ⊗ₘ 𝟙 (tensorPower A.X l))

/-- Use the last letter of a nonempty word to act on the left after cyclic rotation. -/
def terminalFace (l : ℕ) : block A V (l + 1) ⟶ block A V l :=
  (𝟙 (coeffValue A V) ⊗ₘ (splitEnd A.X l).hom) ≫
    (α_ _ _ _).inv ≫ (β_ (block A V l) A.X).hom ≫ (α_ _ _ _).inv ≫
    (leftAction A V ⊗ₘ 𝟙 (tensorPower A.X l))

/-- The initial face on a word with given first letter. -/
lemma initial_apply (l : ℕ) (h : p + q = i) (e : q + r = j) (d : p + j = n)
    (x : (coeffValue A V).X p) (a : A.X.X q) (y : (tensorPower A.X l).X r) :
    ((initial A V l).f n).hom (tensorElement (coeffValue A V) (A.X ⊗ tensorPower A.X l) d x
      (tensorElement A.X _ e a y)) =
    tensorElement (coeffValue A V) _ (by omega : i + r = n) (rightAct (point A) V x a h) y := by
  unfold initial
  simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [tensor_assoc_inv h e d]
  rw [tensor_map, id_f, ModuleCat.hom_id, LinearMap.id_apply]
  unfold rightAction
  rw [tensorLift_apply]
  rfl

/-- The terminal face on a word with given last letter. The letter crosses the
coefficient and every letter in the prefix. -/
lemma terminal_apply (l : ℕ) (h : r + p = i) (e : q + r = j) (d : p + j = n)
    (x : (coeffValue A V).X p) (y : (tensorPower A.X l).X q) (a : A.X.X r) :
    ((terminalFace A V l).f n).hom (tensorElement (coeffValue A V) _ d x (snoc A.X l e y a)) =
      ((p + q) * r).negOnePow •
        tensorElement (coeffValue A V) _ (by omega : i + q = n) (leftAct (point A) V a x h) y := by
  unfold terminalFace
  simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [tensor_map, splitEnd_snoc, id_f, ModuleCat.hom_id, LinearMap.id_apply,
    tensor_assoc_inv rfl e d, tensor_braid, map_zsmul_unit, tensor_assoc_inv h,
    map_zsmul_unit, tensor_map, id_f, ModuleCat.hom_id, LinearMap.id_apply]
  unfold leftAction
  rw [tensorLift_apply]
  rfl

/-- The noncyclic coefficient faces, with face zero acting on the coefficient
and each later face multiplying adjacent letters. -/
def straight : (l : ℕ) → Fin (l + 1) → (block A V (l + 1) ⟶ block A V l)
  | 0, _ => initial A V 0
  | l + 1, t => Fin.cases (initial A V (l + 1))
      (fun u ↦ 𝟙 (coeffValue A V) ⊗ₘ internalFace A l u) t

/-- Coefficient faces, indexed from the initial right action through the
cyclic left action. -/
def face (l : ℕ) (t : Fin (l + 2)) : block A V (l + 1) ⟶ block A V l :=
  Fin.lastCases (terminalFace A V l) (straight A V l) t

/-- The zeroth noncyclic face acts on the coefficient from the right. -/
lemma straight_zero (l : ℕ) : straight A V l 0 = initial A V l := by
  cases l <;> simp only [straight, Fin.cases_zero]

/-- Nonzero noncyclic faces act within the word of algebra elements. -/
lemma straight_succ (l : ℕ) (t : Fin (l + 1)) :
    straight A V (l + 1) t.succ = 𝟙 (coeffValue A V) ⊗ₘ internalFace A l t := by
  simp only [straight, Fin.cases_succ]

/-- All but the last coefficient face are noncyclic. -/
lemma face_castSucc (l : ℕ) (t : Fin (l + 1)) :
    face A V l t.castSucc = straight A V l t := by
  simp only [face, Fin.lastCases_castSucc]

/-- The last coefficient face is the cyclic face. -/
lemma face_last (l : ℕ) : face A V l (Fin.last _) = terminalFace A V l := by
  simp only [face, Fin.lastCases_last]

/-- Internal multiplication on the leading pair of a word. -/
lemma head_apply (l : ℕ) (h : p + q = i) (e : q + r = j) (d : p + j = n)
    (x : A.X.X p) (a : A.X.X q) (y : (tensorPower A.X l).X r) :
    ((internalFace A l 0).f n).hom (tensorElement A.X (A.X ⊗ tensorPower A.X l) d x
      (tensorElement A.X _ e a y)) =
    tensorElement A.X _ (by omega : i + r = n) (multiplyHomogeneous A x a h) y := by
  have hf : internalFace A l 0 = (α_ A.X A.X (tensorPower A.X l)).inv ≫
      (MonObj.mul (X := A.X) ⊗ₘ 𝟙 (tensorPower A.X l)) := by
    cases l <;> simp only [internalFace, Fin.cases_zero]
  rw [hf, comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [tensor_assoc_inv h e d]
  erw [tensor_map (MonObj.mul (X := A.X)) (𝟙 (tensorPower A.X l))]
  rfl

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
