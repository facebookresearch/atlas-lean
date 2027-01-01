/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
public import MathlibExt.CategoryTheory.DGAlgebraCategoryModels

/-!
# The two actions on a right module over the enveloping DG category

At an object `x`, evaluate the module at `(op x, x)`. The second tensor factor acts on
the left. The first acts on the right after a Koszul sign. For the diagonal these are
the two products in the endomorphism DG algebra of `x`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory Opposite CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [CommRing k] {C : Type u} [DGCategory k C]
  (x : C) (V : RightModule k (Cᵒᵖ × C)) {p q n m : ℤ}

/-- The coefficient complex at the pair formed from `x`. -/
abbrev value := V.toEnrichedFunctor.obj (op (op x, x))

/-- The specialization of `SemilinearDGModuleRestrictions.moduleAction`
to homogeneous endomorphisms of the enveloping pair. -/
def act (e : DGHom k p (op x, x) (op x, x)) (z : (value x V).X n) (h : n + p = m) :
    (value x V).X m :=
  MathlibExt.CategoryTheory.SemilinearDGModuleRestrictions.moduleAction V e n m h z

/-- Write the action as the linear `cochainEval` of the module's DG map. -/
lemma act_eval (e : DGHom k p (op x, x) (op x, x)) (z : (value x V).X n) (h : n + p = m) :
    act x V e z h = cochainEval k z p m h (V.toEnrichedFunctor.dgMap p
      (X := op (op x, x)) (Y := op (op x, x)) e) := by
  rw [cochainEval_apply]
  rfl

/-- Left action of a homogeneous endomorphism via the second factor. -/
def leftAct (a : DGHom k p x x) (z : (value x V).X n) (h : p + n = m) : (value x V).X m :=
  act x V (dgTensorHom k (X := (op x, x)) (Y := (op x, x))
    (dgId k x) a (zero_add p)) z ((add_comm _ _).trans h)

/-- Right action of a homogeneous endomorphism via the first, opposite factor. -/
def rightAct (z : (value x V).X n) (a : DGHom k p x x) (h : n + p = m) : (value x V).X m :=
  (n * p).negOnePow • act x V (dgTensorHom k (X := (op x, x)) (Y := (op x, x))
    a (dgId k x) (add_zero p)) z h

section Products

variable {i j r s : ℤ}

private lemma left_tensor (a : DGHom k p x x) (b : DGHom k q x x) (c : DGHom k r x x)
    (h : q + r = i) (h' : p + i = m) (hs : p + r = s) :
    dgComp k (dgTensorHom k (X := (op x, x)) (Y := (op x, x)) (dgId k x) a (zero_add p))
        (dgTensorHom k (X := (op x, x)) (Y := (op x, x)) b c h) h' =
      (p * q).negOnePow • dgTensorHom k (X := (op x, x)) (Y := (op x, x))
        b (dgComp k a c hs) (by omega) := by
  subst s
  rw [dgComp_dgTensorHom, dgComp_op]
  simp only [zero_mul, Int.negOnePow_zero, one_smul]
  have aux (j : ℤ) (hj : q + 0 = j) (hm : j + (p + r) = m) :
      dgTensorHom k (X := (op x, x)) (Y := (op x, x))
        (dgComp k (C := C) (X := x) (Y := x) (Z := x) b (dgId k x) hj) (dgComp k a c rfl) hm =
      dgTensorHom k (X := (op x, x)) (Y := (op x, x)) b (dgComp k a c rfl) (by omega) := by
    obtain rfl : j = q := by omega
    rw [dgComp_dgId k b]
  exact congrArg ((p * q).negOnePow • ·) (aux (0 + q) (add_comm q 0) (by omega))

private lemma right_tensor (a : DGHom k p x x) (b : DGHom k q x x) (c : DGHom k r x x)
    (h : q + r = i) (h' : p + i = m) (hs : q + p = s) :
    dgComp k (dgTensorHom k (X := (op x, x)) (Y := (op x, x)) a (dgId k x) (add_zero p))
        (dgTensorHom k (X := (op x, x)) (Y := (op x, x)) b c h) h' =
      (p * q).negOnePow • dgTensorHom k (X := (op x, x)) (Y := (op x, x))
        (dgComp k (C := C) (X := x) (Y := x) (Z := x) b a hs) c (by omega) := by
  rw [dgComp_dgTensorHom, dgComp_op]
  simp only [zero_mul, Int.negOnePow_zero, one_smul]
  have aux (u v : ℤ) (hu : q + p = u) (hv : 0 + r = v) (hm : u + v = m) :
      dgTensorHom k (X := (op x, x)) (Y := (op x, x))
        ((p * q).negOnePow • dgComp k (C := C) (X := x) (Y := x) (Z := x) b a hu)
        (dgComp k (dgId k x) c hv) hm =
      (p * q).negOnePow • dgTensorHom k (X := (op x, x)) (Y := (op x, x))
        (dgComp k (C := C) (X := x) (Y := x) (Z := x) b a hs) c (by omega) := by
    obtain rfl : v = r := by omega
    obtain rfl : u = s := by omega
    rw [dgId_dgComp]
    simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul k]
    exact smul_dgTensorHom (R := k) (X := (op x, x)) (Y := (op x, x)) _ _ _ _
  exact aux (p + q) (0 + r) (add_comm _ _) rfl (by omega)

/-- Composition of the two actions at the enveloping pair by `dgMap_dgComp_v_apply`. -/
private lemma act_comp (a : DGHom k p (op x, x) (op x, x))
    (b : DGHom k q (op x, x) (op x, x)) (z : (value x V).X n)
    (hi : n + q = i) (hm : i + p = m) (hs : p + q = s) :
    act x V a (act x V b z hi) hm = act x V (dgComp k a b hs) z (by omega) := by
  simp only [act_eval, cochainEval_apply]
  exact (dgMap_dgComp_v_apply (op x, x) V.toEnrichedFunctor a b hs z i m hi (by omega)).symm

private lemma act_sign (e : DGHom k p (op x, x) (op x, x)) (z : (value x V).X n)
    (h : n + p = m) (w : ℤˣ) :
    act x V (w • e) z h = w • act x V e z h := by
  rw [act_eval, act_eval, map_zsmul_unit, map_zsmul_unit]

private lemma sign_act (e : DGHom k p (op x, x) (op x, x)) (z : (value x V).X n)
    (h : n + p = m) (w : ℤˣ) :
    act x V e (w • z) h = w • act x V e z h := by
  simp only [act_eval, cochainEval_apply, map_zsmul_unit]

/-- The left action respects composition in the given order. -/
lemma left_left (a : DGHom k p x x) (b : DGHom k q x x) (z : (value x V).X n)
    (hi : q + n = i) (hm : p + i = m) (hs : p + q = s) :
    leftAct x V a (leftAct x V b z hi) hm = leftAct x V (dgComp k a b hs) z (by omega) := by
  unfold leftAct
  rw [act_comp x V _ _ _ _ _ hs, left_tensor x _ _ _ _ _ hs, mul_zero,
    Int.negOnePow_zero, one_smul]

/-- The converted right action respects composition in the given order. -/
lemma right_right (z : (value x V).X n) (a : DGHom k p x x) (b : DGHom k q x x)
    (hi : n + p = i) (hm : i + q = m) (hs : p + q = s) :
    rightAct x V (rightAct x V z a hi) b hm = rightAct x V z (dgComp k a b hs) (by omega) := by
  unfold rightAct
  rw [sign_act, act_comp x V _ _ _ _ _ ((add_comm _ _).trans hs),
    right_tensor x _ _ _ _ _ hs, act_sign]
  simp only [smul_smul, ← Int.negOnePow_add]
  congr 1
  rw [Int.negOnePow_eq_iff]
  subst i s
  exact ⟨p * q, by ring⟩

/-- The two actions commute without any further sign. -/
lemma left_right (a : DGHom k p x x) (z : (value x V).X n) (b : DGHom k q x x)
    (hi : n + q = i) (hm : p + i = m) (hj : p + n = j) :
    leftAct x V a (rightAct x V z b hi) hm =
      rightAct x V (leftAct x V a z hj) b (by omega) := by
  unfold leftAct rightAct
  rw [sign_act, act_comp x V _ _ _ _ _ (rfl : p + q = p + q),
    act_comp x V _ _ _ _ _ (add_comm q p), left_tensor x _ _ _ _ _ (add_zero p),
    right_tensor x _ _ _ _ _ (zero_add q), dgComp_dgId k a, dgId_dgComp k b, mul_zero,
    Int.negOnePow_zero, one_smul, act_sign, smul_smul, ← Int.negOnePow_add,
    ← add_mul, add_comm n p, hj]

end Products

private lemma act_id (z : (value x V).X n) :
    act x V (dgTensorHom k (X := (op x, x)) (Y := (op x, x))
      (dgId k x) (dgId k x) (add_zero 0)) z (add_zero n) = z := by
  have e : dgId k (op (op x, x)) = dgTensorHom k (X := (op x, x)) (Y := (op x, x))
      (dgId k x) (dgId k x) (add_zero 0) := by
    rw [dgId_op, dgId_tensor]
    erw [dgId_op k x]
  rw [act_eval, ← e, EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex, cochainEval_apply]
  rfl

/-- The unit in the second factor acts by the identity. -/
lemma left_id (z : (value x V).X n) : leftAct x V (dgId k x) z (zero_add n) = z :=
  act_id x V z

/-- The unit in the first factor acts by the identity. -/
lemma right_id (z : (value x V).X n) : rightAct x V z (dgId k x) (add_zero n) = z := by
  rw [rightAct, mul_zero, Int.negOnePow_zero, one_smul, act_id]

section Naturality

variable {V W : RightModule k (Cᵒᵖ × C)} (f : V ⟶ W)

private lemma map_act (e : DGHom k p (op x, x) (op x, x)) (z : (value x V).X n)
    (h : n + p = m) :
    ((moduleComponent f (op (op x, x))).f m).hom (act x V e z h) =
      act x W e (((moduleComponent f (op (op x, x))).f n).hom z) h := by
  have he := Cochain.congr_v (f.dgComp_dgMap_dgApp
    (X := op (op x, x)) (Y := op (op x, x)) e) n m h
  simp only [dgComp_linearHomComplex, mul_zero, zero_mul, Int.negOnePow_zero, one_smul,
    Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v] at he
  simp only [act_eval, cochainEval_apply]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) z

/-- A module morphism intertwines the left actions at the chosen pair. -/
lemma map_left (a : DGHom k p x x) (z : (value x V).X n) (h : p + n = m) :
    ((moduleComponent f (op (op x, x))).f m).hom (leftAct x V a z h) =
      leftAct x W a (((moduleComponent f (op (op x, x))).f n).hom z) h :=
  map_act x f _ z ((add_comm _ _).trans h)

/-- A module morphism intertwines the signed right actions at the chosen pair. -/
lemma map_right (z : (value x V).X n) (a : DGHom k p x x) (h : n + p = m) :
    ((moduleComponent f (op (op x, x))).f m).hom (rightAct x V z a h) =
      rightAct x W (((moduleComponent f (op (op x, x))).f n).hom z) a h := by
  rw [rightAct, map_zsmul_unit, map_act]
  rfl

end Naturality

private lemma d_act (e : DGHom k p (op x, x) (op x, x)) (z : (value x V).X n)
    (h : n + p = m) :
    ((value x V).d m (m + 1)).hom (act x V e z h) =
      act x V (dgDifferential k p e) z (by omega) +
      p.negOnePow • act x V e (((value x V).d n (n + 1)).hom z) (by omega) := by
  let F := V.toEnrichedFunctor
  have he := F.dgMap_dgDifferential (X := op (op x, x)) (Y := op (op x, x)) e
  rw [dgDifferential_linearHomComplex] at he
  have he' := Cochain.congr_v he n (m + 1) (by omega)
  rw [δ_v p (p + 1) rfl _ n (m + 1) _ m (n + 1) (by omega) rfl,
    Int.negOnePow_add, Int.negOnePow_one, mul_neg_one, Units.smul_def, Units.val_neg,
    neg_smul, ← sub_eq_add_neg] at he'
  have he'' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he') z
  simp only [ModuleCat.hom_sub, ModuleCat.hom_comp, LinearMap.sub_apply,
    LinearMap.comp_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply] at he''
  simp only [act_eval, cochainEval_apply]
  exact (sub_eq_iff_eq_add.mp he''.symm)

/-- The differential obeys the graded Leibniz rule for the left action. -/
lemma d_left (a : DGHom k p x x) (z : (value x V).X n) (h : p + n = m) :
    ((value x V).d m (m + 1)).hom (leftAct x V a z h) =
      leftAct x V (dgDifferential k p a) z (by omega) +
      p.negOnePow • leftAct x V a (((value x V).d n (n + 1)).hom z) (by omega) := by
  unfold leftAct
  rw [d_act, dgDifferential_dgTensorHom, dgDifferential_op, dgDifferential_dgId,
    zero_dgTensorHom, zero_add, Int.negOnePow_zero, one_smul]

/-- The differential obeys the graded Leibniz rule for the converted right action. -/
lemma d_right (z : (value x V).X n) (a : DGHom k p x x) (h : n + p = m) :
    ((value x V).d m (m + 1)).hom (rightAct x V z a h) =
      rightAct x V (((value x V).d n (n + 1)).hom z) a (by omega) +
      n.negOnePow • rightAct x V z (dgDifferential k p a) (by omega) := by
  unfold rightAct
  rw [map_zsmul_unit, d_act, dgDifferential_dgTensorHom, dgDifferential_op,
    dgDifferential_dgId, dgTensorHom_zero, smul_zero, add_zero, smul_add,
    add_comm (_ • act _ _ _ _ _),
    smul_smul, smul_smul, add_mul, one_mul, Int.negOnePow_add, mul_add, mul_one,
    Int.negOnePow_add, mul_comm (n * p).negOnePow n.negOnePow, ← mul_assoc,
    Int.units_mul_self, one_mul]

section Free

/-- The right representable module at the pair `(op x, x)`. -/
abbrev freeModule (k : Type u) [CommRing k] {C : Type u} [DGCategory k C] (x : C) :
    RightModule k (Cᵒᵖ × C) := ⟨dgRepresentable k (op x, x)⟩

/-- Evaluate the representable action by `dgRepresentable_dgMap` and `dgPrecomp_v`. -/
private lemma free_act (e : DGHom k p (op x, x) (op x, x))
    (z : DGHom k n (op x, x) (op x, x)) (h : n + p = m) :
    act x (freeModule k x) e z h = dgComp k e z (by omega) := by
  rw [act_eval]
  unfold freeModule
  erw [dgRepresentable_dgMap k (op x, x) e, cochainEval_apply]
  exact dgPrecomp_v k _ e n m h z

/-- Left multiplication on a homogeneous pure tensor of the representable crosses
the opposite factor and multiplies the second factor. -/
lemma free_left {r s : ℤ} (a : DGHom k p x x) (b : DGHom k q x x) (c : DGHom k r x x)
    (h : q + r = n) (h' : p + n = m) (hs : p + r = s) :
    leftAct x (freeModule k x) a
        (dgTensorHom k (X := (op x, x)) (Y := (op x, x)) b c h) h' =
      (p * q).negOnePow • dgTensorHom k (X := (op x, x)) (Y := (op x, x))
        b (dgComp k a c hs) (by omega) := by
  rw [leftAct, free_act]
  exact left_tensor x a b c h h' hs

/-- Right multiplication on a homogeneous pure tensor of the representable crosses
the second factor and multiplies the first factor on the right. -/
lemma free_right {r s : ℤ} (b : DGHom k q x x) (c : DGHom k r x x) (a : DGHom k p x x)
    (h : q + r = n) (h' : n + p = m) (hs : q + p = s) :
    rightAct x (freeModule k x)
        (dgTensorHom k (X := (op x, x)) (Y := (op x, x)) b c h) a h' =
      (r * p).negOnePow • dgTensorHom k (X := (op x, x)) (Y := (op x, x))
        (dgComp k (C := C) (X := x) (Y := x) (Z := x) b a hs) c (by omega) := by
  subst n
  rw [rightAct, free_act, right_tensor x _ _ _ _ _ hs, smul_smul, add_mul,
    Int.negOnePow_add, mul_right_comm, mul_comm p q, Int.units_mul_self, one_mul]

end Free

section Diagonal

variable {B : DGCat k} (y : B) (D : EnvelopingModuleModel (diagonal B))

/-- Identification of the given diagonal value with the endomorphism complex. -/
def diagonalIso : value y D.module ≅ dgHomComplex k y y :=
  eqToIso (D.value_eq y (op y))

private lemma transport_eval {K L : Cochains k} (e : K = L)
    {f : DGHom k p K K} {g : DGHom k p L L} (hfg : HEq f g)
    (z : K.X n) (h : n + p = m) :
    (((eqToIso e).hom.f m).hom (cochainEval k z p m h f)) =
      cochainEval k (((eqToIso e).hom.f n).hom z) p m h g := by
  subst L
  rw [eq_of_heq hfg]
  rfl

private lemma diagonal_map {r : ℤ} (a : DGHom k p y y) (b : DGHom k q y y)
    (h : p + q = r) :
    HEq (D.module.toEnrichedFunctor.dgMap r
      (X := moduleIndex B B y (op y)) (Y := moduleIndex B B y (op y))
      (dgTensorHom k (X := (op y, y)) (Y := (op y, y)) a b h))
      (dgComp k (dgPostcomp k (op y) p a) (dgPrecomp k y q b) h) := by
  rw [dgTensorHom_def]
  refine (D.action_eq y y (op y) (op y) p q r a b h).trans (heq_of_eq ?_)
  change dgComp k (DGFunctor.dgApp k p (op y) ((dgYoneda k).dgMap p a))
    ((dgRepresentable k y).dgMap q (X := op y) (Y := op y) b) h = _
  rw [dgYoneda_dgMap]
  erw [dgApp_dgPostcompHom k a (op y), dgRepresentable_dgMap k y b]

/-- After transport by the diagonal value equality, the left action is composition
with the acting endomorphism first. -/
lemma diagonal_left (a : DGHom k p y y) (z : (value y D.module).X n) (h : p + n = m) :
    ((diagonalIso y D).hom.f m).hom (leftAct y D.module a z h) =
      dgComp k a (((diagonalIso y D).hom.f n).hom z) h := by
  have e := diagonal_map y D (dgId k y) a (zero_add p)
  rw [dgPostcomp_dgId, dgId_dgComp] at e
  rw [leftAct, act_eval]
  refine (transport_eval (D.value_eq y (op y)) e z ((add_comm _ _).trans h)).trans ?_
  rw [cochainEval_apply]
  exact dgPrecomp_v k y a n m ((add_comm _ _).trans h) _

/-- After transport by the diagonal value equality, the right action is composition
with the acting endomorphism last. -/
lemma diagonal_right (z : (value y D.module).X n) (a : DGHom k p y y) (h : n + p = m) :
    ((diagonalIso y D).hom.f m).hom (rightAct y D.module z a h) =
      dgComp k (((diagonalIso y D).hom.f n).hom z) a h := by
  have e := diagonal_map y D a (dgId k y) (add_zero p)
  erw [dgPrecomp_dgId, ← dgId_linearHomComplex k, dgComp_dgId] at e
  rw [rightAct, act_eval, map_zsmul_unit]
  refine (congrArg ((n * p).negOnePow • ·) (transport_eval (D.value_eq y (op y)) e z h)).trans ?_
  rw [cochainEval_apply]
  refine (congrArg ((n * p).negOnePow • ·) (dgPostcomp_v k y a n m h
    (((diagonalIso y D).hom.f n).hom z))).trans ?_
  rw [smul_smul, Int.units_mul_self, one_smul]

end Diagonal

section Algebra

variable (A : DGAlgebra k) (D : EnvelopingModuleModel (diagonal (algebraCategory A)))

/-- The unique object of the DG category of the algebra. -/
abbrev point : algebraCategory A := PUnit.unit

/-- At the single object, `endomorphism_multiply` identifies DG composition with the
algebra product in the sum degree. -/
lemma point_comp (a : A.X.X p) (b : A.X.X n) (h : p + n = m) :
    dgComp k (X := point A) (Y := point A) (Z := point A) a b h =
      multiplyHomogeneous A a b h :=
  (endomorphism_multiply (k := k) (point A) a b h).symm

/-- On the specified diagonal of a DG algebra, transport to the algebra identifies
the left action with its homogeneous multiplication. -/
lemma diagonal_left_mul (a : A.X.X p) (z : (value (point A) D.module).X n) (h : p + n = m) :
    ((diagonalIso (point A) D).hom.f m).hom (leftAct (point A) D.module a z h) =
      multiplyHomogeneous A a (((diagonalIso (point A) D).hom.f n).hom z) h :=
  (diagonal_left (point A) D a z h).trans (point_comp A _ _ h)

/-- On the specified diagonal of a DG algebra, transport to the algebra identifies
the signed right action with its homogeneous multiplication. -/
lemma diagonal_right_mul (z : (value (point A) D.module).X n) (a : A.X.X p) (h : n + p = m) :
    ((diagonalIso (point A) D).hom.f m).hom (rightAct (point A) D.module z a h) =
      multiplyHomogeneous A (((diagonalIso (point A) D).hom.f n).hom z) a h :=
  (diagonal_right (point A) D z a h).trans (point_comp A _ _ h)

end Algebra

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
