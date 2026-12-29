/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGDiagramBarTotal
import MathlibExt.CategoryTheory.DGPerfectExtension.AttachmentLifts

/-!
# The full projective bar replacement of a diagram of DG modules

For a diagram of right DG modules over a field, appending the target contracts the
augmented bar at each object. If every module in the diagram is cofibrant, the bar is
projectively cofibrant. Given a pointwise trivial fibration, any map from the bar to its
target admits a lift. We choose lifts on paths ending with an identity leg and extend
by postcomposing the terminal leg.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels MathlibExt.CategoryTheory.DGModuleCochain
open MathlibExt.CategoryTheory.DGModuleDiagramModels
open MathlibExt.CategoryTheory.DGModuleBarDiagramModels
open MathlibExt.CategoryTheory.DGModuleBarDiagramModels.BasedChain
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.CategoryTheory.DGModuleAcyclicHom (moduleCycle_comp moduleComponent_f_eq
  dgDifferential_moduleCycle)
open CochainComplex.HomComplex

universe u

noncomputable section

namespace MathlibExt.CategoryTheory.DGModuleBarDiagramModels.BarTotal

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {C : DGCat k} {J : Type u} [Category.{u} J]
variable (D : J ⥤ RightModule k C) {i j j' : J} {n : ℕ} {x : Cᵒᵖ}
variable {M N V : RightModule k C} {p : ℤ}

private def augPart : ∀ n, Layer D D n
  | 0, _, c => moduleCycle (D.map c.terminal)
  | _ + 1, _, _ => 0

private lemma aug_faces (c : BarChain J (n + 1) j) :
    dgDifferential k _ (augPart D (n + 1) j c) = boundary D (augPart D n) c := by
  rw [augPart, map_zero, boundary]
  have ez {r s : ℤ} {X : Cochains k} (h : r = s) (a : X.X r) (ha : a = 0) :
      0 = degreeCast X h a := by rw [ha, map_zero]
  apply ez
  cases n with
  | zero =>
    have e (i : Fin 2) :
        dgComp k (moduleCycle (D.map (c.firstMap i))) (moduleCycle (D.map (c.face i).terminal))
          (zero_add 0) = moduleCycle (D.map
            (c.sequence.map (homOfLE (Fin.zero_le (Fin.last 1))) ≫ c.terminal)) := by
      rw [← moduleCycle_comp, ← D.map_comp, face_terminal]
    erw [Fin.sum_univ_two, augPart, augPart, e 0, e 1]
    simp
  | succ n =>
    apply Finset.sum_eq_zero
    intro i _
    rw [augPart, dgComp_zero, smul_zero]

private def augCocone : BarTotal.Cocone D D where
  part := augPart D
  closed _ c := (mem_dgCycles k).mp (DGFunctor.homEquivDGCycles k _ _ (D.map c.terminal)).property
  faces _ _ c := aug_faces D c
  natural n j j' a c := by
    cases n with
    | zero =>
      change dgComp k (moduleCycle (D.map c.terminal)) (moduleCycle (D.map a)) rfl =
        moduleCycle (D.map (c.terminal ≫ a))
      rw [← moduleCycle_comp, D.map_comp]
    | succ n => simp only [augPart, zero_dgComp]

/-- Augment vertices along the terminal leg and kill paths of positive length. -/
public def augmentation : diagram D ⟶ D := (augCocone D).assemble

/-- For a length-zero path in a diagram of right DG modules over a field, the augmentation
sends its cell to the module map along its terminal arrow. -/
public theorem augmentation_zero (c : BarChain J 0 j) :
    dgComp k (cell D 0 j c) (moduleCycle ((augmentation D).app j)) rfl =
      moduleCycle (D.map c.terminal) := (augCocone D).cell_assemble c

/-- For a diagram of right DG modules over a field, the augmentation kills the cell of every
positive-length path. -/
public theorem augmentation_positive (c : BarChain J (n + 1) j) :
    dgComp k (cell D (n + 1) j c) (moduleCycle ((augmentation D).app j)) (add_zero _) = 0 :=
  (augCocone D).cell_assemble c

private abbrev aug (j : J) (x : Cᵒᵖ) : total D j x ⟶ coeff D j x :=
  moduleComponent ((augmentation D).app j) x

private lemma via_aug_zero (c : BarChain J 0 j) (x : Cᵒᵖ) (r : ℤ) :
    via D (base c) x r r (by omega) ≫ (aug D j x).f r =
      (moduleComponent (D.map c.terminal) x).f r := by
  have e := congrArg (component (M := D.obj (c.sequence.obj 0)) (N := D.obj j) x r r (add_zero r))
    (augmentation_zero D c)
  erw [component_post, component_cell, component_apply, ← moduleComponent_f_eq] at e
  exact e

private lemma via_aug_succ (c : BarChain J (n + 1) j) (x : Cᵒᵖ) (s r : ℤ)
    (h : s = r + ↑(n + 1)) : via D (base c) x s r h ≫ (aug D j x).f r = 0 := by
  have e := congrArg (component (M := D.obj (c.sequence.obj 0)) (N := D.obj j)
    (n := -((n + 1 : ℕ) : ℤ)) x s r (by omega)) (augmentation_positive D c)
  rw [component_post, component_cell, map_zero] at e
  exact e

private def unit (j : J) (x : Cᵒᵖ) : coeff D j x ⟶ total D j x where
  f r := via D (vertex (𝟙 j)) x r r (by omega)
  comm' r s h := by
    obtain rfl : s = r + 1 := h.symm
    exact via_d_zero D (vertex (𝟙 j)) x r r (by omega)

private lemma unit_aug (j : J) (x : Cᵒᵖ) : unit D j x ≫ aug D j x = 𝟙 _ := by
  ext1 r
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  have e := via_aug_zero D (⟨ComposableArrows.mk₀ j, 𝟙 j⟩ : BarChain J 0 j) x r
  dsimp only at e
  erw [D.map_id j, show moduleComponent (𝟙 (D.obj j)) x = 𝟙 _ from
    (moduleEvaluationFunctor x).map_id _, HomologicalComplex.id_f] at e
  exact e

private lemma via_aug_unit (c : BarChain J 0 j) (x : Cᵒᵖ) (r : ℤ) :
    via D (base c) x r r (by omega) ≫ (aug D j x ≫ unit D j x).f r =
      via D (vertex c.terminal) x r r (by omega) := by
  rw [HomologicalComplex.comp_f, ← Category.assoc, via_aug_zero]
  change _ ≫ via D (vertex (𝟙 j)) x r r (by omega) = _
  rw [← via_pre]
  simp [pre, vertex]

-- The extra degeneracy lowers total degree by one, without changing the coefficient degree.
private def extra (j : J) (x : Cᵒᵖ) (r t : ℤ) (h : r + -1 = t) : term D j x r ⟶ term D j x t :=
  desc D j x r fun n c s hs =>
    ((n : ℤ) + 1).negOnePow • via D (base c).append x s t (by omega)

private lemma via_extra (c : BasedChain i n j) (x : Cᵒᵖ) (r t : ℤ) (h : r + -1 = t)
    (s : ℤ) (hs : s = r + n) : via D c x s r hs ≫ extra D j x r t h =
      ((n : ℤ) + 1).negOnePow • via D c.append x s t (by omega) := by
  conv_lhs => rw [← pre_base c, via_pre, Category.assoc, extra, via_desc]
  rw [Linear.comp_units_smul, ← via_pre, ← append_pre, pre_base]

private lemma extra_d (c : BasedChain i n j) (x : Cᵒᵖ) (s r t : ℤ)
    (hs : s = r + n) (h : r + -1 = t) :
    via D c x s r hs ≫ extra D j x r t h ≫ (total D j x).d t r =
      (coeff D i x).d s (s + 1) ≫ via D c.append x (s + 1) r (by omega) +
      ((n : ℤ) + 1).negOnePow • (∑ u : Fin (n + 1), (-1 : ℤ) ^ u.val •
        via D (c.append.face u.castSucc) x s r hs) + via D c x s r hs := by
  have e : r = t + 1 := by omega
  subst e
  rw [← Category.assoc, via_extra, Linear.units_smul_comp, via_d_succ,
    Fin.sum_univ_castSucc, append_face_last, smul_add, smul_add, smul_smul,
    Int.units_mul_self, one_smul]
  have sign (z : (coeff D i x).X s ⟶ term D j x (t + 1)) :
      ((n : ℤ) + 1).negOnePow • ((-1 : ℤ) ^ (n + 1) • z) = z := by
    have hh : (-1 : ℤ) ^ (n + 1) = (((n : ℤ) + 1).negOnePow : ℤ) := by
      rw [← Int.coe_negOnePow_natCast, Nat.cast_succ]
    rw [hh, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul]
  simp only [Fin.val_last, Fin.val_castSucc, sign]
  exact (add_assoc _ _ _).symm

private lemma contraction_on (c : BarChain J n j) (x : Cᵒᵖ) (s r : ℤ) (hs : s = r + n) :
    (show (coeff D (c.sequence.obj 0) x).X s ⟶ term D j x r from
      via D (base c) x s r hs ≫ extra D j x r (r - 1) (by omega) ≫ (total D j x).d (r - 1) r) +
      via D (base c) x s r hs ≫ (total D j x).d r (r + 1) ≫ extra D j x (r + 1) r (by omega) +
      (show (coeff D (c.sequence.obj 0) x).X s ⟶ term D j x r from
        via D (base c) x s r hs ≫ (aug D j x ≫ unit D j x).f r) = via D (base c) x s r hs := by
  rw [extra_d, ← Category.assoc _ ((total D j x).d r (r + 1))]
  cases n with
  | zero =>
    have e : s = r := by omega
    subst e
    rw [via_d_zero, Category.assoc _ _ (extra D j x _ _ _), via_extra, via_aug_unit,
      Fin.sum_univ_one, show (0 : Fin 1).castSucc = 0 from rfl, append_face_zero]
    simp only [base, Category.id_comp, Fin.val_zero, pow_zero, one_smul, Nat.cast_zero,
      zero_add, Int.negOnePow_one, Units.neg_smul, comp_neg]
    abel
  | succ n =>
    have sign : ((↑(n + 1 : ℕ) : ℤ) + 1).negOnePow = -((n : ℤ) + 1).negOnePow := by
      rw [Nat.cast_succ, Int.negOnePow_succ]
    rw [via_d_succ, add_comp, Linear.units_smul_comp, Category.assoc _ _ (extra D j x _ _ _),
      via_extra, Linear.comp_units_smul, sign, Units.neg_smul, Units.neg_smul, smul_neg,
      smul_smul, Int.units_mul_self, one_smul, sum_comp, HomologicalComplex.comp_f,
      ← Category.assoc _ ((aug D j x).f r), via_aug_succ, zero_comp, add_zero]
    simp only [zsmul_comp, via_extra, append_face, Finset.smul_sum,
      smul_comm (_ : ℤˣ) (_ : ℤ)]
    abel

private def contraction (j : J) (x : Cᵒᵖ) :
    Homotopy (𝟙 (total D j x)) (aug D j x ≫ unit D j x) := by
  refine (Cochain.equivHomotopy _ _).symm
    ⟨Cochain.mk (extra D j x), Cochain.ext _ _ fun r s h => ?_⟩
  obtain rfl : s = r := by omega
  rw [Cochain.ofHom_v, HomologicalComplex.id_f, Cochain.add_v, Cochain.ofHom_v,
    δ_v (-1) 0 rfl _ s s _ (s - 1) (s + 1) rfl rfl, Int.negOnePow_zero, one_smul,
    Cochain.mk_v, Cochain.mk_v]
  refine hom_ext D fun n c => ?_
  rw [comp_add, comp_add]
  exact (Category.comp_id _).trans (contraction_on D c x _ _ rfl).symm

/-- The augmentation at each diagram index is surjective in every degree and a
quasi-isomorphism, witnessed by a section and an objectwise contraction. -/
public theorem augmentation_trivial (j : J) :
    IsModuleTrivialFibration ((augmentation D).app j) := by
  intro x
  let E : HomotopyEquiv (total D j x) (coeff D j x) :=
    ⟨aug D j x, unit D j x, (contraction D j x).symm, Homotopy.ofEq (unit_aug D j x)⟩
  refine ⟨E.quasiIso_hom, fun r z => ⟨(unit D j x).f r z, ?_⟩⟩
  have h : (unit D j x).f r ≫ (aug D j x).f r = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, unit_aug, HomologicalComplex.id_f]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) z

section Lifting

variable {U W : J ⥤ RightModule k C} {P : RightModule k C}

-- Only degree-zero arrows are used for whiskering. Packaging the operations as
-- linear maps lets the alternating sums pass through them unchanged.
private def before (f : M ⟶ N) : DGHom k p N V →ₗ[k] DGHom k p M V where
  toFun a := dgComp k (moduleCycle f) a (zero_add _)
  map_add' _ _ := dgComp_add k _ _ _ _
  map_smul' _ _ := dgComp_smul k _ _ _ _

private def after (f : N ⟶ V) : DGHom k p M N →ₗ[k] DGHom k p M V where
  toFun a := dgComp k a (moduleCycle f) (add_zero _)
  map_add' _ _ := add_dgComp k _ _ _ _
  map_smul' _ _ := smul_dgComp k _ _ _ _

private lemma before_d (f : M ⟶ N) (a : DGHom k p N V) :
    dgDifferential k p (before f a) = before f (dgDifferential k p a) :=
  MathlibExt.DGPerfectExtension.d_pre _ (dgDifferential_moduleCycle f) a

private lemma after_d (f : N ⟶ V) (a : DGHom k p M N) :
    dgDifferential k p (after f a) = after f (dgDifferential k p a) :=
  MathlibExt.DGPerfectExtension.d_post a _ (dgDifferential_moduleCycle f)

private lemma after_after (f : N ⟶ V) (g : V ⟶ P) (a : DGHom k p M N) :
    after g (after f a) = after (f ≫ g) a := by
  change dgComp k (dgComp k a (moduleCycle f) (add_zero _)) (moduleCycle g) (add_zero _) =
    dgComp k a (moduleCycle (f ≫ g)) (add_zero _)
  rw [dgComp_assoc k _ _ _ _ rfl (by omega), ← moduleCycle_comp]

private lemma before_before (f : M ⟶ N) (g : N ⟶ V) (a : DGHom k p V P) :
    before f (before g a) = before (f ≫ g) a := by
  change dgComp k (moduleCycle f) (dgComp k (moduleCycle g) a (zero_add _)) (zero_add _) =
    dgComp k (moduleCycle (f ≫ g)) a (zero_add _)
  rw [← dgComp_assoc k _ _ _ rfl (zero_add _) (by omega), ← moduleCycle_comp]

private lemma after_before (f : M ⟶ N) (g : V ⟶ P) (a : DGHom k p N V) :
    after g (before f a) = before f (after g a) :=
  MathlibExt.DGPerfectExtension.pre_post (moduleCycle f) a (moduleCycle g)

private lemma d_cast {q : ℤ} (h : p = q) (a : DGHom k p M N) :
    dgDifferential k q (degreeCast (dgHomComplex k M N) h a) =
      degreeCast (dgHomComplex k M N) (show p + 1 = q + 1 by omega) (dgDifferential k p a) := by
  have e {i j : ℤ} (hij : i = j) :
      degreeCast (dgHomComplex k M N) hij = castDeg k (X := M) (Y := N) hij := by
    subst j
    ext v
    rw [castDeg_self]
    rfl
  rw [e, e]
  exact d_castDeg k h (congrArg (· + 1) h) a

private lemma before_cast {q : ℤ} (f : M ⟶ N) (h : p = q) (a : DGHom k p N V) :
    before f (degreeCast (dgHomComplex k N V) h a) =
      degreeCast (dgHomComplex k M V) h (before f a) := by subst q; rfl

private lemma after_cast {q : ℤ} (f : N ⟶ V) (h : p = q) (a : DGHom k p M N) :
    after f (degreeCast (dgHomComplex k M N) h a) =
      degreeCast (dgHomComplex k M V) h (after f a) := by subst q; rfl

private def atPath (f : Layer D U n) (b : BasedChain i n j) :
    DGHom k (-(n : ℤ)) (D.obj i) (U.obj j) := before (D.map b.start) (f j b.path)

private lemma boundary_eq (f : Layer D U n) (c : BarChain J (n + 1) j) :
    boundary D f c = degreeCast (dgHomComplex k (D.obj (c.sequence.obj 0)) (U.obj j))
      (show -(n : ℤ) = -((n + 1 : ℕ) : ℤ) + 1 by omega)
      (∑ t : Fin (n + 2), (-1 : ℤ) ^ t.val • before (D.map (c.firstMap t)) (f j (c.face t))) := rfl

private lemma atPath_face (f : Layer D U n) (b : BasedChain i (n + 1) j) (t : Fin (n + 2)) :
    before (D.map b.start) (before (D.map (b.path.firstMap t)) (f j (b.path.face t))) =
      atPath D f (b.face t) := by
  rw [before_before, ← D.map_comp]
  rfl

private lemma before_boundary (f : Layer D U n) (b : BasedChain i (n + 1) j) :
    before (D.map b.start) (boundary D f b.path) =
      degreeCast (dgHomComplex k (D.obj i) (U.obj j))
        (show -(n : ℤ) = -((n + 1 : ℕ) : ℤ) + 1 by omega)
        (∑ t : Fin (n + 2), (-1 : ℤ) ^ t.val • atPath D f (b.face t)) := by
  rw [boundary_eq, before_cast, map_sum]
  simp only [map_zsmul, atPath_face]

private lemma boundary_base (f : Layer D U n) (c : BarChain J (n + 1) j) :
    boundary D f c = degreeCast (dgHomComplex k (D.obj (c.sequence.obj 0)) (U.obj j))
      (show -(n : ℤ) = -((n + 1 : ℕ) : ℤ) + 1 by omega)
      (∑ t : Fin (n + 2), (-1 : ℤ) ^ t.val • atPath D f ((base c).face t)) := by
  rw [boundary_eq]
  simp only [atPath, face_eq, base, Category.id_comp]

private def Ready (f : Layer D U n) : Prop :=
  ∀ j (c : BarChain J (n + 1) j), dgDifferential k _ (boundary D f c) = 0

private lemma ready_zero (f : Layer D U 0) (h : ∀ j c, dgDifferential k _ (f j c) = 0) :
    Ready D f := by
  intro j c
  rw [boundary_eq, d_cast, map_sum]
  simp only [map_zsmul, before_d, h, map_zero, smul_zero, Finset.sum_const_zero]

private lemma ready_succ (f : Layer D U n) (g : Layer D U (n + 1))
    (h : ∀ j c, dgDifferential k _ (g j c) = boundary D f c) : Ready D g := by
  intro j c
  have e (b : BasedChain (c.sequence.obj 0) (n + 1) j) :
      dgDifferential k _ (atPath D g b) = degreeCast (dgHomComplex k (D.obj (c.sequence.obj 0))
        (U.obj j)) (show -(n : ℤ) = -((n + 1 : ℕ) : ℤ) + 1 by omega)
        (∑ t : Fin (n + 2), (-1 : ℤ) ^ t.val • atPath D f (b.face t)) := by
    rw [atPath, before_d, h, before_boundary]
  rw [boundary_base, d_cast, map_sum]
  simp only [map_zsmul, e]
  simp only [← map_zsmul, ← map_sum, sum_face_face, map_zero]

private def Compatible (f : Layer D U n) : Prop :=
  ∀ j j' (a : j ⟶ j') c, after (U.map a) (f j c) = f j' (c.postcompose a)

private lemma boundary_natural {f : Layer D U n} (hf : Compatible D f) (a : j ⟶ j')
    (c : BarChain J (n + 1) j) :
    after (U.map a) (boundary D f c) = boundary D f (c.postcompose a) := by
  have e (b : BasedChain (c.sequence.obj 0) n j) :
      after (U.map a) (atPath D f b) = atPath D f (b.post a) := by
    rw [atPath, after_before, hf]
    rfl
  rw [boundary_base, after_cast, map_sum, boundary_base]
  change _ = degreeCast _ _ (∑ t : Fin (n + 2), (-1 : ℤ) ^ t.val •
    atPath D f (((base c).post a).face t))
  simp only [map_zsmul, e, face_post]

private lemma boundary_map (π : U ⟶ W) (f : Layer D U n) (g : Layer D W n)
    (h : ∀ j c, after (π.app j) (f j c) = g j c) (c : BarChain J (n + 1) j) :
    after (π.app j) (boundary D f c) = boundary D g c := by
  rw [boundary_eq, after_cast, map_sum, boundary_eq]
  simp only [map_zsmul, after_before, h]

variable {D} (π : U ⟶ W) (F : diagram D ⟶ W)

private def image (n : ℕ) : Layer D W n := fun j c => after (F.app j) (cell D n j c)

private lemma image_natural (a : j ⟶ j') (c : BarChain J n j) :
    after (W.map a) (image F n j c) = image F n j' (c.postcompose a) := by
  have hc : after ((diagram D).map a) (cell D n j c) = cell D n j' (c.postcompose a) :=
    cell_natural D a c
  rw [image, after_after, ← F.naturality, ← after_after, hc]
  rfl

private lemma image_boundary (c : BarChain J (n + 1) j) :
    dgDifferential k _ (image F (n + 1) j c) = boundary D (image F n) c := by
  rw [image, after_d, cell_boundary]
  exact boundary_map D F (cell D n) (image F n) (fun _ _ => rfl) c

private structure Stage (n : ℕ) where
  part : Layer D U n
  natural : Compatible D part
  projects : ∀ j c, after (π.app j) (part j c) = image F n j c
  ready : Ready D part

variable (pointwise : ∀ j, IsCofibrantModule (D.obj j))
  (hπ : ∀ j, IsModuleTrivialFibration (π.app j))

-- For a fixed length, the free choices are exactly the sequences with identity terminal leg.
private def generator (s : ComposableArrows J n) : BarChain J n (s.obj (Fin.last n)) :=
  ⟨s, 𝟙 _⟩

private lemma on_generator {m : ℤ}
    (u : ∀ j (c : BarChain J n j), DGHom k m (D.obj (c.sequence.obj 0)) (U.obj j))
    (hu : ∀ j j' (a : j ⟶ j') c, after (U.map a) (u j c) = u j' (c.postcompose a))
    (c : BarChain J n j) :
    after (U.map c.terminal) (u _ (generator c.sequence)) = u j c := by
  rcases c with ⟨s, a⟩
  rw [hu]
  let v : (s.obj (Fin.last n) ⟶ j) → DGHom k m (D.obj (s.obj 0)) (U.obj j) :=
    fun t => u j ⟨s, t⟩
  exact congrArg v (Category.id_comp a)

include pointwise hπ in
private lemma choose_stage (n : ℕ)
    (b : ∀ j (c : BarChain J n j), DGHom k (-(n : ℤ) + 1) (D.obj (c.sequence.obj 0)) (U.obj j))
    (bn : ∀ j j' (a : j ⟶ j') c, after (U.map a) (b j c) = b j' (c.postcompose a))
    (bc : ∀ j c, dgDifferential k _ (b j c) = 0)
    (bp : ∀ j c, dgDifferential k _ (image F n j c) = after (π.app j) (b j c))
    (next : ∀ g : Layer D U n, (∀ j c, dgDifferential k _ (g j c) = b j c) → Ready D g) :
    ∃ S : Stage π F n, ∀ j c, dgDifferential k _ (S.part j c) = b j c := by
  have localLift (s : ComposableArrows J n) :
      ∃ a : DGHom k (-(n : ℤ)) (D.obj (s.obj 0)) (U.obj (s.obj (Fin.last n))),
        after (π.app _) a = image F n _ (generator s) ∧
        dgDifferential k _ a = b _ (generator s) :=
    lift_with_differential (pointwise _) _ (hπ _) _ _ (bc _ (generator s)) (bp _ (generator s))
  choose g proj dif using localLift
  let u : Layer D U n := fun _ c => after (U.map c.terminal) (g c.sequence)
  have hu (j : J) (c : BarChain J n j) : dgDifferential k _ (u j c) = b j c := by
    dsimp only [u]
    rw [after_d, dif]
    exact on_generator b bn c
  refine ⟨⟨u, ?_, ?_, next u hu⟩, hu⟩
  · intro j j' a c
    dsimp only [u, BarChain.postcompose]
    rw [after_after, U.map_comp]
  · intro j c
    dsimp only [u]
    rw [after_after, π.naturality, ← after_after, proj]
    exact on_generator (image F n) (fun _ _ => image_natural F) c

include pointwise hπ in
private lemma lift_layers :
    ∃ L : BarTotal.Cocone D U, ∀ n j c, after (π.app j) (L.part n j c) = image F n j c := by
  obtain ⟨zeroStage, hz⟩ := choose_stage π F pointwise hπ 0 (fun _ _ => 0)
    (by intros; rw [map_zero]) (by intros; rw [map_zero])
    (by
      intro j c
      rw [image, after_d, map_zero]
      erw [cell_closed D c, map_zero]) (fun f h => ready_zero D f h)
  have step (n : ℕ) (S : Stage π F n) : ∃ T : Stage π F (n + 1),
      ∀ j c, dgDifferential k _ (T.part j c) = boundary D S.part c := by
    refine choose_stage π F pointwise hπ (n + 1) (fun _ c => boundary D S.part c)
      (fun _ _ a c => boundary_natural D S.natural a c) S.ready ?_
      (fun g h => ready_succ D S.part g h)
    intro j c
    rw [image_boundary, boundary_map D π _ _ S.projects]
  choose extendStage hn using step
  let seq : ∀ n, Stage π F n := Nat.rec zeroStage extendStage
  exact ⟨{ part := fun n => (seq n).part
           closed := hz
           faces := fun n => hn n (seq n)
           natural := fun n => (seq n).natural }, fun n => (seq n).projects⟩

/-- If the coefficients are pointwise cofibrant, the bar has the lifting property for
pointwise trivial fibrations in the entire diagram category. -/
public theorem projective (D : J ⥤ RightModule k C)
    (hD : ∀ j, IsCofibrantModule (D.obj j)) : IsProjectivelyCofibrant (diagram D) := by
  intro U W π hπ F
  obtain ⟨L, hL⟩ := lift_layers π F hD hπ
  refine ⟨L.assemble, diagram_ext D fun n j c => ?_⟩
  change after (L.assemble.app j ≫ π.app j) (cell D n j c) = image F n j c
  have e : after (L.assemble.app j) (cell D n j c) = L.part n j c := L.cell_assemble c
  rw [← after_after, e, hL]

end Lifting

end MathlibExt.CategoryTheory.DGModuleBarDiagramModels.BarTotal

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

/-- The full projective diagram bar fixes all coefficients, faces, augmentation and
edge/higher cells. -/
@[nolint defsWithUnderscore]
public def dg_module_bar_diagram_replacement (k : Type u) [Field k]
    (C : DGCat k) (J : Type u) [Category.{u} J] (D : J ⥤ RightModule k C)
    (pointwise : ∀ j : J, IsCofibrantModule (D.obj j)) : BarProjectiveDiagramReplacement D where
  replacement :=
    { diagram := BarTotal.diagram D
      augmentation := BarTotal.augmentation D
      trivial := BarTotal.augmentation_trivial D
      cofibrant := BarTotal.projective D pointwise }
  termIso _ _ _ := Iso.refl _
  cell := BarTotal.cell D
  cell_eq _ _ c x r z := BarTotal.cell_eq D c x r z
  cell_closed_zero _ c := BarTotal.cell_closed D c
  cell_boundary _ _ c := BarTotal.cell_boundary D c
  augmentation_zero _ c := BarTotal.augmentation_zero D c
  augmentation_positive _ _ c := BarTotal.augmentation_positive D c
  cell_naturality _ _ _ a c := BarTotal.cell_natural D a c

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
