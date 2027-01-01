/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
import MathlibExt.CategoryTheory.DGModuleConeShiftModels
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone

/-!
# Postcomposition by the weak comparison of a geometric moduli point

The weak comparison between the two cofibrant modules of a geometric moduli point
induces a quasi-isomorphism on Hom complexes by postcomposition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open CochainComplex CochainComplex.HomComplex

universe u

namespace PointModulePath

variable {k : Type u} [CommRing k]

-- The two ordinary coordinates and the homotopy coordinate of A ⊕ Cone(id_B)[-1].
variable (A B : Cochains k)

abbrev path := mappingCocone (biprod.snd : A ⊞ B ⟶ B)

def left : path A B ⟶ A := mappingCocone.fst biprod.snd ≫ biprod.fst

def right : path A B ⟶ B := mappingCocone.fst biprod.snd ≫ biprod.snd

def ht : Cochain (path A B) B (-1) := mappingCocone.snd biprod.snd

theorem δ_ht : δ (-1) 0 (ht A B) = -Cochain.ofHom (right A B) := by
  have e := mappingCocone.δ_descCochain (biprod.snd : A ⊞ B ⟶ B)
    (0 : Cochain _ B (-1)) (Cochain.ofHom (𝟙 B)) (by decide) 1 rfl
  simpa [mappingCocone.descCochain, mappingCone.descCochain, ht, right, mappingCocone.snd,
    Int.negOnePow_even 2 ⟨1, rfl⟩] using e

variable {A B} {D : Cochains k} {n : ℤ}

theorem path_ext {a b : Cochain D (path A B) n}
    (hl : a.comp (Cochain.ofHom (left A B)) (add_zero n) =
      b.comp (Cochain.ofHom (left A B)) (add_zero n))
    (hr : a.comp (Cochain.ofHom (right A B)) (add_zero n) =
      b.comp (Cochain.ofHom (right A B)) (add_zero n))
    (hh : a.comp (ht A B) rfl = b.comp (ht A B) rfl) : a = b := by
  refine Cochain.ext _ _ fun i j hij => ?_
  have h₁ := Cochain.congr_v hl i j hij
  have h₂ := Cochain.congr_v hr i j hij
  have h₃ := Cochain.congr_v hh i (j + -1) (by omega)
  simp only [left, right, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    HomologicalComplex.comp_f, ← Category.assoc] at h₁ h₂
  rw [Cochain.comp_v _ _ _ i j _ hij rfl, Cochain.comp_v _ _ _ i j _ hij rfl] at h₃
  have e := HomologicalComplex.congr_hom (biprod.total (X := A) (Y := B)) j
  simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
    HomologicalComplex.id_f] at e
  have hf : a.v i j hij ≫ (mappingCocone.fst biprod.snd).f j =
      b.v i j hij ≫ (mappingCocone.fst biprod.snd).f j := by
    calc
      _ = (a.v i j hij ≫ (mappingCocone.fst biprod.snd).f j) ≫ 𝟙 _ :=
        (Category.comp_id _).symm
      _ = (b.v i j hij ≫ (mappingCocone.fst biprod.snd).f j) ≫ 𝟙 _ := by
        rw [← e]
        simp only [Preadditive.comp_add, ← Category.assoc, h₁, h₂]
      _ = _ := Category.comp_id _
  unfold ht at h₃
  have idj := mappingCocone.id_X (biprod.snd : A ⊞ B ⟶ B) j (j + -1) rfl
  calc
    _ = a.v i j hij ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = b.v i j hij ≫ 𝟙 _ := by
      rw [← idj]
      simp only [Preadditive.comp_add, ← Category.assoc, hf, h₃]
    _ = _ := Category.comp_id _

variable (a : Cochain D A n) (b : Cochain D B n) (h : Cochain D B (n + -1))

def pack : Cochain D (path A B) n :=
  mappingCocone.liftCochain biprod.snd
    (a.comp (Cochain.ofHom biprod.inl) (add_zero n) +
      b.comp (Cochain.ofHom biprod.inr) (add_zero n)) h (by omega)

theorem pack_left : (pack a b h).comp (Cochain.ofHom (left A B)) (add_zero n) = a := by
  rw [left, Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain,
    pack, mappingCocone.liftCochain_comp_fst, Cochain.add_comp]
  simp [← Cochain.ofHom_comp]

theorem pack_right : (pack a b h).comp (Cochain.ofHom (right A B)) (add_zero n) = b := by
  rw [right, Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain,
    pack, mappingCocone.liftCochain_comp_fst, Cochain.add_comp]
  simp [← Cochain.ofHom_comp]

theorem pack_ht : (pack a b h).comp (ht A B) rfl = h := by
  exact mappingCocone.liftCochain_comp_snd _ _ _ _

theorem δ_comp_ht (z : Cochain D (path A B) n) (m : ℤ) (hm : n + 1 = m) :
    (δ n m z).comp (ht A B) (by omega : m + -1 = n) =
      -z.comp (Cochain.ofHom (right A B)) (add_zero n) - δ (n + -1) n (z.comp (ht A B) rfl) := by
  have e := δ_comp z (ht A B) rfl m 0 n (by omega) hm (by decide)
  rw [e, δ_ht]
  simp

def incl (A B : Cochains k) : A ⟶ path A B :=
  mappingCocone.lift biprod.snd biprod.inl 0 (by simp)

theorem incl_left : incl A B ≫ left A B = 𝟙 A := by
  simp [incl, left, ← Category.assoc]

theorem incl_right : incl A B ≫ right A B = 0 := by
  simp [incl, right, ← Category.assoc]

def retract (A B : Cochains k) : HomotopyEquiv (path A B) A where
  hom := left A B
  inv := incl A B
  homotopyInvHomId := Homotopy.ofEq incl_left
  homotopyHomInvId := (Cochain.equivHomotopy _ _).symm ⟨pack 0 (ht A B) 0, by
    apply path_ext
    · rw [Cochain.add_comp, ← δ_comp_ofHom, pack_left, ← Cochain.ofHom_comp,
        Category.assoc, incl_left, Category.comp_id]
      simp
    · rw [Cochain.add_comp, ← δ_comp_ofHom, pack_right, δ_ht, ← Cochain.ofHom_comp,
        Category.assoc, incl_right]
      simp
    · have e : (Cochain.ofHom (incl A B)).comp (ht A B) (by decide : 0 + -1 = -1) = 0 := by
        rw [incl, mappingCocone.ofHom_lift, ht, mappingCocone.liftCochain_comp_snd]
      rw [Cochain.add_comp, δ_comp_ht (n := -1) _ 0 (by decide), pack_right, pack_ht,
        Cochain.ofHom_comp, Cochain.comp_assoc_of_first_is_zero_cochain, e]
      simp⟩

theorem endpoint (f : A ⟶ B) [QuasiIso f] :
    QuasiIso (left A B ≫ f + right A B) ∧
      ∀ i, Function.Surjective ((left A B ≫ f + right A B).f i) := by
  constructor
  · have : QuasiIso (incl A B) := (retract A B).quasiIso_inv
    rw [← quasiIso_iff_comp_left (incl A B)]
    rw [Preadditive.comp_add, ← Category.assoc, incl_left, incl_right, Category.id_comp,
      add_zero]
    infer_instance
  · intro i y
    let s := (biprod.inr : B ⟶ A ⊞ B).f i ≫
      (mappingCocone.inl (biprod.snd : A ⊞ B ⟶ B)).v i i (add_zero i)
    have e : s ≫ (left A B ≫ f + right A B).f i = 𝟙 _ := by
      simp only [s, left, right, HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
        Preadditive.comp_add, Category.assoc, mappingCocone.inl_v_fst_f_assoc]
      have e₁ := HomologicalComplex.congr_hom (biprod.inr_fst (X := A) (Y := B)) i
      have e₂ := HomologicalComplex.congr_hom (biprod.inr_snd (X := A) (Y := B)) i
      simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
        HomologicalComplex.id_f] at e₁ e₂
      rw [← Category.assoc, e₁, e₂, zero_comp, zero_add]
    exact ⟨s y, by rw [← ConcreteCategory.comp_apply, e]; rfl⟩

section Action

variable {A' B' A'' B'' : Cochains k} {p q : ℤ}

def act (a : Cochain A A' p) (b : Cochain B B' p) : Cochain (path A B) (path A' B') p :=
  pack ((Cochain.ofHom (left A B)).comp a (zero_add p))
    ((Cochain.ofHom (right A B)).comp b (zero_add p))
    (p.negOnePow • (ht A B).comp b (by omega))

theorem act_ht (a : Cochain A A' p) (b : Cochain B B' p) (m : ℤ) (h : p + -1 = m) :
    (act a b).comp (ht A' B') h = p.negOnePow • (ht A B).comp b (by omega : -1 + p = m) := by
  subst m
  exact pack_ht _ _ _

theorem act_δ (a : Cochain A A' p) (b : Cochain B B' p) :
    act (δ p (p + 1) a) (δ p (p + 1) b) = δ p (p + 1) (act a b) := by
  apply path_ext
  · rw [← δ_comp_ofHom, act, pack_left, act, pack_left, δ_ofHom_comp]
  · rw [← δ_comp_ofHom, act, pack_right, act, pack_right, δ_ofHom_comp]
  · suffices ∀ m (h : p + 1 + -1 = m),
        (act (δ p (p + 1) a) (δ p (p + 1) b)).comp (ht A' B') h =
        (δ p (p + 1) (act a b)).comp (ht A' B') h from this _ rfl
    intro m h
    have hm : p = m := by omega
    subst hm
    rw [act_ht, δ_comp_ht (n := p) (act a b) (p + 1) rfl, act_ht, δ_units_smul,
      δ_comp (ht A B) b _ 0 (p + 1) p (by omega) (by decide) rfl, δ_ht,
      act, pack_right]
    simp only [Int.negOnePow_succ, Units.neg_smul, Cochain.neg_comp, smul_add,
      smul_smul, Int.units_mul_self, one_smul]
    abel

theorem act_id : act (Cochain.ofHom (𝟙 A)) (Cochain.ofHom (𝟙 B)) =
    Cochain.ofHom (𝟙 (path A B)) := by
  apply path_ext <;> simp [act, pack_left, pack_right, pack_ht]

theorem act_comp (a : Cochain A A' p) (b : Cochain B B' p)
    (a' : Cochain A' A'' q) (b' : Cochain B' B'' q) (e : p + q = n) :
    act (a.comp a' e) (b.comp b' e) = (act a b).comp (act a' b') e := by
  apply path_ext
  · rw [Cochain.comp_assoc_of_third_is_zero_cochain, act, act, act,
      pack_left, pack_left, ← Cochain.comp_assoc_of_second_is_zero_cochain, pack_left,
      Cochain.comp_assoc_of_first_is_zero_cochain]
  · rw [Cochain.comp_assoc_of_third_is_zero_cochain, act, act, act,
      pack_right, pack_right, ← Cochain.comp_assoc_of_second_is_zero_cochain, pack_right,
      Cochain.comp_assoc_of_first_is_zero_cochain]
  · rw [Cochain.comp_assoc _ _ _ e rfl (by omega : p + q + -1 = n + -1),
      act_ht, act_ht, Cochain.comp_units_smul,
      ← Cochain.comp_assoc _ _ _ rfl (by omega : -1 + q = q + -1)
        (by omega : p + -1 + q = n + -1), act_ht, Cochain.units_smul_comp,
      Cochain.comp_assoc _ _ _ _ e (by omega : -1 + p + q = n + -1),
      ← mul_smul, ← Int.negOnePow_add, add_comm q p, e]

theorem act_add (a a' : Cochain A A' p) (b b' : Cochain B B' p) :
    act (a + a') (b + b') = act a b + act a' b' := by
  apply path_ext <;>
    simp only [act, Cochain.add_comp, pack_left, pack_right, pack_ht, Cochain.comp_add,
      smul_add]

theorem act_smul (r : k) (a : Cochain A A' p) (b : Cochain B B' p) :
    act (r • a) (r • b) = r • act a b := by
  apply path_ext <;>
    simp only [act, Cochain.smul_comp, pack_left, pack_right, pack_ht, Cochain.comp_smul,
      smul_comm p.negOnePow r]

end Action

variable {C : DGCat k} (M N : RightModule k C)

abbrev valAt (x : Cᵒᵖ) := M.toEnrichedFunctor.obj x

def action {x y : Cᵒᵖ} (p : ℤ) : DGHom k p x y →ₗ[k]
    Cochain (path (valAt M x) (valAt N x)) (path (valAt M y) (valAt N y)) p where
  toFun a := act (M.toEnrichedFunctor.dgMap p a) (N.toEnrichedFunctor.dgMap p a)
  map_add' a b := by
    rw [map_add, map_add]
    exact act_add _ _ _ _
  map_smul' r a := by
    rw [map_smul, map_smul, RingHom.id_apply]
    exact act_smul r _ _

def pathModule : RightModule k C := by
  refine ⟨EnrichedFunctor.ofDGMap (fun x => path (valAt M x) (valAt N x))
    (action M N) ?_ ?_ ?_⟩
  · intro x y p a
    change act (M.toEnrichedFunctor.dgMap _ _) (N.toEnrichedFunctor.dgMap _ _) = _
    rw [EnrichedFunctor.dgMap_dgDifferential, EnrichedFunctor.dgMap_dgDifferential,
      dgDifferential_linearHomComplex, dgDifferential_linearHomComplex,
      dgDifferential_linearHomComplex, act_δ]
    rfl
  · intro x
    change act (M.toEnrichedFunctor.dgMap 0 (dgId k x))
      (N.toEnrichedFunctor.dgMap 0 (dgId k x)) = _
    rw [EnrichedFunctor.dgMap_dgId, EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex,
      dgId_linearHomComplex, dgId_linearHomComplex, act_id]
  · intro x y z p q n a b e
    change act (M.toEnrichedFunctor.dgMap n (dgComp k a b e))
      (N.toEnrichedFunctor.dgMap n (dgComp k a b e)) = _
    rw [EnrichedFunctor.dgMap_dgComp, EnrichedFunctor.dgMap_dgComp, dgComp_linearHomComplex,
      dgComp_linearHomComplex, dgComp_linearHomComplex]
    change act ((p * q).negOnePow • _) ((p * q).negOnePow • _) =
      (p * q).negOnePow • (act _ _).comp (act _ _) e
    rw [← act_comp]
    apply path_ext <;>
      simp only [act, Cochain.units_smul_comp, pack_left, pack_right, pack_ht,
        Cochain.comp_units_smul, smul_comm n.negOnePow (p * q).negOnePow]

theorem pathModule_map {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) :
    ((pathModule M N).toEnrichedFunctor.dgMap p a : Cochain _ _ p) =
      act (M.toEnrichedFunctor.dgMap p a) (N.toEnrichedFunctor.dgMap p a) := by
  unfold pathModule
  generalize_proofs
  apply EnrichedFunctor.dgMap_ofDGMap <;> assumption

def proj : pathModule M N ⟶ M := by
  refine DGNatTrans.ofDGApp (fun x => Cochain.ofHom (left (valAt M x) (valAt N x))) ?_ ?_
  · intro x
    exact (mem_dgCycles k).mpr (by rw [dgDifferential_linearHomComplex, δ_ofHom])
  · intro x y p a
    rw [dgComp_linearHomComplex, dgComp_linearHomComplex, pathModule_map, mul_zero,
      zero_mul, Int.negOnePow_zero, one_smul, one_smul, act, pack_left]

theorem proj_component (x : Cᵒᵖ) : moduleComponent (proj M N) x = left (valAt M x) (valAt N x) := by
  ext1 i
  change ((proj M N).dgApp x : Cochain _ _ 0).v i i _ = _
  unfold proj
  generalize_proofs
  rw [DGNatTrans.dgApp_ofDGApp] <;> first | assumption | exact Cochain.ofHom_v _ _

def contraction : DGHom k (-1) (pathModule M N) N := by
  refine (DGFunctor.dgHomEquiv k (pathModule M N) N (-1)).symm
    ⟨fun x => ht (valAt M x) (valAt N x), DGFunctor.mem_natTransSubmodule.mpr ?_⟩
  rw [DGFunctor.isNatural_iff]
  intro x y p a
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex, pathModule_map, act_ht,
    mul_neg_one, neg_one_mul, Int.negOnePow_neg]

theorem contraction_app (x : Cᵒᵖ) :
    DGFunctor.dgApp k (-1) x (contraction M N) = ht (valAt M x) (valAt N x) := by
  unfold contraction
  rw [DGFunctor.dgApp_dgHomEquiv_symm_apply]

variable {M N}

theorem cycle_app (f : M ⟶ N) (x : Cᵒᵖ) :
    DGFunctor.dgApp k 0 x (moduleCycle f) = Cochain.ofHom (moduleComponent f x) := by
  rw [moduleCycle, DGFunctor.dgApp_homEquivDGCycles_apply, ← DGNatTrans.dgApp_eq_dgClosedHom]
  apply Cochain.ext₀
  intro i
  rw [Cochain.ofHom_v]
  rfl

def ev (f : M ⟶ N) : pathModule M N ⟶ N :=
  (DGFunctor.homEquivDGCycles k _ _).symm
    ⟨moduleCycle (proj M N ≫ f) -
      (show DGHom k 0 (pathModule M N) N from dgDifferential k (-1) (contraction M N)), by
      rw [mem_dgCycles, map_sub]
      have e := (mem_dgCycles k).mp (DGFunctor.homEquivDGCycles k _ _ (proj M N ≫ f)).property
      have d : dgDifferential k 0 (X := pathModule M N) (Y := N)
          (dgDifferential k (-1) (contraction M N)) = 0 :=
        dgDifferential_dgDifferential k (contraction M N)
      rw [d, sub_zero]
      exact e⟩

theorem ev_cycle (f : M ⟶ N) : moduleCycle (ev f) =
    moduleCycle (proj M N ≫ f) -
      (show DGHom k 0 (pathModule M N) N from dgDifferential k (-1) (contraction M N)) := by
  rw [moduleCycle, ev, Equiv.apply_symm_apply]

theorem ev_component (f : M ⟶ N) (x : Cᵒᵖ) : moduleComponent (ev f) x =
    left (valAt M x) (valAt N x) ≫ moduleComponent f x + right (valAt M x) (valAt N x) := by
  apply Cochain.ofHom_injective
  rw [← cycle_app, ev_cycle, map_sub, cycle_app, moduleComponent_comp, proj_component,
    Cochain.ofHom_add]
  have d := DGFunctor.dgApp_dgDifferential k (contraction M N) x
  rw [contraction_app, dgDifferential_linearHomComplex] at d
  change DGFunctor.dgApp k 0 x (dgDifferential k (-1) (contraction M N)) =
    δ (-1) 0 (ht (valAt M x) (valAt N x)) at d
  rw [d, δ_ht, sub_neg_eq_add]

theorem cycle_comp {P : RightModule k C} (g : P ⟶ M) (f : M ⟶ N) :
    moduleCycle (g ≫ f) = dgComp k (moduleCycle g) (moduleCycle f) (add_zero 0) :=
  by rw [moduleCycle, DGFunctor.homEquivDGCycles_comp, dgCompZero_def]; rfl

-- Lifting the identity through the endpoint produces a weak section, including its
-- homotopy. The section is again a componentwise quasi-isomorphism by two-out-of-three.
theorem weakSection (f : M ⟶ N) (hN : IsCofibrantModule N)
    (hf : ∀ x, QuasiIso (moduleComponent f x)) :
    ∃ g : N ⟶ M, (∀ x, QuasiIso (moduleComponent g x)) ∧
      ∃ h : DGHom k (-1) N N, dgDifferential k (-1) h = moduleCycle (g ≫ f) - dgId k N := by
  have he : IsModuleTrivialFibration (ev f) := by
    intro x
    rw [ev_component]
    exact endpoint (moduleComponent f x)
  obtain ⟨s, hs⟩ := hN _ _ (ev f) he (𝟙 N)
  refine ⟨s ≫ proj M N, fun x => ?_, dgComp k (moduleCycle s) (contraction M N) (zero_add _), ?_⟩
  · have e : moduleComponent s x ≫ moduleComponent (ev f) x = 𝟙 _ := by
      rw [← moduleComponent_comp, hs]
      exact (moduleEvaluationFunctor x).map_id N
    have := (he x).1
    have : QuasiIso (moduleComponent s x) := by
      rw [← quasiIso_iff_comp_right _ (moduleComponent (ev f) x), e]
      infer_instance
    rw [moduleComponent_comp, proj_component]
    have := (retract (valAt M x) (valAt N x)).quasiIso_hom
    exact (quasiIso_iff_comp_left _ _).mpr this
  · have dz : dgDifferential k 0 (moduleCycle s) = 0 :=
      (mem_dgCycles k).mp (DGFunctor.homEquivDGCycles k _ _ s).property
    have e : moduleCycle (s ≫ ev f) = dgId k N := by
      rw [hs, moduleCycle, DGFunctor.homEquivDGCycles_id]
    rw [cycle_comp, ev_cycle, sub_eq_add_neg, dgComp_add, dgComp_neg,
      ← cycle_comp, ← Category.assoc, ← sub_eq_add_neg] at e
    rw [dgDifferential_dgComp, dz, zero_dgComp, zero_add, Int.negOnePow_zero, one_smul]
    rw [← e, sub_sub_cancel]

-- Apply the DG postcomposition map to a homotopy, in all degrees at once.
variable (P : RightModule k C)

def post (f : M ⟶ N) : dgHomComplex k P M ⟶ dgHomComplex k P N :=
  eHomWhiskerLeft (Cochains k) (ForgetEnrichment.of _ P)
    (dgClosedHomOf k (moduleCycle f) (DGFunctor.homEquivDGCycles k M N f).property)

theorem ofHom_post (f : M ⟶ N) :
    Cochain.ofHom (post P f) = dgPostcomp k (op P) 0 (moduleCycle f) := by
  apply Cochain.ext₀
  intro i
  ext z
  rw [Cochain.ofHom_v, post]
  refine (eHomWhiskerLeft_f_apply k (ForgetEnrichment.of _ P)
    (dgClosedHomOf k (moduleCycle f) (DGFunctor.homEquivDGCycles k M N f).property) i z).trans ?_
  rw [dgClosedHom_dgClosedHomOf]
  simpa only [mul_zero, Int.negOnePow_zero, one_smul] using!
    (dgPostcomp_v k P (moduleCycle f) i i (add_zero i) z).symm

theorem post_comp (g : N ⟶ M) (f : M ⟶ N) : post P (g ≫ f) = post P g ≫ post P f := by
  apply Cochain.ofHom_injective
  rw [Cochain.ofHom_comp, ofHom_post, ofHom_post, ofHom_post, moduleCycle,
    DGFunctor.homEquivDGCycles_comp, dgCompZero_def, dgPostcomp_dgComp,
    dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul]
  rfl

theorem post_quasiIso_of_homotopy (f : N ⟶ N) (h : DGHom k (-1) N N)
    (hh : dgDifferential k (-1) h = moduleCycle f - dgId k N) : QuasiIso (post P f) := by
  have e : Homotopy (post P f) (𝟙 _) := by
    refine (Cochain.equivHomotopy _ _).symm ⟨dgPostcomp k (op P) (-1) h, ?_⟩
    rw [ofHom_post]
    have d := dgPostcomp_dgDifferential k (op P) h
    rw [dgDifferential_linearHomComplex, hh, map_sub] at d
    change dgPostcomp k (op P) 0 (moduleCycle f) - dgPostcomp k (op P) 0 (dgId k N) =
      δ (-1) 0 (dgPostcomp k (op P) (-1) h) at d
    rw [dgPostcomp_dgId, dgId_linearHomComplex] at d
    exact sub_eq_iff_eq_add.mp d
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, e.homologyMap_eq, HomologicalComplex.homologyMap_id]
  infer_instance

theorem quasiIso_post (f : M ⟶ N) (hM : IsCofibrantModule M) (hN : IsCofibrantModule N)
    (hf : ∀ x, QuasiIso (moduleComponent f x)) : QuasiIso (post M f) := by
  obtain ⟨g, hg, h, hh⟩ := weakSection f hN hf
  obtain ⟨l, _, t, ht⟩ := weakSection g hM hg
  have e := post_quasiIso_of_homotopy M (g ≫ f) h hh
  have e' := post_quasiIso_of_homotopy M (l ≫ g) t ht
  rw [post_comp] at e e'
  rw [quasiIso_iff] at e e' ⊢
  intro i
  have a := e i
  have b := e' i
  rw [quasiIsoAt_iff_isIso_homologyMap, HomologicalComplex.homologyMap_comp] at a b
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (HomologicalComplex.homologyMap (post M g) i) :=
    mono_of_mono _ (HomologicalComplex.homologyMap (post M f) i)
  have : Epi (HomologicalComplex.homologyMap (post M g) i) :=
    epi_of_epi (HomologicalComplex.homologyMap (post M l) i) _
  have : IsIso (HomologicalComplex.homologyMap (post M g) i) := isIso_of_mono_of_epi _
  exact IsIso.of_isIso_comp_left (HomologicalComplex.homologyMap (post M g) i) _

end PointModulePath

namespace WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open scoped Simplicial

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (C : ChartRestrictionSystem O)
  (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
  (SB : ScalarLinearitySource B.ring (affineProperProjection D B))
  (UL : CochainLiftModel B.ring)
  (T : SmallPerfectTestModel O L J C SB UL)
  (F : DGFrame B.ring (oppositeCategory T.category))

variable {N : ShuffleAlgebraFunctor B.ring} {S : AffineScalarSystem N}
  (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} B.ring)
  (Q : PullbackSystem.{u}) (FB : NativeFramePerfectTests O L J C D B SB UL T F)
  (SA : ScalarLinearitySource B.ring (baseCoefficientProjection D B A))
  (R : RawPullbackDGSource Q (coefficientSourceMap D B A) B.ring
    (affineProperProjection D B) (baseCoefficientProjection D B A) SB SA)

variable (V : TestPullbackDGSource R (frameTestCategory UL F) FB.functor)

variable (Y : GeometricEnvelopingYoneda O L J C D B SB UL T F (N := N) A Q FB SA R V)
  (I : CofibrantReplacement (qcohDGCategory O L J C SA))

variable (Z : EnrichedModuleReplacementDiagram (qcohDGCategory O L J C SA)
    (largeOrdinaryEnvelope UL F N A) Y.functor I)
  {E : ((underivedModuliFunctor F P).obj A) _⦋0⦌}
  (M : ModulePointModel F P (ordinaryAlgebras.obj A) E)
  (ML : LargeProjectiveModuleLift UL (ordinaryEnvelope F N A) M.replacement.module)

variable (G : GeometricModuliPoint O L J C D B SB UL T F P A Q FB SA R V M ML Y I Z)

/-- The actual weak point comparison induces the fixed target-Hom quasi-isomorphism from a projective source. -/
public theorem native_point_module_post_hom_quasi_isomorphism :
  QuasiIso (pointModulePostHomLeg O L J C D B SB UL T F P A Q FB SA R V M ML Y I Z G) :=
  PointModulePath.quasiIso_post G.comparison ML.module.property
    (Z.functor.obj G.index).property G.weak

end WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted
