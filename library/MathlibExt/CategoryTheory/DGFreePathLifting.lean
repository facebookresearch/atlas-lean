/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBarEnvelopingActions
public import MathlibExt.CategoryTheory.DGModuleAcyclicHom
public import MathlibExt.CategoryTheory.DGPerfectExtension.HomLifting
import MathlibExt.Algebra.Homology.HomologicalComplex.SplitExact
import MathlibExt.Algebra.Homology.ShortComplex.KernelSequence
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Category.ModuleCat.Projective
import MathlibExt.Algebra.Homology.HomologicalComplex.ProjectiveSplitting

/-!
# Prescribing the differential of a lift from a free DG module

For a tensor of a cochain complex with a representable, evaluation at the identity turns
lifting into a problem about complexes of vector spaces, with no boundedness assumption.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite CochainComplex.HomComplex MonoidalCategory
open scoped TensorProduct
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGModuleAcyclicHom
  (natural_v isNatural_iff_v homMk dgApp_homMk moduleComponent_f_eq)

namespace MathlibExt.CategoryTheory.DGBar

universe u
variable {k : Type u} [Field k] {A : Type u} [DGCategory k A]
  {U V N P : RightModule k A}

/-- Postcompose a homogeneous module transformation with a closed degree-zero map. -/
def post {i : ℤ} (a : DGHom k i U N) (p : N ⟶ P) : DGHom k i U P :=
  MathlibExt.DGPerfectExtension.post a (DGFunctor.homEquivDGCycles k N P p).val

/-- Precompose with a closed degree-zero map. -/
def pre (u : U ⟶ V) {i : ℤ} (a : DGHom k i V N) : DGHom k i U N :=
  MathlibExt.DGPerfectExtension.pre (DGFunctor.homEquivDGCycles k U V u).val a

/-- Along any objectwise surjective quasi-isomorphism, a homogeneous map out of `U` of
degree `i` lifts with prescribed differential of degree `i + 1` whenever the prescription
is closed and its image equals the differential of the original map. -/
def Lifts (U : RightModule k A) : Prop :=
  ∀ {N P : RightModule k A} (p : N ⟶ P), IsModuleTrivialFibration p →
    ∀ (i j : ℤ), i + 1 = j → ∀ (a : DGHom k i U P) (c : DGHom k j U N),
      dgDifferential k j c = 0 → post c p = (dgHomComplex k U P).d i j a →
        ∃ b : DGHom k i U N, post b p = a ∧ (dgHomComplex k U N).d i j b = c

/-- `HomologicalComplex.Splitting.ofProjectiveImagesAndHomology` over a field. -/
private def splitComplex (K : Cochains k) : HomologicalComplex.Splitting K :=
  HomologicalComplex.Splitting.ofProjectiveImagesAndHomology K
    (fun _ => inferInstance) (fun _ => inferInstance)

private lemma into_kernel {K X Y : Cochains k} (p : X ⟶ Y) {j : ℤ} (z : Cochain K X j)
    (hz : z.comp (Cochain.ofHom p) (add_zero j) = 0) :
    ∃ w : Cochain K (kernel p) j, w.comp (Cochain.ofHom (kernel.ι p)) (add_zero j) = z := by
  let E := HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℤ)
  have e (r s : ℤ) (h : r + j = s) : z.v r s h ≫ (E s).map p = 0 := by
    have h' := congrArg (fun q => q.v r s h) hz
    rw [Cochain.comp_zero_cochain_v, Cochain.zero_v] at h'
    exact h'
  refine ⟨Cochain.mk (fun r s h => kernel.lift ((E s).map p) (z.v r s h) (e r s h) ≫
    (PreservesKernel.iso (E s) p).inv), ?_⟩
  apply Cochain.ext
  intro r s h
  rw [Cochain.comp_zero_cochain_v, Cochain.mk_v, Category.assoc]
  change _ ≫ (PreservesKernel.iso (E s) p).inv ≫ (E s).map (kernel.ι p) = _
  rw [PreservesKernel.iso_inv_ι, kernel.lift_ι]

private lemma lift_null {K X Y : Cochains k} (p : X ⟶ Y) [Epi p] [QuasiIso p]
    (i j : ℤ) (h : i + 1 = j) (z : Cochain K X j) (hc : δ j (j + 1) z = 0)
    (hz : z.comp (Cochain.ofHom p) (add_zero j) = 0) :
    ∃ u : Cochain K X i, u.comp (Cochain.ofHom p) (add_zero i) = 0 ∧ δ i j u = z := by
  obtain ⟨w, hw⟩ := into_kernel p z hz
  have hclosed : δ j (j + 1) w = 0 := by
    rw [← hw, δ_comp_ofHom] at hc
    apply Cochain.ext
    intro r s e
    apply (cancel_mono ((kernel.ι p).f s)).mp
    rw [Cochain.zero_v, zero_comp]
    have h' := congrArg (fun q => q.v r s e) hc
    rw [Cochain.comp_zero_cochain_v, Cochain.zero_v] at h'
    exact h'
  let H := (splitComplex (kernel p)).contractingHomotopy
    ((HomologicalComplex.quasiIso_iff_acyclic_kernel p).mp inferInstance)
  let u := w.comp (Cochain.ofHomotopy H) (show j + (-1) = i by omega)
  refine ⟨u.comp (Cochain.ofHom (kernel.ι p)) (add_zero i), ?_, ?_⟩
  · rw [Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.ofHom_comp, kernel.condition,
      Cochain.ofHom_zero, Cochain.comp_zero]
  · have hu : δ i j u = w := by
      unfold u
      rw [δ_comp _ _ _ (j + 1) 0 _ h rfl (by decide), hclosed, Cochain.zero_comp, smul_zero,
        add_zero, δ_ofHomotopy, Cochain.ofHom_zero, sub_zero, Cochain.comp_id]
    rw [δ_comp_ofHom, hu, hw]

private lemma lift_cochain {K X Y : Cochains k} (p : X ⟶ Y) [QuasiIso p]
    (hs : ∀ r, Function.Surjective (p.f r)) (i j : ℤ) (h : i + 1 = j)
    (a : Cochain K Y i) (c : Cochain K X j) (hc : δ j (j + 1) c = 0)
    (ha : c.comp (Cochain.ofHom p) (add_zero j) = δ i j a) :
    ∃ b : Cochain K X i, b.comp (Cochain.ofHom p) (add_zero i) = a ∧ δ i j b = c := by
  have : Epi p := HomologicalComplex.epi_of_epi_f p fun i =>
    (ModuleCat.epi_iff_surjective _).mpr (hs i)
  choose s hs' using fun r => (p.f r).hom.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hs r))
  let t : Cochain K X i := Cochain.mk fun r q e => a.v r q e ≫ ModuleCat.ofHom (s q)
  have ht : t.comp (Cochain.ofHom p) (add_zero i) = a := by
    apply Cochain.ext
    intro r q e
    unfold t
    rw [Cochain.comp_zero_cochain_v, Cochain.mk_v, Category.assoc]
    have eq : ModuleCat.ofHom (s q) ≫ p.f q = 𝟙 _ := ModuleCat.hom_ext (hs' q)
    exact (congrArg (a.v r q e ≫ ·) eq).trans (Category.comp_id _)
  obtain ⟨u, hu, hδ⟩ := lift_null p i j h (c - δ i j t)
    (by rw [δ_sub, hc, δ_δ, sub_zero])
    (by rw [Cochain.sub_comp, ← δ_comp_ofHom, ht, ha, sub_self])
  exact ⟨u + t, by rw [Cochain.add_comp, hu, zero_add, ht], by rw [δ_add, hδ, sub_add_cancel]⟩

set_option backward.isDefEq.respectTransparency false

/-- The underlying cochain of a homogeneous module transformation at an object. -/
def part {d : ℤ} (a : DGHom k d U N) (X : Aᵒᵖ) :
    Cochain (U.toEnrichedFunctor.obj X) (N.toEnrichedFunctor.obj X) d := DGFunctor.dgApp k d X a

/-- Two homogeneous module transformations of the same degree are equal if their component
cochains agree at every object, by `DGFunctor.dgHom_ext`. -/
lemma part_ext {d : ℤ} {a b : DGHom k d U N} (h : ∀ X, part a X = part b X) : a = b :=
  DGFunctor.dgHom_ext k h

/-- Over a field, the zero module transformation of degree `d` has zero cochain component at
every object. -/
lemma part_zero (d : ℤ) (X : Aᵒᵖ) : part (0 : DGHom k d U N) X = 0 :=
  (DGFunctor.dgApp k d X).map_zero

/-- Over a field, the degree-zero cycle of a module morphism `f` has component at `X` given by
the cochain of `moduleComponent f X`, by `DGModuleAcyclicHom.moduleComponent_f_eq`. -/
lemma part_closed (f : U ⟶ N) (X : Aᵒᵖ) :
    part (DGFunctor.homEquivDGCycles k U N f).val X = Cochain.ofHom (moduleComponent f X) := by
  refine Cochain.ext₀ _ _ fun i => ?_
  rw [Cochain.ofHom_v]
  exact (moduleComponent_f_eq (C := DGCat.of k A) (M := U) (K := N) f X i).symm

/-- Over a field, precomposing a homogeneous transformation by a module morphism `u` precomposes
its component at `X` by the cochain of `moduleComponent u X`. -/
lemma part_pre (u : U ⟶ V) {d : ℤ} (a : DGHom k d V N) (X : Aᵒᵖ) :
    part (pre u a) X = (Cochain.ofHom (moduleComponent u X)).comp (part a X) (zero_add d) := by
  rw [part, pre, DGFunctor.dgApp_dgComp, dgComp_linearHomComplex, zero_mul,
    Int.negOnePow_zero, one_smul, ← part_closed]
  rfl

/-- Over a field, postcomposing a homogeneous transformation by a module morphism `p`
postcomposes its component at `X` by the cochain of `moduleComponent p X`. -/
lemma part_post {d : ℤ} (a : DGHom k d U N) (p : N ⟶ P) (X : Aᵒᵖ) :
    part (post a p) X = (part a X).comp (Cochain.ofHom (moduleComponent p X)) (add_zero d) := by
  rw [part, post, DGFunctor.dgApp_dgComp, dgComp_linearHomComplex, mul_zero,
    Int.negOnePow_zero, one_smul, ← part_closed]
  rfl

/-- `DGFunctor.dgApp_dgDifferential` in cochain notation via `dgDifferential_linearHomComplex`. -/
lemma part_d {d : ℤ} (a : DGHom k d U N) (X : Aᵒᵖ) :
    part (dgDifferential k d a) X = δ d (d + 1) (part a X) := by
  unfold part
  rw [DGFunctor.dgApp_dgDifferential, dgDifferential_linearHomComplex]

/-- Over a field, if `i + 1 = j`, the component at `X` of the Hom differential from degree `i` to
`j` is the cochain differential `δ i j` of the component at `X`. -/
lemma part_diff {i j : ℤ} (h : i + 1 = j) (a : DGHom k i U N) (X : Aᵒᵖ) :
    part ((dgHomComplex k U N).d i j a) X = δ i j (part a X) := by
  subst j
  exact part_d a X

/-- A degree-`d` family `b` commutes with the action of every degree-`p` arrow on cochain
components up to the sign `(-1)^(p*d)`. -/
def Commutes {U N : RightModule k A} {d : ℤ}
    (b : ∀ X, Cochain (U.toEnrichedFunctor.obj X) (N.toEnrichedFunctor.obj X) d) : Prop :=
  ∀ {X Y : Aᵒᵖ} {p : ℤ} (a : DGHom k p X Y) (i j s t : ℤ)
    (e : i + p = j) (h : i + d = s) (l : s + p = t),
    (U.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j e ≫ (b Y).v j t (by omega) =
      (p * d).negOnePow • ((b X).v i s h ≫ (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v s t l)

/-- The component cochains of a homogeneous module transformation satisfy graded naturality,
by `DGModuleAcyclicHom.natural_v`. -/
lemma part_natural {d : ℤ} (b : DGHom k d U N) : Commutes (U := U) (N := N) (part b) := by
  intro X Y p a i j s t e h l
  exact natural_v (C := DGCat.of k A) (M := U) (N := N) b X Y p a i j s t e (by omega) h l

/-- Assemble a family of homogeneous cochains satisfying graded naturality. -/
def graded {U N : RightModule k A} {d : ℤ}
    (b : ∀ X, Cochain (U.toEnrichedFunctor.obj X) (N.toEnrichedFunctor.obj X) d)
    (hb : Commutes (U := U) (N := N) b) : DGHom k d U N :=
  homMk (C := DGCat.of k A) (M := U) (N := N) (n := d) b
    ((isNatural_iff_v (C := DGCat.of k A) (M := U) (N := N) (n := d) b).mpr
      fun _ _ _ a i j s t e _ h l => hb a i j s t e h l)

/-- If a degree-`d` family of cochains `b` satisfies graded naturality, the component of
`graded b hb` at each object `X` is `b X`, by `DGModuleAcyclicHom.dgApp_homMk`. -/
lemma part_graded {U N : RightModule k A} {d : ℤ}
    (b : ∀ X, Cochain (U.toEnrichedFunctor.obj X) (N.toEnrichedFunctor.obj X) d)
    (hb : Commutes (U := U) (N := N) b) (X : Aᵒᵖ) :
    part (graded (U := U) (N := N) b hb) X = b X := by
  unfold part graded
  exact dgApp_homMk (C := DGCat.of k A) (M := U) (N := N) (n := d) b _ X

namespace Scalar

open Words HomologicalComplex
open MathlibExt.Algebra.Homology.HomogeneousTensor hiding act
open MathlibExt.Algebra.Homology.HomogeneousTensor renaming act → run
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels (Edge)

variable {B : DGCat k} {K : Cochains k} {R M T : RightModule k B} (S : ScalarTensorModuleModel K R)
  {d : ℤ}

/-- For `i + j = r`, transport the tensor of `m` in degree `i` and `v` in degree `j` to
degree `r` of the scalar tensor module at `Y` via the inverse of `S.valueIso Y`. -/
def gen (Y : Bᵒᵖ) {i j r : ℤ} (h : i + j = r) (m : K.X i)
    (v : (R.toEnrichedFunctor.obj Y).X j) : (S.module.toEnrichedFunctor.obj Y).X r :=
  (S.valueIso Y).inv.f r (tensorElement K (R.toEnrichedFunctor.obj Y) h m v)

private lemma gen_action {Y Z : Bᵒᵖ} {p i j r s : ℤ} (a : DGHom k p Y Z) (h : i + j = r)
    (e : r + p = s) (m : K.X i) (v : (R.toEnrichedFunctor.obj Y).X j) :
    ((S.module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s e) (gen S Y h m v) =
      (p * i).negOnePow • gen S Z (j := j + p) (by omega : i + (j + p) = s) m
        (((R.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v j _ rfl) v) := by
  have h' := congrArg ((S.valueIso Z).inv.f s) (S.action Y Z p i j r s h e a m v)
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, Iso.hom_inv_id,
    HomologicalComplex.id_f, ModuleCat.id_apply, map_zsmul_unit] at h'
  exact h'

private lemma gen_ext {Y : Bᵒᵖ} {r : ℤ} {W : ModuleCat.{u} k}
    {f g : (S.module.toEnrichedFunctor.obj Y).X r ⟶ W}
    (h : ∀ (i j : ℤ) (e : i + j = r) (m : K.X i) (v : (R.toEnrichedFunctor.obj Y).X j),
      f (gen S Y e m v) = g (gen S Y e m v)) : f = g := by
  apply (cancel_epi ((S.valueIso Y).inv.f r)).mp
  refine mapBifunctor.hom_ext (fun i j (e : i + j = r) =>
    ModuleCat.MonoidalCategory.tensor_ext (h i j e))

/-- Assemble a homogeneous map by evaluating a family of graded maps out of `R`. -/
def uncurry (b : ∀ i : ℤ, K.X i →ₗ[k] DGHom k (i + d) R M) (Y : Bᵒᵖ) :
    Cochain (S.module.toEnrichedFunctor.obj Y) (M.toEnrichedFunctor.obj Y) d :=
  Cochain.mk fun r s e => (S.valueIso Y).hom.f r ≫ mapBifunctorDesc
    (K₁ := K) (K₂ := R.toEnrichedFunctor.obj Y) (F := curriedTensor (ModuleCat.{u} k))
    (c := ComplexShape.up ℤ) (j := r) fun i j (h : i + j = r) =>
      ModuleCat.ofHom (TensorProduct.lift (LinearMap.mk₂ k
        (fun m v => (part (b i m) Y).v j s (by omega) v)
        (by
          intro m m' v
          unfold part
          rw [map_add, map_add, Cochain.add_v, plus_apply])
        (by
          intro t m v
          unfold part
          rw [map_smul, map_smul, Cochain.smul_v, scale_apply])
        (by intros; rw [map_add]) (by intros; rw [map_smul])))

private lemma uncurry_gen (b : ∀ i : ℤ, K.X i →ₗ[k] DGHom k (i + d) R M) (Y : Bᵒᵖ)
    {i j r s : ℤ} (h : i + j = r) (e : r + d = s)
    (m : K.X i) (v : (R.toEnrichedFunctor.obj Y).X j) :
    (uncurry S b Y).v r s e (gen S Y h m v) = (part (b i m) Y).v j s (by omega) v := by
  rw [gen, uncurry, Cochain.mk_v, ← ConcreteCategory.comp_apply, ← Category.assoc,
    ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f, Category.id_comp]
  unfold tensorElement
  erw [← ConcreteCategory.comp_apply, ι_mapBifunctorDesc]
  rfl

private lemma uncurry_natural (b : ∀ i : ℤ, K.X i →ₗ[k] DGHom k (i + d) R M) :
    Commutes (U := S.module) (N := M) (uncurry S b) := by
  intro Y Z p a r s t u h e l
  apply gen_ext S
  intro i j ij m v
  rw [ConcreteCategory.comp_apply, gen_action, map_zsmul_unit, uncurry_gen,
    sign_apply, ConcreteCategory.comp_apply, uncurry_gen]
  have eq := congrArg (fun f => f v) (part_natural (b i m) a j (j + p) t u rfl (by omega) l)
  rw [ConcreteCategory.comp_apply, sign_apply, ConcreteCategory.comp_apply] at eq
  rw [eq, smul_smul, mul_add, Int.negOnePow_add, ← mul_assoc, Int.units_mul_self, one_mul]

section Representable

variable (X : B) (U : ScalarTensorModuleModel K ((dgYoneda k (C := B)).obj X))

/-- Tensor each element of `K` with the identity at `X` in the specified free module. -/
def unitMap : K ⟶ U.module.toEnrichedFunctor.obj (op X) :=
  (ρ_ K).inv ≫ (𝟙 K ⊗ₘ eId (Cochains k) X) ≫ (U.valueIso (op X)).inv

private lemma unitMap_apply (i : ℤ) (m : K.X i) :
    (unitMap X U).f i m = gen U (op X) (add_zero i) m (dgId k X) := by
  let z : Elem K := ⟨i, m⟩
  have e : run (unitMap X U) z = run (U.valueIso (op X)).inv
      (pair z (⟨0, dgId k X⟩ : Edge X X)) := by
    rw [unitMap, act_comp, act_comp, act_rightUnitor_inv, act_pair, act_id, dgId_def]
    rfl
  rw [pair_at z _ (add_zero i)] at e
  unfold run at e
  exact eq_of_heq (Sigma.mk.inj e).2

/-- Restrict a graded transformation to the generating complex. -/
def readGen (a : DGHom k d U.module M) : Cochain K (M.toEnrichedFunctor.obj (op X)) d :=
  (Cochain.ofHom (unitMap X U)).comp (part a (op X)) (zero_add d)

private lemma readGen_v (a : DGHom k d U.module M) (i j : ℤ) (e : i + d = j) (m : K.X i) :
    (readGen X U a).v i j e m =
      (part a (op X)).v i j e (gen U (op X) (add_zero i) m (dgId k X)) := by
  rw [readGen, Cochain.zero_cochain_comp_v, Cochain.ofHom_v, ConcreteCategory.comp_apply,
    unitMap_apply]

private lemma readGen_post (a : DGHom k d U.module M) (p : M ⟶ T) :
    readGen X U (post a p) = (readGen X U a).comp (Cochain.ofHom (moduleComponent p (op X)))
      (add_zero d) := by
  rw [readGen, readGen, part_post, Cochain.comp_assoc_of_third_is_zero_cochain]

private lemma readGen_d {j : ℤ} (e : d + 1 = j) (a : DGHom k d U.module M) :
    readGen X U ((dgHomComplex k U.module M).d d j a) = δ d j (readGen X U a) := by
  rw [readGen, readGen, part_diff e, δ_ofHom_comp]

private lemma action_unit {Y : B} {i j r : ℤ} (h : i + j = r) (m : K.X i) (v : DGHom k j Y X) :
    ((U.module.toEnrichedFunctor.dgMap j (X := op X) (Y := op Y) v : Cochain _ _ j).v i r h)
      (gen U (op X) (add_zero i) m (dgId k X)) =
    (j * i).negOnePow • gen U (op Y) h m v := by
  have e := gen_action U (Y := op X) (Z := op Y) (p := j) v (add_zero i) h m (dgId k X)
  have he (t : ℤ) (ht : 0 + j = t) :
      ((U.module.toEnrichedFunctor.dgMap j (X := op X) (Y := op Y) v : Cochain _ _ j).v i r h)
        (gen U (op X) (add_zero i) m (dgId k X)) =
      (j * i).negOnePow • gen U (op Y) (by omega : i + t = r) m
        (((dgRepresentable k X).dgMap j (X := op X) (Y := op Y) v : Cochain _ _ j).v 0 t ht
          (dgId k X)) := by
    subst t
    exact e
  have hi : ((dgRepresentable k X).dgMap j (X := op X) (Y := op Y) v : Cochain _ _ j).v 0 j
      (zero_add j) (dgId k X) = v := by
    rw [dgRepresentable_dgMap]
    exact (dgPrecomp_v k X v 0 j (zero_add j) (dgId k X)).trans (dgComp_dgId k v)
  rw [he j (zero_add j), hi]

private lemma readGen_injective : Function.Injective
    (readGen (M := M) (d := d) X U) := by
  intro a b h
  apply part_ext
  rintro ⟨Y⟩
  apply Cochain.ext
  intro r s e
  apply gen_ext U
  intro i j hij m v
  have he := congrArg (fun z => z.v i (i + d) rfl m) h
  rw [readGen_v, readGen_v] at he
  have aux (c : DGHom k d U.module M) := congrArg
    (fun f => f (gen U (op X) (add_zero i) m (dgId k X)))
    (part_natural c (X := op X) (Y := op Y) (p := j) v i r (i + d) s hij rfl (by omega))
  have ha := aux a
  have hb := aux b
  rw [ConcreteCategory.comp_apply, action_unit, map_zsmul_unit, sign_apply,
    ConcreteCategory.comp_apply, he] at ha
  rw [ConcreteCategory.comp_apply, action_unit, map_zsmul_unit, sign_apply,
    ConcreteCategory.comp_apply] at hb
  exact (smul_left_cancel_iff _).mp (ha.trans hb.symm)

private lemma readGen_surjective : Function.Surjective (readGen (M := M) (d := d) X U) := by
  intro a
  let b : ∀ i : ℤ, K.X i →ₗ[k] DGHom k (i + d) ((dgYoneda k (C := B)).obj X) M :=
    fun i => (dgRepresentableHomEquiv k X M.toEnrichedFunctor (i + d)).symm.toLinearMap.comp
      (a.v i (i + d) rfl).hom
  refine ⟨graded (U := U.module) (N := M) (uncurry U b) (uncurry_natural U b), ?_⟩
  apply Cochain.ext
  intro i j e
  subst j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change (readGen X U _).v i (i + d) rfl m = a.v i _ rfl m
  rw [readGen_v, part_graded, uncurry_gen]
  have he := (dgRepresentableHomEquiv k X M.toEnrichedFunctor (i + d)).apply_symm_apply
    (a.v i _ rfl m)
  rw [dgRepresentableHomEquiv_apply] at he
  exact he

end Representable
end Scalar

open Scalar in
/-- Over a field, let `S` realize the tensor of a cochain complex with the module represented
by `X`. Given an objectwise surjective quasi-isomorphism `p : N ⟶ P`, a degree-`i` map `a`
from `S.module` to `P`, and a closed degree-`i + 1` map `c` from `S.module` to `N` whose
image under `p` is the differential of `a`, there is a degree-`i` map to `N` with image `a`
and differential `c`. -/
lemma lifts_free {B : DGCat k} {K : Cochains k} (X : B)
    (S : ScalarTensorModuleModel (C := B) K ((dgYoneda k (C := B)).obj X)) : Lifts S.module := by
  intro N P p hp i j h a c hc ha
  obtain ⟨hq, hs⟩ := hp (op X)
  have hclosed : δ j (j + 1) (readGen X S c) = 0 := by
    rw [readGen, δ_ofHom_comp, ← part_d, hc, part_zero, Cochain.comp_zero]
  have hcomp := congrArg (readGen X S) ha
  rw [readGen_post, readGen_d _ _ h] at hcomp
  obtain ⟨b, hb, hd⟩ := lift_cochain (moduleComponent p (op X)) hs i j h _ _ hclosed hcomp
  obtain ⟨t, rfl⟩ := readGen_surjective (M := N) (d := i) X S b
  refine ⟨t, readGen_injective X S ?_, readGen_injective X S ?_⟩
  · rw [readGen_post, hb]
  · rw [readGen_d _ _ h, hd]

end MathlibExt.CategoryTheory.DGBar
