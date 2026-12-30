/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeModuleCat
public import MathlibExt.CategoryTheory.DGPerfectExtension.GeneratorLifts
public import MathlibExt.CategoryTheory.DGPerfectExtension.HomotopyLifts
public import MathlibExt.CategoryTheory.DGShiftedSum

/-!
# Scalars annihilating the cohomology of a mapping cone

For a map of complexes of modules, a scalar annihilates all cohomology of the mapping cone exactly
when it satisfies an elementwise lifting condition. This condition is multiplicative in composites,
holds for the scalar one at quasi-isomorphisms, and passes from a map of right DG modules to a map
between finite sums of shifts of its source and target.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite CochainComplex.HomComplex MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGShiftedSum
open MathlibExt.DGPerfectExtension

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.CategoryTheory.DGConeAnnihilation

universe u v

section Complexes

variable {k : Type u} [CommRing k] {A B C : Cochains k}

/-- For all `x` and `y` with `d x = 0` and `d y = f x`, there are `u` and `v` with `d u = a • x` and
`d v + f u = a • y`. -/
def KillsCone (f : A ⟶ B) (a : k) : Prop :=
  ∀ (l n m : ℤ), l + 1 = n → n + 1 = m →
  ∀ (x : A.X m) (y : B.X n), A.d m (m + 1) x = 0 → B.d n m y = f.f m x →
  ∃ (u : A.X n) (v : B.X l), A.d n m u = a • x ∧ B.d l n v + f.f n u = a • y

/-- If `KillsCone f a` and `KillsCone g b` hold, then so does `KillsCone (f ≫ g) (a * b)`. -/
lemma KillsCone.comp {f : A ⟶ B} {g : B ⟶ C} {a b : k} (hf : KillsCone f a) (hg : KillsCone g b) :
    KillsCone (f ≫ g) (a * b) := by
  intro l n m h₁ h₂ x y hx hy
  have hfx : B.d m (m + 1) (f.f m x) = 0 := by
    rw [← ConcreteCategory.comp_apply, f.comm, ConcreteCategory.comp_apply, hx, map_zero]
  obtain ⟨z, v, hz, hv⟩ := hg l n m h₁ h₂ (f.f m x) y hfx hy
  rw [← map_smul] at hz
  obtain ⟨u, w, hu, hw⟩ := hf l n m h₁ h₂ (b • x) z (by rw [map_smul, hx, smul_zero]) hz
  refine ⟨u, a • v + g.f l w, by rw [hu, mul_smul], ?_⟩
  change _ + g.f n (f.f n u) = _
  rw [map_add, map_smul, ← ConcreteCategory.comp_apply (g.f l), g.comm, ConcreteCategory.comp_apply,
    add_assoc, ← map_add, hw, map_smul, ← smul_add, hv, mul_smul]

private lemma smul_homology_eq_zero_iff (K : Cochains k) (a : k) (l n m : ℤ) (h : l + 1 = n)
    (h' : n + 1 = m) :
    (∀ z : K.homology n, a • z = 0) ↔
    ∀ x : K.X n, K.d n m x = 0 → ∃ y : K.X l, K.d l n y = a • x := by
  let S := K.sc' l n m
  let e := (K.homologyIsoSc' l n m (by simp; omega) (by simp [h'])) ≪≫ S.moduleCatHomologyIso
  constructor
  · intro ka x hx
    let z : LinearMap.ker S.g.hom := ⟨x, hx⟩
    let w : LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles := Submodule.Quotient.mk z
    have hw : a • w = 0 := by
      have eq := congrArg e.hom (ka (e.inv w))
      rw [map_smul, map_zero, ← ConcreteCategory.comp_apply, e.inv_hom_id,
        ConcreteCategory.id_apply] at eq
      exact eq
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range S.moduleCatToCycles)).mp
      (show Submodule.Quotient.mk (a • z) = _ from hw)
    exact ⟨y, congrArg Subtype.val hy⟩
  · intro ha z
    apply (ConcreteCategory.bijective_of_isIso e.hom).1
    rw [map_smul, map_zero]
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (LinearMap.range S.moduleCatToCycles)
      (e.hom z)
    rw [← hx]
    obtain ⟨y, hy⟩ := ha x.val x.property
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, Subtype.ext hy⟩

open CochainComplex CochainComplex.mappingCone

variable (f : A ⟶ B)

private abbrev fstC (n m : ℤ) (h : n + 1 = m) := (mappingCone.fst f).1.v n m h
private abbrev sndC (n : ℤ) := (mappingCone.snd f).v n n (add_zero _)

private def pair (n m : ℤ) (h : n + 1 = m) (x : A.X m) (y : B.X n) : (mappingCone f).X n :=
  (mappingCone.inl f).v m n (by omega) x + (mappingCone.inr f).f n y

private lemma pair_fst (n m : ℤ) (h : n + 1 = m) (x : A.X m) (y : B.X n) :
    fstC f n m h (pair f n m h x y) = x := by
  unfold fstC pair
  rw [map_add, ← ConcreteCategory.comp_apply, inl_v_fst_v, ← ConcreteCategory.comp_apply,
    inr_f_fst_v, ConcreteCategory.id_apply, show (0 : B.X n ⟶ A.X m) y = 0 from rfl, add_zero]
private lemma pair_snd (n m : ℤ) (h : n + 1 = m) (x : A.X m) (y : B.X n) :
    sndC f n (pair f n m h x y) = y := by
  unfold sndC pair
  rw [map_add, ← ConcreteCategory.comp_apply, inl_v_snd_v, ← ConcreteCategory.comp_apply,
    inr_f_snd_v, ConcreteCategory.id_apply, show (0 : A.X m ⟶ B.X n) x = 0 from rfl, zero_add]

private lemma pair_eta (n m : ℤ) (h : n + 1 = m) (z : (mappingCone f).X n) :
    pair f n m h (fstC f n m h z) (sndC f n z) = z :=
  ConcreteCategory.congr_hom (mappingCone.id_X f n m h) z

private lemma extC (n m : ℤ) (h : n + 1 = m) (z z' : (mappingCone f).X n)
    (e₁ : fstC f n m h z = fstC f n m h z') (e₂ : sndC f n z = sndC f n z') : z = z' := by
  exact (pair_eta f n m h z).symm.trans (by rw [e₁, e₂, pair_eta])

private lemma fst_d (l n m : ℤ) (e : l + 1 = n) (h : n + 1 = m) (z : (mappingCone f).X l) :
    fstC f n m h ((mappingCone f).d l n z) = - A.d n m (fstC f l n e z) := by
  unfold fstC
  rw [← ConcreteCategory.comp_apply, d_fst_v f l n m e h]
  rfl

private lemma snd_d (l n : ℤ) (e : l + 1 = n) (z : (mappingCone f).X l) :
    sndC f n ((mappingCone f).d l n z) = f.f n (fstC f l n e z) + B.d l n (sndC f l z) := by
  unfold sndC
  rw [← ConcreteCategory.comp_apply, d_snd_v f l n e]
  rfl

/-- `KillsCone f a` holds exactly when `a` annihilates the homology of the mapping cone of `f`. -/
lemma killsCone_iff (a : k) :
    KillsCone f a ↔ ∀ (n : ℤ) (z : (mappingCone f).homology n), a • z = 0 := by
  constructor
  · intro ht n
    apply (smul_homology_eq_zero_iff _ _ (n - 1) n (n + 1) (by omega) rfl).mpr
    intro z hz
    have hx := fst_d f n (n + 1) (n + 1 + 1) rfl rfl z
    have hy := snd_d f n (n + 1) rfl z
    rw [hz, map_zero, eq_comm, neg_eq_zero] at hx
    rw [hz, map_zero, eq_comm, add_comm (f.f (n + 1) _), add_eq_zero_iff_eq_neg] at hy
    obtain ⟨u, v, hu, hv⟩ := ht (n - 1) n (n + 1) (by omega) rfl (-fstC f n (n + 1) rfl z)
      (sndC f n z)
      (by rw [map_neg, hx, neg_zero]) (by rw [map_neg, hy])
    refine ⟨pair f (n - 1) n (by omega) u v, extC f n (n + 1) rfl _ _ ?_ ?_⟩
    · rw [fst_d _ _ _ _ (by omega), pair_fst, hu, map_smul, smul_neg, neg_neg]
    · rw [snd_d _ _ _ (by omega), pair_fst, pair_snd, map_smul, add_comm (f.f n u), hv]
  · intro hk l n m e h x y hx hy
    have hz : (mappingCone f).d n m (pair f n m h (-x) y) = 0 := by
      apply extC f m (m + 1) rfl
      · rw [fst_d _ _ _ _ h, pair_fst, map_neg, hx, neg_zero, neg_zero, map_zero]
      · rw [snd_d _ _ _ h, pair_fst, pair_snd, hy, map_neg, neg_add_cancel, map_zero]
    obtain ⟨w, hw⟩ := (smul_homology_eq_zero_iff _ _ l n m e h).mp (hk n) _ hz
    refine ⟨fstC f l n e w, sndC f l w, ?_, ?_⟩
    · have eq := fst_d f l n m e h w
      rw [hw, map_smul, pair_fst, smul_neg, neg_inj] at eq
      exact eq.symm
    · rw [add_comm, ← snd_d, hw, map_smul, pair_snd]

/-- The scalar one satisfies `KillsCone` for every quasi-isomorphism. -/
lemma killsCone_one_of_quasiIso [h : QuasiIso f] : KillsCone f 1 := by
  refine (killsCone_iff f 1).mpr fun n z => ?_
  have hz := (quasiIso_iff_acyclic_mappingCone f).mp h n
  rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton] at hz
  exact Subsingleton.elim _ _

end Complexes

section Sums

variable {k : Type u} [CommRing k] {C : Type v} [DGCategory k C]
  {ι : Type} [Fintype ι] {s : ι → ℤ} {X Y A B Z : C}

private abbrev dd (k : Type u) [CommRing k] {C : Type v} [DGCategory k C] {A B : C} (i j : ℤ) :=
  ((dgHomComplex k A B).d i j).hom

private lemma dd_comp {i j p q r : ℤ} (a : DGHom k i A B) (b : DGHom k j B Z)
    (db : dgDifferential k j b = 0) (e : i + j = p) (hi : i + 1 = q) (hp : p + 1 = r) :
    dd k p r (dgComp k a b e) = dgComp k (dd k i q a) b (by omega : q + j = r) := by
  unfold dd
  rw [dgHomComplex_d_dgComp k hi rfl hp]
  change _ + _ • dgComp k a (dgDifferential k j b) _ = _
  rw [db, dgComp_zero, smul_zero, add_zero]

variable (t : ShiftedSum k s A X) (w : ShiftedSum k s B Y) (e : DGHom k 0 A B)

-- The diagonal map between two sums of shifts induced by a map of the summands.
private def diagonal : DGHom k 0 X Y :=
  ∑ i, dgComp k (dgComp k (t.pr i) e (add_zero _)) (w.inc i) (add_neg_cancel _)

private lemma diagonal_d (de : dgDifferential k 0 e = 0) :
    dgDifferential k 0 (diagonal t w e) = 0 := by
  unfold diagonal
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [dgDifferential_dgComp, dgDifferential_dgComp, t.d_pr, de, w.d_inc, zero_dgComp, dgComp_zero,
    smul_zero, add_zero, zero_dgComp, dgComp_zero, smul_zero, add_zero]

private lemma diagonal_pr (i : ι) :
    dgComp k (diagonal t w e) (w.pr i) (zero_add _) = dgComp k (t.pr i) e (add_zero _) := by
  classical
  unfold diagonal
  rw [sum_dgComp, Finset.sum_eq_single i]
  · rw [dgComp_assoc k _ _ _ (add_neg_cancel _) (neg_add_cancel _)
      (by omega : s i + -s i + s i = s i),
      w.inc_pr_self, dgComp_dgId]
  · intro j _ ne
    rw [dgComp_assoc k _ _ _ (add_neg_cancel _) rfl (by omega : s j + -s j + s i = s i),
      w.inc_pr_of_ne j i ne, dgComp_zero]
  · simp

private lemma diagonal_inc (i : ι) :
    dgComp k (t.inc i) (diagonal t w e) (add_zero _) = dgComp k e (w.inc i) (zero_add _) := by
  classical
  unfold diagonal
  rw [dgComp_sum, Finset.sum_eq_single i]
  · rw [← dgComp_assoc k _ _ _ (neg_add_cancel _) (add_neg_cancel _)
      (by omega : -s i + s i + -s i = -s i),
      ← dgComp_assoc k _ _ _ (neg_add_cancel _) (add_zero _) (by omega : -s i + s i + 0 = 0),
      t.inc_pr_self, dgId_dgComp]
  · intro j _ ne
    rw [← dgComp_assoc k _ _ _ rfl (add_neg_cancel _) (by omega : -s i + s j + -s j = -s i),
      ← dgComp_assoc k _ _ _ rfl (add_zero _) (by omega : -s i + s j + 0 = -s i + s j),
      t.inc_pr_of_ne i j (Ne.symm ne), zero_dgComp, zero_dgComp]
  · simp

private lemma split_total {n : ℤ} (x : DGHom k n Z X) :
    ∑ i, dgComp k (dgComp k x (t.pr i) rfl) (t.inc i) (by omega : n + s i + -s i = n) = x := by
  conv_rhs => rw [← dgComp_dgId k x, ← t.sum_pr_inc, dgComp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [dgComp_assoc k _ _ _ rfl (add_neg_cancel _) (by omega : n + s i + -s i = n)]

-- The condition `KillsCone` for postcomposition with `e` on the Hom complexes out of `Z`.
private def KillsHom (k : Type u) [CommRing k] {C : Type v} [DGCategory k C] (Z : C)
    {A B : C} (e : DGHom k 0 A B) (a : k) :=
  ∀ (l n m : ℤ), l + 1 = n → n + 1 = m →
  ∀ (x : DGHom k m Z A) (y : DGHom k n Z B), dd k m (m + 1) x = 0 →
  dd k n m y = dgComp k x e (add_zero m) →
  ∃ (u : DGHom k n Z A) (v : DGHom k l Z B), dd k n m u = a • x ∧
    dd k l n v + dgComp k u e (add_zero n) = a • y

private lemma killsHom_diagonal {a : k} (he : KillsHom k Z e a) :
    KillsHom k Z (diagonal t w e) a := by
  intro l n m h₁ h₂ x y hx hy
  have aux (i : ι) := he (l + s i) (n + s i) (m + s i) (by omega) (by omega)
    (dgComp k x (t.pr i) rfl) (dgComp k y (w.pr i) rfl) (by
      rw [dd_comp _ _ (t.d_pr i) _ rfl rfl, hx, zero_dgComp]) (by
      rw [dd_comp _ _ (w.d_pr i) _ h₂ (by omega), hy,
        dgComp_assoc k x _ _ (add_zero _) (zero_add _) (by omega : m + 0 + s i = m + s i),
        diagonal_pr, dgComp_assoc k x (t.pr i) e rfl (add_zero _) (by omega : m + s i + 0=m + s i)])
  choose u v hu hv using aux
  refine ⟨∑ i, dgComp k (u i) (t.inc i) (by omega : n + s i + -s i = n),
    ∑ i, dgComp k (v i) (w.inc i) (by omega : l + s i + -s i = l), ?_, ?_⟩
  · rw [map_sum]
    conv_rhs => rw [← split_total t x, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [dd_comp _ _ (t.d_inc i) _ (by omega : n + s i + 1=m + s i) h₂, hu, smul_dgComp]
  · rw [map_sum, sum_dgComp, ← Finset.sum_add_distrib]
    conv_rhs => rw [← split_total w y, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [dd_comp _ _ (w.d_inc i) _ (by omega : l + s i + 1=n + s i) h₁,
      dgComp_assoc k _ _ _ (by omega : n + s i + -s i = n) (add_zero _)
        (by omega : n + s i + -s i + 0 = n),
      diagonal_inc, ← dgComp_assoc k _ _ _ (add_zero _) (zero_add _)
        (by omega : n + s i + 0 + -s i = n),
      ← add_dgComp, hv, smul_dgComp]

variable {D : DGCat k}

private abbrev yon (x : D) (N : RightModule k D) (n : ℤ) :
    DGHom k n (generator x).obj N ≃ₗ[k] (N.toEnrichedFunctor.obj (op x)).X n :=
  dgRepresentableHomEquiv k x N.toEnrichedFunctor n

private lemma yon_comp (x : D) {N P : RightModule k D} {n : ℤ}
    (a : DGHom k n (generator x).obj N) (f : N ⟶ P) :
    yon x P n (dgComp k a (asCycle f).val (add_zero n)) =
      (moduleComponent f (op x)).f n (yon x N n a) :=
  generator_post x a f

private lemma yon_d (x : D) (N : RightModule k D) (i j : ℤ) (a : DGHom k i (generator x).obj N) :
    yon x N j (dd k i j a) = (N.toEnrichedFunctor.obj (op x)).d i j (yon x N i a) := by
  have e := ConcreteCategory.congr_hom
    ((dgRepresentableHomIso k x N.toEnrichedFunctor).hom.comm i j) a
  simp only [ModuleCat.comp_apply] at e
  unfold yon
  erw [← dgRepresentableHomIso_hom_f_apply, ← dgRepresentableHomIso_hom_f_apply]
  exact e.symm

private lemma killsCone_iff_killsHom (x : D) {N P : RightModule k D} (f : N ⟶ P) (a : k) :
    KillsCone (moduleComponent f (op x)) a ↔
      KillsHom k (generator x).obj (asCycle f).val a := by
  constructor
  · intro ht l n m e h u v hu hv
    obtain ⟨z, w, hz, hw⟩ := ht l n m e h (yon x N m u) (yon x P n v)
      (by rw [← yon_d, hu, map_zero]) (by rw [← yon_d, hv, yon_comp])
    refine ⟨(yon x N n).symm z, (yon x P l).symm w, ?_, ?_⟩
    · apply (yon x N m).injective
      rw [yon_d, LinearEquiv.apply_symm_apply, map_smul, hz]
    · apply (yon x P n).injective
      rw [map_add, yon_d, yon_comp, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, map_smul, hw]
  · intro ht l n m e h u v hu hv
    obtain ⟨u, rfl⟩ := (yon x N m).surjective u
    obtain ⟨v, rfl⟩ := (yon x P n).surjective v
    obtain ⟨z, w, hz, hw⟩ := ht l n m e h u v (by
      apply (yon x N (m + 1)).injective
      rw [yon_d, hu, map_zero]) (by
      apply (yon x P m).injective
      rw [yon_d, hv, yon_comp])
    refine ⟨yon x N n z, yon x P l w, ?_, ?_⟩
    · rw [← yon_d, hz, map_smul]
    · rw [← yon_d, ← yon_comp, ← map_add, hw, map_smul]

/-- If `X` and `Y` are sums of the same shifts of `A` and `B`, then for each `e : A ⟶ B` some map
`X ⟶ Y` satisfies `KillsCone` at every object and scalar for which `e` does. -/
lemma exists_map_killsCone {A B X Y : RightModule k D} (t : ShiftedSum k s A X)
    (w : ShiftedSum k s B Y) (e : A ⟶ B) : ∃ f : X ⟶ Y, ∀ (x : Dᵒᵖ) (a : k),
      KillsCone (moduleComponent e x) a → KillsCone (moduleComponent f x) a := by
  have h := (mem_dgCycles k).mpr (diagonal_d t w (asCycle e).val
    ((mem_dgCycles k).mp (asCycle e).property))
  refine ⟨(DGFunctor.homEquivDGCycles k _ _).symm ⟨_, h⟩, ?_⟩
  rintro ⟨x⟩ a ht
  apply (killsCone_iff_killsHom x _ _).mpr
  rw [asCycle, Equiv.apply_symm_apply]
  exact killsHom_diagonal t w (asCycle e).val ((killsCone_iff_killsHom x e a).mp ht)

end Sums

section Isomorphisms

open DGHomotopyCategory

variable {k : Type u} [CommRing k] {D : DGCat k} {M N : RightModule k D}

/-- Every component of an isomorphism of right DG modules satisfies `KillsCone` for scalar one. -/
lemma killsCone_one_of_iso (e : M ≅ N) (x : Dᵒᵖ) : KillsCone (moduleComponent e.hom x) 1 := by
  have : IsIso (moduleComponent e.hom x) :=
    inferInstanceAs (IsIso ((moduleEvaluationFunctor x).map e.hom))
  exact killsCone_one_of_quasiIso _

private lemma weak_of_toH0_eq_id {a : M ⟶ M} (h : (toH0 D).map a = 𝟙 _) : weak D a := by
  obtain ⟨t, ht⟩ := (mem_dgBoundaries k).mp
    ((homOf_eq_iff k _ _).mp (h.trans (homOf_dgId k M).symm))
  exact weak_of_boundary a t ht

/-- If `M` and `N` are isomorphic in the homotopy category, some map `M ⟶ N` satisfies `KillsCone`
for scalar one at every object. -/
lemma exists_map_killsCone_one (e : of k M ≅ of k N) :
    ∃ a : M ⟶ N, ∀ x, KillsCone (moduleComponent a x) 1 := by
  obtain ⟨a, ha⟩ := Path.class_surjective e.hom
  obtain ⟨b, hb⟩ := Path.class_surjective e.inv
  have hab : weak D (a ≫ b) := weak_of_toH0_eq_id (by
    rw [Functor.map_comp, ha, hb]; exact e.hom_inv_id)
  have hba : weak D (b ≫ a) := weak_of_toH0_eq_id (by
    rw [Functor.map_comp, ha, hb]; exact e.inv_hom_id)
  refine ⟨a, fun x => ?_⟩
  have : QuasiIso (moduleComponent a x) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have h₁ : IsIso (HomologicalComplex.homologyMap (moduleComponent (a ≫ b) x) n) :=
      (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((hab x).quasiIsoAt n)
    have h₂ : IsIso (HomologicalComplex.homologyMap (moduleComponent (b ≫ a) x) n) :=
      (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((hba x).quasiIsoAt n)
    rw [moduleComponent_comp, HomologicalComplex.homologyMap_comp] at h₁ h₂
    have := mono_of_mono (HomologicalComplex.homologyMap (moduleComponent a x) n)
      (HomologicalComplex.homologyMap (moduleComponent b x) n)
    have := epi_of_epi (HomologicalComplex.homologyMap (moduleComponent b x) n)
      (HomologicalComplex.homologyMap (moduleComponent a x) n)
    exact isIso_of_mono_of_epi _
  exact killsCone_one_of_quasiIso _

end Isomorphisms

end MathlibExt.CategoryTheory.DGConeAnnihilation
