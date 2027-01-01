/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.TensorGeneratedMonodromy

/-!
# Reconstructing affine monodromy from the tensor generator

The polynomial coordinate ring of the image identifies with an algebra of functions on the
acting group. All matrix coefficients in the generated category belong to this algebra.
A character specializes their values to a tensor automorphism. Conversely, a tensor
automorphism respects every polynomial relation on the generator: a coefficient that vanishes
on the group also vanishes after applying the automorphism, by naturality on a subobject.

## References

* [Deligne and Milne, *Tannakian Categories* (2.9, 2.11, 2.20)][deligneMilne2012tannakian]
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TensorProduct
open MathlibExt.CategoryTheory.TensorGeneratedMonodromy

universe u v

namespace WantedExt.CategoryTheory.TensorGeneratedMonodromy

section Coefficients

variable {k : Type u} [Field k] {Γ : Type v} [Group Γ] {r : ℕ}
  (ρ : Γ →* Matrix.GeneralLinearGroup (Fin r) k)

-- Restrict polynomial coordinates to the displayed group; their kernel is the defining ideal.
private noncomputable def restrictPolynomial :
    MvPolynomial (GLVariables r) k →ₐ[k] (Γ → k) :=
  MvPolynomial.aeval fun i γ ↦ glCoordinates r (ρ γ) i

private lemma restrictPolynomial_apply (p : MvPolynomial (GLVariables r) k) (γ : Γ) :
    restrictPolynomial ρ p γ = MvPolynomial.aeval (glCoordinates r (ρ γ)) p := by
  change (Pi.evalAlgHom k (fun _ : Γ ↦ k) γ).comp (restrictPolynomial ρ) p = _
  congr 1
  ext i
  simp [restrictPolynomial]

private lemma definingIdeal_eq_ker : definingIdeal k Γ r ρ =
    RingHom.ker (restrictPolynomial ρ).toRingHom := by
  ext p
  constructor
  · intro hp
    apply RingHom.mem_ker.mpr
    ext γ
    change restrictPolynomial ρ p γ = 0
    rw [restrictPolynomial_apply]
    have h := isMonodromyPoint_image k Γ r ρ k γ p hp
    simpa [Matrix.GeneralLinearGroup.map_id, MvPolynomial.aeval_def] using h
  · intro hp
    rw [definingIdeal, Submodule.add_eq_sup]
    apply Submodule.mem_sup_right
    rintro _ ⟨γ, rfl⟩
    rw [← restrictPolynomial_apply]
    exact congrFun (RingHom.mem_ker.mp hp) γ

variable {S : Type u} [CommRing S] [Algebra k S]

-- Points are characters on the algebra of polynomial coordinate functions on the group.
private lemma point_iff_character (g : Matrix.GeneralLinearGroup (Fin r) S) :
    IsMonodromyPoint k Γ r ρ S g ↔
      ∃ χ : (restrictPolynomial ρ).range →ₐ[k] S,
        χ.comp (restrictPolynomial ρ).rangeRestrict = MvPolynomial.aeval (glCoordinates r g) := by
  let f := (restrictPolynomial ρ).rangeRestrict
  let e := MvPolynomial.aeval (R := k) (glCoordinates r g)
  have hk : RingHom.ker f.toRingHom = definingIdeal k Γ r ρ :=
    (AlgHom.ker_rangeRestrict _).trans (definingIdeal_eq_ker ρ).symm
  constructor
  · intro h
    have H : RingHom.ker f.toRingHom ≤ RingHom.ker e.toRingHom := by
      rw [hk]
      exact h
    exact ⟨f.liftOfSurjective (restrictPolynomial ρ).rangeRestrict_surjective e H,
      AlgHom.liftOfSurjective_comp ..⟩
  · rintro ⟨χ, hχ⟩ p hp
    change e p = 0
    change χ.comp f = e at hχ
    rw [← hχ, AlgHom.comp_apply, show f p = 0 from RingHom.mem_ker.mp (hk.symm ▸ hp), map_zero]

private noncomputable abbrev Reg := (restrictPolynomial ρ).range

private lemma coord_reg (i : GLVariables r) : (fun γ ↦ glCoordinates r (ρ γ) i) ∈ Reg ρ :=
  ⟨MvPolynomial.X i, by simp [restrictPolynomial]⟩

-- The tautological matrix is invertible over the restriction algebra itself.
private noncomputable def liftedGen : Matrix.GeneralLinearGroup (Fin r) (Reg ρ) := by
  let M : Matrix (Fin r) (Fin r) (Reg ρ) := fun i j ↦ ⟨_, coord_reg ρ (.inl (i, j))⟩
  let t : Reg ρ := ⟨_, coord_reg ρ (.inr ())⟩
  have h : M.det * t = 1 := by
    ext γ
    let e := (Pi.evalRingHom (fun _ : Γ ↦ k) γ).comp (Reg ρ).val.toRingHom
    change e M.det * (ρ γ)⁻¹.val.det = 1
    rw [RingHom.map_det]
    change (ρ γ).val.det * ((ρ γ)⁻¹).val.det = 1
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  exact Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_dvd_one.mpr ⟨t, h.symm⟩)

private lemma liftedGen_eval (γ : Γ) : Matrix.GeneralLinearGroup.map
    ((Pi.evalRingHom (fun _ : Γ ↦ k) γ).comp (Reg ρ).val.toRingHom) (liftedGen ρ) = ρ γ := by
  ext i j
  rfl

private lemma regular_inv {f : Γ → k} (hf : f ∈ Reg ρ) : (fun γ ↦ f γ⁻¹) ∈ Reg ρ := by
  obtain ⟨p, rfl⟩ := hf
  let c (i : GLVariables r) : Reg ρ := glCoordinates r (liftedGen ρ)⁻¹ i
  convert (MvPolynomial.aeval c p).property using 1
  funext γ
  change restrictPolynomial ρ p γ⁻¹ = _
  rw [restrictPolynomial_apply]
  let e := (Pi.evalAlgHom k (fun _ : Γ ↦ k) γ).comp (Reg ρ).val
  suffices he : MvPolynomial.aeval (glCoordinates r (ρ γ⁻¹)) = e.comp (MvPolynomial.aeval c) from
    DFunLike.congr_fun he p
  ext i
  simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
  rcases i with ⟨i, j⟩ | ⟨⟩
  · change ρ γ⁻¹ i j = Matrix.GeneralLinearGroup.map e.toRingHom (liftedGen ρ)⁻¹ i j
    rw [Matrix.GeneralLinearGroup.map_inv, show Matrix.GeneralLinearGroup.map e.toRingHom
      (liftedGen ρ) = ρ γ from liftedGen_eval ρ γ, map_inv]
  · change ((ρ γ⁻¹)⁻¹).val.det = e (((liftedGen ρ)⁻¹)⁻¹).val.det
    rw [map_inv, inv_inv, inv_inv, ← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1

-- Regularity of all coefficients is preserved by each constructor of the generated category.
private def Good (X : FDRep k Γ) : Prop :=
  ∀ (x : X) (l : X →ₗ[k] k), (fun γ ↦ l (X.ρ γ x)) ∈ Reg ρ

private abbrev underlying {X Y : FDRep k Γ} (i : X ⟶ Y) : X →ₗ[k] Y := i.hom.hom.hom

private lemma equivariant {X Y : FDRep k Γ} (i : X ⟶ Y) (γ : Γ) (x : X) :
    underlying i (X.ρ γ x) = Y.ρ γ (underlying i x) := CategoryTheory.congr_fun (i.comm γ) x

private lemma good_sub {X Y : FDRep k Γ} (i : X ⟶ Y) [Mono i] (hY : Good ρ Y) : Good ρ X := by
  intro x l
  let f := underlying i
  let F := Action.forget (FGModuleCat k) Γ ⋙ forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)
  have hf : f.ker = ⊥ := LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective (F.map i)).mp
    (inferInstanceAs (Mono (F.map i))))
  convert hY (f x) (l.comp f.leftInverse) using 1
  funext γ
  change l (X.ρ γ x) = l (f.leftInverse (Y.ρ γ (underlying i x)))
  rw [← equivariant]
  exact congrArg l (LinearMap.leftInverse_apply_of_inj hf _).symm

private lemma good_quot {X Y : FDRep k Γ} (i : X ⟶ Y) [Epi i] (hX : Good ρ X) : Good ρ Y := by
  intro y l
  let F := Action.forget (FGModuleCat k) Γ ⋙ forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)
  have hi : Function.Surjective (underlying i) :=
    (ModuleCat.epi_iff_surjective (F.map i)).mp (inferInstanceAs (Epi (F.map i)))
  obtain ⟨x, rfl⟩ := hi y
  convert hX x (l.comp (underlying i)) using 1
  funext γ
  exact congrArg l (equivariant i γ x).symm

private lemma good_tensor {X Y : FDRep k Γ} (hX : Good ρ X) (hY : Good ρ Y) :
    Good ρ (X ⊗ Y) := by
  classical
  intro z l
  induction (show X ⊗[k] Y from z) using TensorProduct.inductionOn with
  | tmul x y =>
    let b := Module.finBasis k X
    let m (i : Fin (Module.finrank k X)) := l.comp (TensorProduct.mk k X Y (b i))
    have h := (Reg ρ).sum_mem (t := Finset.univ) fun i _ ↦
      (Reg ρ).mul_mem (hX x (b.coord i)) (hY y (m i))
    convert h using 1
    funext γ
    rw [Finset.sum_apply]
    change l (X.ρ γ x ⊗ₜ[k] Y.ρ γ y) = ∑ i, b.repr (X.ρ γ x) i * l (b i ⊗ₜ[k] Y.ρ γ y)
    conv_lhs => rw [← b.sum_repr (X.ρ γ x)]
    simp only [TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum, map_smul, smul_eq_mul]
  | add a b ha hb => simpa [map_add, Pi.add_def] using (Reg ρ).add_mem ha hb

private lemma good_sum {X Y : FDRep k Γ} (hX : Good ρ X) (hY : Good ρ Y) : Good ρ (X ⊞ Y) := by
  intro z l
  let i : X ⟶ X ⊞ Y := biprod.inl
  let j : Y ⟶ X ⊞ Y := biprod.inr
  let x := underlying (biprod.fst : X ⊞ Y ⟶ X) z
  let y := underlying (biprod.snd : X ⊞ Y ⟶ Y) z
  have hz : underlying i x + underlying j y = z :=
    CategoryTheory.congr_fun (biprod.total (X := X) (Y := Y)) z
  convert (Reg ρ).add_mem (hX x (l.comp (underlying i))) (hY y (l.comp (underlying j))) using 1
  funext γ
  rw [← hz]
  simp only [map_add, Pi.add_apply, LinearMap.comp_apply, equivariant]

private lemma good_generator : Good ρ (generatorRepresentation k Γ r ρ) := by
  classical
  intro x l
  let b := Pi.basisFun k (Fin r)
  have h (i : Fin r) : (fun γ ↦ (ρ γ).val.mulVec x i) ∈ Reg ρ := by
    convert (Reg ρ).sum_mem (t := Finset.univ) (fun j _ ↦
      (Reg ρ).mul_mem (coord_reg ρ (.inl (i, j))) ((Reg ρ).algebraMap_mem (x j))) using 1
    funext γ
    rw [Finset.sum_apply]
    rfl
  convert (Reg ρ).sum_mem (t := Finset.univ) (fun i _ ↦
    (Reg ρ).mul_mem (h i) ((Reg ρ).algebraMap_mem (l (b i)))) using 1
  funext γ
  rw [Finset.sum_apply]
  change l ((ρ γ).val.mulVec x) = ∑ i, (ρ γ).val.mulVec x i * l (b i)
  conv_lhs => rw [← b.sum_repr ((ρ γ).val.mulVec x)]
  simp only [b, map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr]

private lemma good_generated {X : FDRep k Γ} (h : Generated k Γ r ρ X) : Good ρ X := by
  induction h with
  | unit => exact fun x l ↦ (Reg ρ).algebraMap_mem (l x)
  | generator => exact good_generator ρ
  | iso _ e h => exact good_quot ρ e.hom h
  | tensor _ _ h h' => exact good_tensor ρ h h'
  | dual h ih =>
    intro x l
    obtain ⟨v, hv⟩ := (Module.evalEquiv k _).surjective l
    subst l
    exact regular_inv ρ (ih v x)
  | sum _ _ h h' => exact good_sum ρ h h'
  | subobject i _ ih => exact good_sub ρ i ih
  | quotient i _ ih => exact good_quot ρ i ih

end Coefficients

section Relations

variable {k : Type u} [Field k] {Γ : Type v} [Group Γ] {r : ℕ}
  {ρ : Γ →* Matrix.GeneralLinearGroup (Fin r) k} {S : Type u} [CommRing S] [Algebra k S]

private noncomputable abbrev app (η : TensorAutomorphisms k Γ r ρ S)
    (X : GeneratedCategory k Γ r ρ) :
    letI := (algebraMap k S).toAlgebra
    (S ⊗[k] X.obj) →ₗ[S] S ⊗[k] X.obj :=
  (η.asIso.hom.hom.app X).hom

private noncomputable abbrev extendForm {V : Type u} [AddCommGroup V] [Module k V]
    (l : V →ₗ[k] k) : S ⊗[k] V →ₗ[S] S := ((Algebra.linearMap k S).comp l).liftBaseChange S

private noncomputable def value (η : TensorAutomorphisms k Γ r ρ S) (X : GeneratedCategory k Γ r ρ)
    (l : X.obj →ₗ[k] k) (x : X.obj) : S :=
  let a := app η X
  letI := (algebraMap k S).toAlgebra
  extendForm l (a (1 ⊗ₜ[k] x))

private lemma value_natural (η : TensorAutomorphisms k Γ r ρ S)
    {X Y : GeneratedCategory k Γ r ρ} (f : X.obj ⟶ Y.obj) (l : Y.obj →ₗ[k] k) (x : X.obj) :
    value η Y l (underlying f x) = value η X (l.comp (underlying f)) x := by
  let n := η.asIso.hom.hom.naturality (ObjectProperty.homMk f : X ⟶ Y)
  let a := app η X
  let b := app η Y
  let := (algebraMap k S).toAlgebra
  have h : b (1 ⊗ₜ[k] underlying f x) = (underlying f).baseChange S (a (1 ⊗ₜ[k] x)) :=
    CategoryTheory.congr_fun n ((1 : S) ⊗ₜ[k] x)
  change extendForm l (b _) = extendForm (l.comp (underlying f)) (a _)
  rw [h]
  exact LinearMap.congr_fun (LinearMap.liftBaseChange_comp S _ _).symm _

-- The common kernel of the translates of a linear form is a generated subobject.
private lemma value_zero_of_orbit (η : TensorAutomorphisms k Γ r ρ S)
    (X : GeneratedCategory k Γ r ρ) (l : X.obj →ₗ[k] k) (x : X.obj)
    (hx : ∀ γ, l (X.obj.ρ γ x) = 0) : value η X l x = 0 := by
  let N : Submodule k X.obj := ⨅ γ : Γ, LinearMap.ker (l.comp (X.obj.ρ γ))
  have hN (z : X.obj) : z ∈ N ↔ ∀ γ, l (X.obj.ρ γ z) = 0 := by simp [N]
  have hstable (g : Γ) : N ≤ N.comap (X.obj.ρ g) := by
    intro y hy
    apply (hN _).2
    intro γ
    simpa using (hN y).1 hy (γ * g)
  let Y := FDRep.of (Representation.subrepresentation X.obj.ρ N hstable)
  let i : Y ⟶ X.obj := ⟨InducedCategory.homMk (ModuleCat.ofHom N.subtype), fun _ ↦ rfl⟩
  have : Mono i := ConcreteCategory.mono_of_injective i Subtype.val_injective
  let Z : GeneratedCategory k Γ r ρ := ⟨Y, .subobject i X.property⟩
  let z : Z.obj := ⟨x, (hN x).2 hx⟩
  have hz := value_natural η (X := Z) (Y := X) i l z
  have hl : l.comp (underlying i) = 0 := by
    ext y
    change l (y : N).val = 0
    simpa using (hN (y : N).val).1 (y : N).property (1 : Γ)
  rw [hl] at hz
  exact hz.trans (by simp [value, extendForm])

-- Pair each group coefficient with the scalar obtained from the automorphism. Products of
-- pairs come from tensor products, and sums come from biproducts.
private def Realized (η : TensorAutomorphisms k Γ r ρ S) (p : (Γ → k) × S) : Prop :=
  ∃ (X : GeneratedCategory k Γ r ρ) (l : X.obj →ₗ[k] k) (x : X.obj),
    (∀ γ, l (X.obj.ρ γ x) = p.1 γ) ∧ value η X l x = p.2

private lemma realized_add (η : TensorAutomorphisms k Γ r ρ S) {p q : (Γ → k) × S}
    (hp : Realized η p) (hq : Realized η q) : Realized η (p + q) := by
  obtain ⟨X, l, x, hx, hηx⟩ := hp
  obtain ⟨Y, m, y, hy, hηy⟩ := hq
  let Z : GeneratedCategory k Γ r ρ := ⟨X.obj ⊞ Y.obj, .sum X.property Y.property⟩
  let i : X.obj ⟶ Z.obj := biprod.inl
  let j : Y.obj ⟶ Z.obj := biprod.inr
  let L : Z.obj →ₗ[k] k := l.comp (underlying biprod.fst) + m.comp (underlying biprod.snd)
  have Li : L.comp (underlying i) = l := by
    ext z
    change l (underlying (biprod.inl ≫ biprod.fst : X.obj ⟶ X.obj) z) +
      m (underlying (biprod.inl ≫ biprod.snd : X.obj ⟶ Y.obj) z) = _
    simp [underlying]
  have Lj : L.comp (underlying j) = m := by
    ext z
    change l (underlying (biprod.inr ≫ biprod.fst : Y.obj ⟶ X.obj) z) +
      m (underlying (biprod.inr ≫ biprod.snd : Y.obj ⟶ Y.obj) z) = _
    simp [underlying]
  refine ⟨Z, L, underlying i x + underlying j y, fun γ ↦ ?_, ?_⟩
  · have hi := CategoryTheory.congr_fun (i.comm γ) x
    have hj := CategoryTheory.congr_fun (j.comm γ) y
    change underlying i (X.obj.ρ γ x) = Z.obj.ρ γ (underlying i x) at hi
    change underlying j (Y.obj.ρ γ y) = Z.obj.ρ γ (underlying j y) at hj
    rw [map_add, map_add, ← hi, ← hj]
    exact congrArg₂ (· + ·) ((LinearMap.congr_fun Li _).trans (hx γ))
      ((LinearMap.congr_fun Lj _).trans (hy γ))
  · have hxi := value_natural η (X := X) (Y := Z) i L x
    have hyj := value_natural η (X := Y) (Y := Z) j L y
    rw [Li, hηx] at hxi
    rw [Lj, hηy] at hyj
    simpa [value, TensorProduct.tmul_add] using congrArg₂ (· + ·) hxi hyj

private noncomputable abbrev prodForm {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (l : V →ₗ[k] k) (m : W →ₗ[k] k) : V ⊗[k] W →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map l m)

private lemma prodForm_ext {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (l : V →ₗ[k] k) (m : W →ₗ[k] k)
    (v : S ⊗[k] V) (w : S ⊗[k] W) :
    extendForm (prodForm l m) ((AlgebraTensorModule.distribBaseChange k S V W).symm (v ⊗ₜ[S] w)) =
      extendForm l v * extendForm m w := by
  induction v using TensorProduct.inductionOn with
  | tmul a x =>
    induction w using TensorProduct.inductionOn with
    | tmul b y => simp [extendForm, prodForm, mul_mul_mul_comm]
    | add u v hu hv => simp [TensorProduct.tmul_add, mul_add, hu, hv]
  | add u v hu hv => simp [TensorProduct.add_tmul, add_mul, hu, hv]

private lemma fibre_mu (X Y : GeneratedCategory k Γ r ρ) :
    Functor.LaxMonoidal.μ (fibre k Γ r ρ) X Y = 𝟙 _ := by
  ext z
  rfl

private lemma realized_mul (η : TensorAutomorphisms k Γ r ρ S) {p q : (Γ → k) × S}
    (hp : Realized η p) (hq : Realized η q) : Realized η (p * q) := by
  obtain ⟨X, l, x, hx, hηx⟩ := hp
  obtain ⟨Y, m, y, hy, hηy⟩ := hq
  refine ⟨X ⊗ Y, prodForm l m, x ⊗ₜ[k] y, fun γ ↦ ?_, ?_⟩
  · exact congrArg₂ (· * ·) (hx γ) (hy γ)
  · have ht := η.asIso.hom.isMonoidal.tensor X Y
    change Functor.LaxMonoidal.μ (scalarFibre k Γ r ρ S) X Y ≫ _ =
      _ ≫ Functor.LaxMonoidal.μ (scalarFibre k Γ r ρ S) X Y at ht
    have hμ : Functor.LaxMonoidal.μ (scalarFibre k Γ r ρ S) X Y =
        Functor.LaxMonoidal.μ (ModuleCat.extendScalars (algebraMap k S))
          ((fibre k Γ r ρ).obj X) ((fibre k Γ r ρ).obj Y) := by
      rw [Functor.LaxMonoidal.comp_μ (fibre k Γ r ρ) (ModuleCat.extendScalars (algebraMap k S)),
        fibre_mu, CategoryTheory.Functor.map_id, Category.comp_id]
    rw [hμ] at ht
    let a := app η X
    let b := app η Y
    let c := app η (X ⊗ Y)
    let := (algebraMap k S).toAlgebra
    let d := (AlgebraTensorModule.distribBaseChange k S X.obj Y.obj).symm
    have h : c (d (((1 : S) ⊗ₜ[k] x) ⊗ₜ[S] ((1 : S) ⊗ₜ[k] y))) =
        d (a (1 ⊗ₜ[k] x) ⊗ₜ[S] b (1 ⊗ₜ[k] y)) :=
      CategoryTheory.congr_fun ht (((1 : S) ⊗ₜ[k] x) ⊗ₜ[S] ((1 : S) ⊗ₜ[k] y))
    simp only [d, AlgebraTensorModule.distribBaseChange_symm_tmul, one_mul] at h
    change extendForm (prodForm l m) (c _) = p.2 * q.2
    rw [h, prodForm_ext]
    exact congrArg₂ (· * ·) hηx hηy

private lemma realized_const (η : TensorAutomorphisms k Γ r ρ S) (t : k) :
    Realized η (algebraMap k ((Γ → k) × S) t) := by
  let X := 𝟙_ (GeneratedCategory k Γ r ρ)
  refine ⟨X, LinearMap.id (R := k) (M := k), t, fun _ ↦ rfl, ?_⟩
  have h : η.asIso.hom.hom.app X = 𝟙 _ := by
    apply (cancel_epi (Functor.LaxMonoidal.ε (scalarFibre k Γ r ρ S))).mp
    exact η.asIso.hom.isMonoidal.unit.trans (Category.comp_id _).symm
  unfold value app
  rw [h]
  let := (algebraMap k S).toAlgebra
  change (1 : S) * (algebraMap k S) t = _
  exact one_mul _

private def pairs (η : TensorAutomorphisms k Γ r ρ S) : Subalgebra k ((Γ → k) × S) where
  carrier := {p | Realized η p}
  mul_mem' := realized_mul η
  add_mem' := realized_add η
  algebraMap_mem' := realized_const η
  zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using realized_const η 0
  one_mem' := by simpa only [Set.mem_ofPred_eq, map_one] using realized_const η 1

private lemma basis_entry {V : Type u} [AddCommGroup V] [Module S V]
    (b : Module.Basis (Fin r) S V) (g : Matrix.GeneralLinearGroup (Fin r) S) (i j : Fin r) :
    b.repr ((Matrix.GeneralLinearGroup.toLin' b g).toLinearEquiv (b j)) i = g i j := by
  classical
  simp [Matrix.GeneralLinearGroup.toLin'_apply, Fintype.linearCombination_apply,
    Matrix.mulVec, dotProduct, Finsupp.single_apply]

private lemma gen_entry (η : TensorAutomorphisms k Γ r ρ S) (i j : Fin r) :
    (fun γ ↦ ρ γ i j, generatorMatrix k Γ r ρ S η i j) ∈ pairs η := by
  classical
  let X := generator k Γ r ρ
  let l := LinearMap.proj (R := k) (φ := fun _ : Fin r ↦ k) i
  let x := Pi.basisFun k (Fin r) j
  refine ⟨X, l, x, fun γ ↦ ?_, ?_⟩
  · change Matrix.mulVec (ρ γ).val x i = _
    simp [x, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
  · let b := scalarGeneratorBasis k Γ r ρ S
    have h := basis_entry b (generatorMatrix k Γ r ρ S η) i j
    unfold generatorMatrix at h
    rw [MulEquiv.apply_symm_apply] at h
    let a := app η X
    let := (algebraMap k S).toAlgebra
    have hl : extendForm (S := S) l = b.coord i := by
      ext z
      change (1 : S) * algebraMap k S (Pi.single (M := fun _ : Fin r ↦ k) z 1 i) =
        ((Pi.basisFun k (Fin r)).baseChange S).repr ((1 : S) ⊗ₜ[k] Pi.single z 1) i
      simp [Algebra.smul_def]
    have hb : b j = (1 : S) ⊗ₜ[k] x := Module.Basis.baseChange_apply ..
    change b.repr (a (b j)) i = _ at h
    rw [hb] at h
    change extendForm l (a _) = _
    rw [hl]
    exact h

-- Adjoin fractions with powers of one fixed denominator, inside the ambient algebra.
private def clearDenom {R : Type*} [CommRing R] [Algebra k R] (B : Subalgebra k R)
    (d : R) (hd : d ∈ B) : Subalgebra k R where
  carrier := {p | ∃ n : ℕ, d ^ n * p ∈ B}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  algebraMap_mem' t := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by simpa only [pow_add, mul_mul_mul_comm] using B.mul_mem hn hm⟩
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [mul_add, pow_add, mul_assoc (d ^ n) (d ^ m) b, mul_comm (d ^ n) (d ^ m), mul_assoc]
    exact B.add_mem (B.mul_mem (B.pow_mem hd m) hn) (B.mul_mem (B.pow_mem hd n) hm)

-- Clear powers of the determinant to realize polynomial evaluations as coefficients.
-- Equality of their group values then forces equality after applying the automorphism.
private lemma eval_agrees (η : TensorAutomorphisms k Γ r ρ S) (p : MvPolynomial (GLVariables r) k)
    {q : (Γ → k) × S} (hq : q ∈ pairs η)
    (hp : ∀ γ, MvPolynomial.aeval (glCoordinates r (ρ γ)) p = q.1 γ) :
    MvPolynomial.aeval (glCoordinates r (generatorMatrix k Γ r ρ S η)) p = q.2 := by
  classical
  let g := generatorMatrix k Γ r ρ S η
  let A := pairs η
  let M : Matrix (Fin r) (Fin r) A := fun i j ↦ ⟨_, gen_entry η i j⟩
  let d : (Γ → k) × S := (fun γ ↦ (ρ γ).val.det, g.val.det)
  have hd : d ∈ A := by
    suffices he : A.val M.det = d from he ▸ M.det.property
    apply Prod.ext
    · funext γ
      exact RingHom.map_det (((Pi.evalRingHom (fun _ : Γ ↦ k) γ).comp
        (RingHom.fst (Γ → k) S)).comp A.val.toRingHom) M
    · exact RingHom.map_det ((RingHom.snd (Γ → k) S).comp A.val.toRingHom) M
  let B := clearDenom A d hd
  let c (i : GLVariables r) : (Γ → k) × S := (fun γ ↦ glCoordinates r (ρ γ) i, glCoordinates r g i)
  have hc (i : GLVariables r) : c i ∈ B := by
    rcases i with ⟨i, j⟩ | ⟨⟩
    · exact ⟨0, by simpa [c, glCoordinates] using gen_entry η i j⟩
    · refine ⟨1, ?_⟩
      have hdet {R : Type u} [CommRing R] (a : Matrix.GeneralLinearGroup (Fin r) R) :
          a.val.det * (a⁻¹).val.det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
      have he : d * c (.inr ()) = 1 := Prod.ext (funext fun γ ↦ hdet (ρ γ)) (hdet g)
      simpa only [pow_one, he] using A.one_mem
  let e := MvPolynomial.aeval (R := k) fun i ↦ (⟨c i, hc i⟩ : B)
  let z := (e p).val
  have he (γ : Γ) : z.1 γ = MvPolynomial.aeval (glCoordinates r (ρ γ)) p := by
    let π := (Pi.evalAlgHom k (fun _ : Γ ↦ k) γ).comp ((AlgHom.fst k (Γ → k) S).comp B.val)
    suffices h : π.comp e = MvPolynomial.aeval (glCoordinates r (ρ γ)) from DFunLike.congr_fun h p
    ext i
    simp [π, e, c]
  have hs : z.2 = MvPolynomial.aeval (glCoordinates r g) p := by
    let π := (AlgHom.snd k (Γ → k) S).comp B.val
    suffices h : π.comp e = MvPolynomial.aeval (glCoordinates r g) from DFunLike.congr_fun h p
    ext i
    simp [π, e, c]
  have hqB : q ∈ B := ⟨0, by simpa only [pow_zero, one_mul] using hq⟩
  obtain ⟨n, X, l, x, hx, hv⟩ := B.sub_mem (e p).property hqB
  have h0 : ∀ γ, l (X.obj.ρ γ x) = 0 := by
    intro γ
    rw [hx]
    change d.1 γ ^ n * (z.1 γ - q.1 γ) = 0
    rw [he, hp, sub_self, mul_zero]
  have hz := (value_zero_of_orbit η X l x h0).symm.trans hv
  change 0 = g.val.det ^ n * (z.2 - q.2) at hz
  have hu : IsUnit g.val.det := (Matrix.GeneralLinearGroup.det g).isUnit
  exact hs.symm.trans (sub_eq_zero.mp ((hu.pow n).mul_right_eq_zero.mp hz.symm))

private lemma gen_point (η : TensorAutomorphisms k Γ r ρ S) :
    IsMonodromyPoint k Γ r ρ S (generatorMatrix k Γ r ρ S η) := by
  intro p hp
  apply eval_agrees η p (q := 0) (pairs η).zero_mem
  intro γ
  have h := isMonodromyPoint_image k Γ r ρ k γ p hp
  simpa [MvPolynomial.aeval_def, Matrix.GeneralLinearGroup.map_id] using h

end Relations

section Reconstruction

variable {k : Type u} [Field k] {Γ : Type v} [Group Γ] {r : ℕ}
  {ρ : Γ →* Matrix.GeneralLinearGroup (Fin r) k} {S : Type u} [CommRing S] [Algebra k S]

private lemma coord_base {V : Type u} [AddCommGroup V] [Module k V]
    {ι : Type*} (b : Module.Basis ι k V) (i : ι) :
    extendForm (S := S) (b.coord i) = (b.baseChange S).coord i := by
  apply AlgebraTensorModule.ext
  intro s x
  change s * algebraMap k S (b.repr x i) = (b.baseChange S).repr (s ⊗ₜ[k] x) i
  simp [Algebra.smul_def, mul_comm]

private lemma ext_forms {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {x y : S ⊗[k] V} (h : ∀ l : V →ₗ[k] k, extendForm l x = extendForm l y) : x = y := by
  let b := Module.finBasis k V
  apply (b.baseChange S).repr.injective
  ext i
  change (b.baseChange S).coord i x = (b.baseChange S).coord i y
  rw [← coord_base]
  exact h _

private lemma matrix_inj : Function.Injective (generatorMatrix k Γ r ρ S) := by
  intro a b hab
  have he (X : GeneratedCategory k Γ r ρ) (x : X.obj) (l : X.obj →ₗ[k] k) :
      value a X l x = value b X l x := by
    obtain ⟨p, hp⟩ := good_generated ρ X.property x l
    have h (γ : Γ) : MvPolynomial.aeval (glCoordinates r (ρ γ)) p = l (X.obj.ρ γ x) :=
      (restrictPolynomial_apply ρ p γ).symm.trans (congrFun hp γ)
    have hv (c : TensorAutomorphisms k Γ r ρ S) :=
      eval_agrees c p (q := (fun γ ↦ l (X.obj.ρ γ x), value c X l x))
        ⟨X, l, x, fun _ ↦ rfl, rfl⟩ h
    exact (hv a).symm.trans
      ((congrArg (fun g ↦ MvPolynomial.aeval (glCoordinates r g) p) hab).trans (hv b))
  apply Aut.ext
  apply Iso.ext
  apply LaxMonoidalFunctor.hom_ext
  apply NatTrans.ext
  funext X
  apply ModuleCat.hom_ext
  let aX := app a X
  let bX := app b X
  let := (algebraMap k S).toAlgebra
  change aX = bX
  apply AlgebraTensorModule.ext
  intro s x
  rw [TensorProduct.tmul_eq_smul_one_tmul s, map_smul, map_smul]
  exact congrArg (s • ·) (ext_forms (fun l ↦ he X x l))

section Specialization

variable {V W U : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]

-- A family of linear maps on the group with regular matrix coefficients.
private structure Family (ρ : Γ →* Matrix.GeneralLinearGroup (Fin r) k)
    (V W : Type u) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] where
  atGroup : Γ → V →ₗ[k] W
  regular : ∀ (x : V) (l : W →ₗ[k] k), (fun γ ↦ l (atGroup γ x)) ∈ Reg ρ

private def Family.c (F : Family ρ V W) (l : W →ₗ[k] k) : V →ₗ[k] Reg ρ where
  toFun x := ⟨_, F.regular x l⟩
  map_add' x y := Subtype.ext (funext fun γ ↦ by simp)
  map_smul' t x := Subtype.ext (funext fun γ ↦ by simp)

variable (χ : Reg ρ →ₐ[k] S)

-- Specialize in a finite basis. The pairing formula below is independent of that basis.
private noncomputable def Family.op [Module.Finite k W] (F : Family ρ V W) :
    S ⊗[k] V →ₗ[S] S ⊗[k] W :=
  let b := Module.finBasis k W
  (∑ i, ((TensorProduct.mk k S W).flip (b i)).comp
    (χ.toLinearMap.comp (F.c (b.coord i)))).liftBaseChange S

private lemma Family.op_one [Module.Finite k W] (F : Family ρ V W) (x : V) :
    let b := Module.finBasis k W
    F.op χ (1 ⊗ₜ[k] x) = ∑ i, χ (F.c (b.coord i) x) ⊗ₜ[k] b i := by
  simp [Family.op, LinearMap.sum_apply]

private lemma Family.eval_op [Module.Finite k W] (F : Family ρ V W) (x : V) (l : W →ₗ[k] k) :
    extendForm l (F.op χ (1 ⊗ₜ[k] x)) = χ (F.c l x) := by
  classical
  let b := Module.finBasis k W
  rw [F.op_one]
  simp only [map_sum, extendForm, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
    Algebra.linearMap_apply, smul_eq_mul]
  change ∑ i, χ (F.c (b.coord i) x) * algebraMap k S (l (b i)) = _
  simp_rw [← χ.commutes, ← map_mul]
  rw [← map_sum]
  apply congrArg χ
  apply Subtype.ext
  funext γ
  let e := (Pi.evalRingHom (fun _ : Γ ↦ k) γ).comp (Reg ρ).val.toRingHom
  change e (∑ i, F.c (b.coord i) x * algebraMap k (Reg ρ) (l (b i))) = _
  rw [map_sum]
  change ∑ i, b.repr (F.atGroup γ x) i * l (b i) = l (F.atGroup γ x)
  conv_rhs => rw [← b.sum_repr (F.atGroup γ x)]
  simp only [map_sum, map_smul, smul_eq_mul]

private def Family.const (f : V →ₗ[k] W) : Family ρ V W where
  atGroup _ := f
  regular x l := (Reg ρ).algebraMap_mem (l (f x))

private lemma Family.op_const [Module.Finite k W] (f : V →ₗ[k] W) :
    (Family.const (ρ := ρ) f).op χ = f.baseChange S := by
  apply AlgebraTensorModule.ext
  intro s x
  rw [tmul_eq_smul_one_tmul s, map_smul, map_smul]
  apply congrArg (s • ·)
  apply ext_forms
  intro l
  rw [Family.eval_op, LinearMap.baseChange_tmul]
  exact (χ.commutes (l (f x))).trans (by simp [extendForm])

private lemma Family.op_comp [Module.Finite k W] [Module.Finite k U]
    (F : Family ρ V W) (G : Family ρ W U) (H : Family ρ V U)
    (h : ∀ γ, H.atGroup γ = (G.atGroup γ).comp (F.atGroup γ)) :
    H.op χ = (G.op χ).comp (F.op χ) := by
  classical
  apply AlgebraTensorModule.ext
  intro s x
  rw [tmul_eq_smul_one_tmul s, map_smul, map_smul]
  apply congrArg (s • ·)
  apply ext_forms
  intro l
  let b := Module.finBasis k W
  rw [Family.eval_op, LinearMap.comp_apply, Family.op_one]
  simp only [tmul_eq_smul_one_tmul (χ _), map_sum, map_smul, Family.eval_op, smul_eq_mul]
  change χ (H.c l x) = ∑ i, χ (F.c (b.coord i) x) * χ (G.c l (b i))
  simp_rw [← map_mul]
  rw [← map_sum]
  apply congrArg χ
  apply Subtype.ext
  funext γ
  let e := (Pi.evalRingHom (fun _ : Γ ↦ k) γ).comp (Reg ρ).val.toRingHom
  change _ = e (∑ i, F.c (b.coord i) x * G.c l (b i))
  rw [map_sum]
  change l (H.atGroup γ x) = ∑ i, b.repr (F.atGroup γ x) i * l (G.atGroup γ (b i))
  rw [h, LinearMap.comp_apply]
  conv_lhs => rw [← b.sum_repr (F.atGroup γ x)]
  simp only [map_sum, map_smul, smul_eq_mul]

private noncomputable def repFam (X : GeneratedCategory k Γ r ρ) : Family ρ X.obj X.obj :=
  ⟨X.obj.ρ, good_generated ρ X.property⟩

private noncomputable def invFam (X : GeneratedCategory k Γ r ρ) : Family ρ X.obj X.obj :=
  ⟨fun γ ↦ X.obj.ρ γ⁻¹, fun x l ↦ regular_inv ρ (good_generated ρ X.property x l)⟩

private lemma Family.op_tensor_one (X Y : GeneratedCategory k Γ r ρ) (x : X.obj) (y : Y.obj) :
    (repFam (X ⊗ Y)).op χ (1 ⊗ₜ[k] (x ⊗ₜ[k] y)) =
      (AlgebraTensorModule.distribBaseChange k S X.obj Y.obj).symm
        ((repFam X).op χ (1 ⊗ₜ[k] x) ⊗ₜ[S] (repFam Y).op χ (1 ⊗ₜ[k] y)) := by
  let b := Module.finBasis k X.obj
  let c := Module.finBasis k Y.obj
  let t := b.tensorProduct c
  apply (t.baseChange S).repr.injective
  ext ⟨i, j⟩
  have hL : t.coord (i, j) = prodForm (b.coord i) (c.coord j) := by
    apply TensorProduct.ext'
    intro v w
    change (b.tensorProduct c).repr (v ⊗ₜ[k] w) (i, j) = b.repr v i * c.repr w j
    simp [mul_comm]
  change (t.baseChange S).coord (i, j) _ = (t.baseChange S).coord (i, j) _
  rw [← coord_base, hL, prodForm_ext, Family.eval_op, Family.eval_op, Family.eval_op, ← map_mul]
  apply congrArg χ
  rfl

-- Specializing the inverse action supplies the inverse over an arbitrary coefficient ring.
private noncomputable def component (X : GeneratedCategory k Γ r ρ) :
    (S ⊗[k] X.obj) ≃ₗ[S] (S ⊗[k] X.obj) := by
  apply LinearEquiv.ofLinearMap ((repFam X).op χ) ((invFam X).op χ)
  · have h := Family.op_comp χ (invFam X) (repFam X) (Family.const LinearMap.id)
      (fun γ ↦ by change 1 = X.obj.ρ γ * X.obj.ρ γ⁻¹; rw [← map_mul, mul_inv_cancel, map_one])
    simpa [Family.op_const] using h.symm
  · have h := Family.op_comp χ (repFam X) (invFam X) (Family.const LinearMap.id)
      (fun γ ↦ by change 1 = X.obj.ρ γ⁻¹ * X.obj.ρ γ; rw [← map_mul, inv_mul_cancel, map_one])
    simpa [Family.op_const] using h.symm

private lemma comp_natural {X Y : GeneratedCategory k Γ r ρ} (i : X.obj ⟶ Y.obj) :
    ((repFam Y).op χ).comp ((underlying i).baseChange S) =
      ((underlying i).baseChange S).comp ((repFam X).op χ) := by
  let F : Family ρ X.obj Y.obj := ⟨fun γ ↦ (underlying i).comp (X.obj.ρ γ),
    fun x l ↦ good_generated ρ X.property x (l.comp (underlying i))⟩
  have h := Family.op_comp χ (repFam X) (Family.const (underlying i)) F (fun _ ↦ rfl)
  have h' := Family.op_comp χ (Family.const (underlying i)) (repFam Y) F
    (fun γ ↦ LinearMap.ext (equivariant i γ))
  simpa only [Family.op_const] using h'.symm.trans h

private lemma tensor_eq (X Y : GeneratedCategory k Γ r ρ) :
    let d := (AlgebraTensorModule.distribBaseChange k S X.obj Y.obj).symm.toLinearMap
    ((repFam (X ⊗ Y)).op χ).comp d =
      d.comp (TensorProduct.map ((repFam X).op χ) ((repFam Y).op χ)) := by
  let b := Module.finBasis k X.obj
  let c := Module.finBasis k Y.obj
  apply ((b.baseChange S).tensorProduct (c.baseChange S)).ext
  rintro ⟨i, j⟩
  simp only [Module.Basis.tensorProduct_apply, Module.Basis.baseChange_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, AlgebraTensorModule.distribBaseChange_symm_tmul, TensorProduct.map_tmul,
    one_mul]
  exact Family.op_tensor_one χ X Y (b i) (c j)

private noncomputable def fromChar (f : k →+* S) (χ : letI := f.toAlgebra; Reg ρ →ₐ[k] S) :
    letI := f.toAlgebra; TensorAutomorphisms k Γ r ρ S := by
  letI := f.toAlgebra
  let e (X : GeneratedCategory k Γ r ρ) :
      (scalarFibre k Γ r ρ S).obj X ≅ (scalarFibre k Γ r ρ S).obj X :=
    (component χ X).toModuleIso
  refine .of (LaxMonoidalFunctor.isoOfComponents e ?_ ?_ ?_)
  · intro X Y i
    apply ModuleCat.hom_ext
    exact comp_natural χ i.hom
  · have h : repFam (𝟙_ (GeneratedCategory k Γ r ρ)) = Family.const LinearMap.id := rfl
    have he : (e (𝟙_ _)).hom = 𝟙 _ := by
      apply ModuleCat.hom_ext
      change (repFam _).op χ = LinearMap.id
      rw [h, Family.op_const, LinearMap.baseChange_id]
    rw [he]
    exact Category.comp_id _
  · intro X Y
    have hμ : Functor.LaxMonoidal.μ (scalarFibre k Γ r ρ S) X Y =
        Functor.LaxMonoidal.μ (ModuleCat.extendScalars (algebraMap k S))
          ((fibre k Γ r ρ).obj X) ((fibre k Γ r ρ).obj Y) := by
      rw [Functor.LaxMonoidal.comp_μ (fibre k Γ r ρ) (ModuleCat.extendScalars (algebraMap k S)),
        fibre_mu, CategoryTheory.Functor.map_id, Category.comp_id]
    change Functor.LaxMonoidal.μ (scalarFibre k Γ r ρ S) X Y ≫ _ =
      _ ≫ Functor.LaxMonoidal.μ (scalarFibre k Γ r ρ S) X Y
    rw [hμ]
    apply ModuleCat.hom_ext
    exact tensor_eq χ X Y

end Specialization

omit [Algebra k S] in
private lemma reconstruct (f : k →+* S) (g : Matrix.GeneralLinearGroup (Fin r) S) :
    letI := f.toAlgebra
    IsMonodromyPoint k Γ r ρ S g → ∃ η, generatorMatrix k Γ r ρ S η = g := by
  let := f.toAlgebra
  intro hg
  obtain ⟨χ, hχ⟩ := (point_iff_character ρ g).mp hg
  let η := fromChar f χ
  refine ⟨η, Matrix.GeneralLinearGroup.ext fun i j ↦ ?_⟩
  obtain ⟨X, l, x, hX, hv⟩ := gen_entry η i j
  have he : value η X l x = χ ((repFam X).c l x) := (repFam X).eval_op χ x l
  let p : MvPolynomial (GLVariables r) k := MvPolynomial.X (.inl (i, j))
  have hc : (repFam X).c l x = (restrictPolynomial ρ).rangeRestrict p := by
    apply Subtype.ext
    funext γ
    change l (X.obj.ρ γ x) = restrictPolynomial ρ p γ
    rw [restrictPolynomial_apply, hX]
    simp [p, glCoordinates]
  refine hv.symm.trans (he.trans ?_)
  rw [hc]
  have h := DFunLike.congr_fun hχ p
  simpa [p, glCoordinates] using h

private lemma from_point (g : Matrix.GeneralLinearGroup (Fin r) S) :
    IsMonodromyPoint k Γ r ρ S g → ∃ η, generatorMatrix k Γ r ρ S η = g := by
  have h : (algebraMap k S).toAlgebra = ‹Algebra k S› := Algebra.algebra_ext _ _ fun _ ↦ rfl
  let P (a : Algebra k S) : Prop :=
    letI := a
    IsMonodromyPoint k Γ r ρ S g → ∃ η, generatorMatrix k Γ r ρ S η = g
  exact Eq.mp (congrArg P h) (reconstruct (ρ := ρ) (algebraMap k S) g)

end Reconstruction

/-- Generator evaluation identifies actual tensor automorphisms with the
coefficient-algebra points of the actual image closure inside GL_r. -/
public theorem tensorAutomorphism_generator_image
    (k : Type u) [Field k] (Γ : Type v) [Group Γ] (r : ℕ)
    (ρ : Γ →* Matrix.GeneralLinearGroup (Fin r) k)
    (S : Type u) [CommRing S] [Algebra k S] :
    Function.Injective (generatorMatrix k Γ r ρ S) ∧
      ∀ g : Matrix.GeneralLinearGroup (Fin r) S,
        (∃ η : TensorAutomorphisms k Γ r ρ S, generatorMatrix k Γ r ρ S η = g) ↔
          IsMonodromyPoint k Γ r ρ S g := by
  refine ⟨matrix_inj, fun g ↦ ⟨?_, from_point g⟩⟩
  rintro ⟨η, rfl⟩
  exact gen_point η

end WantedExt.CategoryTheory.TensorGeneratedMonodromy
