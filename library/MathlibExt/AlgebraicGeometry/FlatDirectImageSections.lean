/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import MathlibExt.AlgebraicGeometry.GenusZeroLineBundleSections
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import MathlibExt.RingTheory.Flat.GeometricFibreExactness

/-!
# Direct images under flat morphisms, tested on geometric fibres

Let `π : C ⟶ T` be a flat, separated and quasi-compact morphism of schemes and `V` an affine open of
`T` with Noetherian coordinate ring. Three statements about sections over `π⁻¹V` follow from the
same statements on the fibres of `π` at the geometric points of `V`. No finiteness of cohomology is
assumed, and `π` need not be proper.

## Main results

All in the namespace `MathlibExt.AlgebraicGeometry.FlatDirectImage`.

* `bijective_app`: if the geometric fibres have only constant global functions, then the functions
  on `π⁻¹V` are the functions on `V`
* `exists_sub_eq_of_cocycle`: if moreover the first cohomology of their structure sheaf vanishes,
  then Čech 1-cocycles of the structure sheaf on finite affine covers of `π⁻¹V` are coboundaries
* `bijective_sum_smul`: global sections of a sheaf of modules which contain a frame near each point
  of `π⁻¹V` and restrict to a basis on the geometric fibres form a basis over `V`
-/

@[expose] public section

open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TensorProduct
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

namespace MathlibExt.AlgebraicGeometry.FlatDirectImage

section BaseChange

variable {A : Type u} [CommRing A]

private theorem flat_pi {ι : Type*} [Finite ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module A (M i)] [∀ i, Module.Flat A (M i)] : Module.Flat A (∀ i, M i) := by
  classical
  cases nonempty_fintype ι
  exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype A ι M).symm

variable {Ω : Type u} [CommRing Ω] [Algebra A Ω]
variable {M₀ M₁ M₂ : Type u} [AddCommGroup M₀] [Module A M₀] [AddCommGroup M₁] [Module A M₁]
  [AddCommGroup M₂] [Module A M₂]
variable {N₀ N₁ N₂ : Type u} [AddCommGroup N₀] [Module A N₀] [Module Ω N₀] [IsScalarTower A Ω N₀]
  [AddCommGroup N₁] [Module A N₁] [Module Ω N₁] [IsScalarTower A Ω N₁]
  [AddCommGroup N₂] [Module A N₂] [Module Ω N₂] [IsScalarTower A Ω N₂]

private theorem equiv_lTensor {β₀ : M₀ →ₗ[A] N₀} {β₁ : M₁ →ₗ[A] N₁} (h₀ : IsBaseChange Ω β₀)
    (h₁ : IsBaseChange Ω β₁) (d : M₀ →ₗ[A] M₁) (D : N₀ →ₗ[Ω] N₁)
    (hD : ∀ m, D (β₀ m) = β₁ (d m)) (x : Ω ⊗[A] M₀) :
    h₁.equiv (d.lTensor Ω x) = D (h₀.equiv x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rw [LinearMap.lTensor_tmul, h₁.equiv_tmul, h₀.equiv_tmul, _root_.map_smul, hD]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem lTensor_injective_of_isBaseChange {β₀ : M₀ →ₗ[A] N₀} {β₁ : M₁ →ₗ[A] N₁}
    (h₀ : IsBaseChange Ω β₀) (h₁ : IsBaseChange Ω β₁) (d : M₀ →ₗ[A] M₁) (D : N₀ →ₗ[Ω] N₁)
    (hD : ∀ m, D (β₀ m) = β₁ (d m)) (h : Function.Injective D) :
    Function.Injective (d.lTensor Ω) := by
  intro x y hxy
  apply h₀.equiv.injective
  apply h
  rw [← equiv_lTensor h₀ h₁ d D hD, ← equiv_lTensor h₀ h₁ d D hD, hxy]

private theorem lTensor_exact_of_isBaseChange {β₀ : M₀ →ₗ[A] N₀} {β₁ : M₁ →ₗ[A] N₁}
    {β₂ : M₂ →ₗ[A] N₂}
    (h₀ : IsBaseChange Ω β₀) (h₁ : IsBaseChange Ω β₁) (h₂ : IsBaseChange Ω β₂)
    (d₀ : M₀ →ₗ[A] M₁) (D₀ : N₀ →ₗ[Ω] N₁) (hD₀ : ∀ m, D₀ (β₀ m) = β₁ (d₀ m))
    (d₁ : M₁ →ₗ[A] M₂) (D₁ : N₁ →ₗ[Ω] N₂) (hD₁ : ∀ m, D₁ (β₁ m) = β₂ (d₁ m))
    (h : Function.Exact D₀ D₁) : Function.Exact (d₀.lTensor Ω) (d₁.lTensor Ω) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (h (h₁.equiv x)).1 (by
      rw [← equiv_lTensor h₁ h₂ d₁ D₁ hD₁, hx, map_zero])
    refine ⟨h₀.equiv.symm y, h₁.equiv.injective ?_⟩
    rw [equiv_lTensor h₀ h₁ d₀ D₀ hD₀, LinearEquiv.apply_symm_apply, hy]
  · rintro ⟨y, rfl⟩
    apply h₂.equiv.injective
    rw [equiv_lTensor h₁ h₂ d₁ D₁ hD₁, equiv_lTensor h₀ h₁ d₀ D₀ hD₀, map_zero]
    exact (h _).2 ⟨_, rfl⟩

end BaseChange

section Complex

variable {Y : Scheme.{u}} {R : Type u} [CommRing R] {O : Y.Opens} (σ : R →+* Γ(Y, O))

/-- functions on `U` as an algebra over `R` -/
private def Fg (_ : R →+* Γ(Y, O)) {U : Y.Opens} (_ : U ≤ O) : Type u := Γ(Y, U)

private noncomputable instance instCommRingFg {U : Y.Opens} (h : U ≤ O) : CommRing (Fg σ h) :=
  inferInstanceAs (CommRing Γ(Y, U))

private noncomputable instance instAlgebraFg {U : Y.Opens} (h : U ≤ O) : Algebra R (Fg σ h) :=
  ((resO h).comp σ).toAlgebra

variable {ι κ : Type} [Fintype κ] {W : ι → Y.Opens} (hW : ∀ a, W a ≤ O)

/-- the augmentation given by the coordinates of finitely many sections -/
private noncomputable def D₀ (x : κ → ∀ a, Γ(Y, W a)) : (κ → R) →ₗ[R] ∀ a, Fg σ (hW a) where
  toFun v a := (∑ i, resO (hW a) (σ (v i)) * x i a : Γ(Y, W a))
  map_add' v w := by
    funext a
    change (∑ i, resO (hW a) (σ (v i + w i)) * x i a : Γ(Y, W a)) =
      (∑ i, resO (hW a) (σ (v i)) * x i a : Γ(Y, W a)) +
        (∑ i, resO (hW a) (σ (w i)) * x i a : Γ(Y, W a))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, add_mul]
  map_smul' r v := by
    funext a
    change (∑ i, resO (hW a) (σ (r * v i)) * x i a : Γ(Y, W a)) =
      resO (hW a) (σ r) * (∑ i, resO (hW a) (σ (v i)) * x i a : Γ(Y, W a))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, mul_assoc]

/-- the twisted Čech differential in degree zero -/
private noncomputable def D₁ (g : ∀ a b, Γ(Y, W a ⊓ W b)) : (∀ a, Fg σ (hW a)) →ₗ[R]
    ∀ ab : ι × ι, Fg σ ((inf_le_left : W ab.1 ⊓ W ab.2 ≤ W ab.1).trans (hW ab.1)) where
  toFun f ab := (resO inf_le_right (show Γ(Y, W ab.2) from f ab.2) -
    g ab.1 ab.2 * resO inf_le_left (show Γ(Y, W ab.1) from f ab.1) : Γ(Y, W ab.1 ⊓ W ab.2))
  map_add' f f' := by
    funext ab
    change (resO inf_le_right ((show Γ(Y, W ab.2) from f ab.2) + (show Γ(Y, W ab.2) from f' ab.2)) -
      g ab.1 ab.2 * resO inf_le_left ((show Γ(Y, W ab.1) from f ab.1) +
        (show Γ(Y, W ab.1) from f' ab.1)) : Γ(Y, W ab.1 ⊓ W ab.2)) =
      (_ - _ : Γ(Y, W ab.1 ⊓ W ab.2)) + (_ - _ : Γ(Y, W ab.1 ⊓ W ab.2))
    rw [map_add, map_add]
    ring
  map_smul' r f := by
    funext ab
    change (resO inf_le_right (resO (hW ab.2) (σ r) * (show Γ(Y, W ab.2) from f ab.2)) -
      g ab.1 ab.2 * resO inf_le_left (resO (hW ab.1) (σ r) * (show Γ(Y, W ab.1) from f ab.1)) :
        Γ(Y, W ab.1 ⊓ W ab.2)) = resO (inf_le_left.trans (hW ab.1)) (σ r) *
          (_ - _ : Γ(Y, W ab.1 ⊓ W ab.2))
    rw [map_mul, map_mul, resO_resO, resO_resO]
    ring

/-- the Čech differential in degree one -/
private noncomputable def D₂ :
    (∀ ab : ι × ι, Fg σ ((inf_le_left : W ab.1 ⊓ W ab.2 ≤ W ab.1).trans (hW ab.1))) →ₗ[R]
      ∀ q : ι × ι × ι, Fg σ (((inf_le_left : (W q.1 ⊓ W q.2.1) ⊓ W q.2.2 ≤ W q.1 ⊓ W q.2.1).trans
        inf_le_left).trans (hW q.1)) where
  toFun c q :=
    (resO (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        (show Γ(Y, W q.2.1 ⊓ W q.2.2) from c q.2) -
      resO (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        (show Γ(Y, W q.1 ⊓ W q.2.2) from c (q.1, q.2.2)) +
      resO inf_le_left (show Γ(Y, W q.1 ⊓ W q.2.1) from c (q.1, q.2.1)) :
        Γ(Y, (W q.1 ⊓ W q.2.1) ⊓ W q.2.2))
  map_add' c c' := by
    funext q
    change (resO _ ((show Γ(Y, W q.2.1 ⊓ W q.2.2) from c q.2) +
        (show Γ(Y, W q.2.1 ⊓ W q.2.2) from c' q.2)) -
      resO _ ((show Γ(Y, W q.1 ⊓ W q.2.2) from c (q.1, q.2.2)) +
        (show Γ(Y, W q.1 ⊓ W q.2.2) from c' (q.1, q.2.2))) +
      resO _ ((show Γ(Y, W q.1 ⊓ W q.2.1) from c (q.1, q.2.1)) +
        (show Γ(Y, W q.1 ⊓ W q.2.1) from c' (q.1, q.2.1))) :
        Γ(Y, (W q.1 ⊓ W q.2.1) ⊓ W q.2.2)) = (_ : Γ(Y, (W q.1 ⊓ W q.2.1) ⊓ W q.2.2)) +
          (_ : Γ(Y, (W q.1 ⊓ W q.2.1) ⊓ W q.2.2))
    rw [map_add, map_add, map_add]
    ring
  map_smul' r c := by
    funext q
    change (resO _ (resO (inf_le_left.trans (hW q.2.1)) (σ r) *
        (show Γ(Y, W q.2.1 ⊓ W q.2.2) from c q.2)) -
      resO _ (resO (inf_le_left.trans (hW q.1)) (σ r) *
        (show Γ(Y, W q.1 ⊓ W q.2.2) from c (q.1, q.2.2))) +
      resO _ (resO (inf_le_left.trans (hW q.1)) (σ r) *
        (show Γ(Y, W q.1 ⊓ W q.2.1) from c (q.1, q.2.1))) : Γ(Y, (W q.1 ⊓ W q.2.1) ⊓ W q.2.2)) =
      resO ((inf_le_left.trans inf_le_left).trans (hW q.1)) (σ r) *
        (_ : Γ(Y, (W q.1 ⊓ W q.2.1) ⊓ W q.2.2))
    rw [map_mul, map_mul, map_mul, resO_resO, resO_resO, resO_resO]
    ring

/-- The meaning of exactness of the augmented complex in the first two degrees. -/
private theorem exact_iff {M : Y.Modules} {t : ι → Γ(M, ⊤)} (ht : ∀ a, IsFrameOn (t a) (W a))
    (hcov : O ≤ ⨆ a, W a) (s : κ → Γ(M, O)) (x : κ → ∀ a, Γ(Y, W a))
    (hx : ∀ i a, x i a • restr M le_top (t a) = restr M (hW a) (s i)) (g : ∀ a b, Γ(Y, W a ⊓ W b))
    (hg : ∀ a b, g a b • restr M (le_top : W a ⊓ W b ≤ ⊤) (t b) = restr M le_top (t a)) :
    (Function.Injective (D₀ σ hW x) ∧ Function.Exact (D₀ σ hW x) (D₁ σ hW g)) ↔
      Function.Bijective (fun v : κ → R => ∑ i, σ (v i) • s i) := by
  choose θ hθ using fun (m : Γ(M, O)) (a : ι) => (ht a).exists_smul_res_eq le_rfl (restr M (hW a) m)
  have hθ' : ∀ (m : Γ(M, O)) (a : ι), θ m a • restr M (le_top : W a ≤ ⊤) (t a) =
      restr M (hW a) m := hθ
  have huniq : ∀ (a : ι) (U : Y.Opens) (hU : U ≤ W a) (p q : Γ(Y, U)),
      p • restr M (le_top : U ≤ ⊤) (t a) = q • restr M le_top (t a) → p = q :=
    fun a _ hU _ _ h => (ht a).eq_of_smul_res_eq hU h
  have hθinj : Function.Injective θ := by
    intro m m' h
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩ W O (fun a => homOfLE (hW a))
      hcov m m' fun a => ?_
    exact (hθ' m a).symm.trans (by rw [h]; exact hθ' m' a)
  have hker : ∀ f : ∀ a, Γ(Y, W a), D₁ σ hW g f = 0 ↔ ∃ m, θ m = f := by
    intro f
    constructor
    · intro hf
      have hf' : ∀ a b, resO inf_le_right (f b) = g a b * resO inf_le_left (f a) := by
        intro a b
        exact sub_eq_zero.1 (congrFun hf (a, b))
      let w : ∀ a, Γ(M, W a) := fun a => f a • restr M le_top (t a)
      obtain ⟨m, hm, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩ W O
        (fun a => homOfLE (hW a)) hcov w (fun a b => by
          change restr M (inf_le_left : W a ⊓ W b ≤ W a) (w a) = restr M inf_le_right (w b)
          unfold w
          rw [restr_smul, restr_smul, restr_restr, restr_restr, hf', ← hg a b, smul_smul, mul_comm])
      exact ⟨m, funext fun a => huniq a _ le_rfl _ _ ((hθ' m a).trans (hm a))⟩
    · rintro ⟨m, rfl⟩
      funext ab
      obtain ⟨a, b⟩ := ab
      refine sub_eq_zero.2 ?_
      refine huniq b _ inf_le_right _ _ ?_
      have h1 := congrArg (restr M (inf_le_right : W a ⊓ W b ≤ W b)) (hθ' m b)
      have h2 := congrArg (restr M (inf_le_left : W a ⊓ W b ≤ W a)) (hθ' m a)
      rw [restr_smul, restr_restr, restr_restr] at h1 h2
      change resO inf_le_right (θ m b) • _ = (g a b * resO inf_le_left (θ m a)) • _
      rw [h1, mul_comm, mul_smul, hg, h2]
  have hD₀ : ∀ v, D₀ σ hW x v = θ (∑ i, σ (v i) • s i) := by
    intro v
    funext a
    refine huniq a _ le_rfl (∑ i, resO (hW a) (σ (v i)) * x i a) _ ?_
    rw [hθ', map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [restr_smul, mul_smul, hx]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro v w hvw
      apply h1
      rw [hD₀, hD₀]
      exact congrArg θ hvw
    · intro m
      obtain ⟨v, hv⟩ := (h2 (θ m)).1 ((hker _).2 ⟨m, rfl⟩)
      rw [hD₀] at hv
      exact ⟨v, hθinj hv⟩
  · rintro ⟨h1, h2⟩
    constructor
    · intro v w hvw
      rw [hD₀, hD₀] at hvw
      exact h1 (hθinj hvw)
    · intro f
      constructor
      · intro hf
        obtain ⟨m, hm⟩ := (hker f).1 hf
        obtain ⟨v, hv⟩ := h2 m
        refine ⟨v, ?_⟩
        rw [hD₀, ← hm]
        exact congrArg θ hv
      · rintro ⟨v, rfl⟩
        rw [hD₀]
        exact (hker _).2 ⟨_, rfl⟩

end Complex

section Zero

variable {Y : Scheme.{u}} {R : Type u} [CommRing R] {O : Y.Opens} (σ : R →+* Γ(Y, O))
variable {ι κ : Type} [Fintype κ] {W : ι → Y.Opens} (hW : ∀ a, W a ≤ O)

private theorem D₁_comp_D₀ {M : Y.Modules} {t : ι → Γ(M, ⊤)} (ht : ∀ a, IsFrameOn (t a) (W a))
    (s : κ → Γ(M, O)) (x : κ → ∀ a, Γ(Y, W a))
    (hx : ∀ i a, x i a • restr M le_top (t a) = restr M (hW a) (s i)) (g : ∀ a b, Γ(Y, W a ⊓ W b))
    (hg : ∀ a b, g a b • restr M (le_top : W a ⊓ W b ≤ ⊤) (t b) = restr M le_top (t a)) :
    D₁ σ hW g ∘ₗ D₀ σ hW x = 0 := by
  have key : ∀ (v : κ → R) (a : ι) (U : Y.Opens) (h : U ≤ W a),
      resO h (∑ i, resO (hW a) (σ (v i)) * x i a) • restr M (le_top : U ≤ ⊤) (t a) =
        restr M (h.trans (hW a)) (∑ i, σ (v i) • s i) := by
    intro v a U h
    rw [← restr_restr _ h (le_top : W a ≤ ⊤), ← restr_smul, Finset.sum_smul,
      ← restr_restr _ h (hW a), map_sum (restr M (hW a))]
    exact congrArg (restr M h) (Finset.sum_congr rfl fun i _ => by rw [mul_smul, hx, restr_smul])
  refine LinearMap.ext fun v => funext fun ab => ?_
  obtain ⟨a, b⟩ := ab
  change (resO inf_le_right (∑ i, resO (hW b) (σ (v i)) * x i b) -
    g a b * resO inf_le_left (∑ i, resO (hW a) (σ (v i)) * x i a) : Γ(Y, W a ⊓ W b)) = 0
  refine sub_eq_zero.2 ((ht b).eq_of_smul_res_eq inf_le_right ?_)
  change resO _ _ • restr M _ (t b) = (g a b * resO _ _) • restr M _ (t b)
  rw [key, mul_comm, mul_smul, hg, key]

private theorem D₂_comp_D₁ : D₂ σ hW ∘ₗ D₁ σ hW (fun _ _ => 1) = 0 := by
  refine LinearMap.ext fun f => ?_
  funext q
  change
    (resO _ (resO _ (show Γ(Y, W q.2.2) from f q.2.2) -
        1 * resO _ (show Γ(Y, W q.2.1) from f q.2.1)) -
      resO _ (resO _ (show Γ(Y, W q.2.2) from f q.2.2) - 1 * resO _ (show Γ(Y, W q.1) from f q.1)) +
      resO _ (resO _ (show Γ(Y, W q.2.1) from f q.2.1) - 1 * resO _ (show Γ(Y, W q.1) from f q.1)) :
        Γ(Y, (W q.1 ⊓ W q.2.1) ⊓ W q.2.2)) = 0
  rw [one_mul, one_mul, one_mul, map_sub, map_sub, map_sub, resO_resO, resO_resO, resO_resO,
    resO_resO, resO_resO, resO_resO]
  ring

end Zero

section Fibres

variable {C T : Scheme.{u}} (π : C ⟶ T) {V : T.Opens}

/-- the structure map of the functions on an open over `V` -/
private noncomputable def st {W : C.Opens} (e : W ≤ π ⁻¹ᵁ V) : Γ(T, V) →+* Γ(C, W) :=
  (π.appLE V W e).hom

/-- functions on `W` as an algebra over the functions on `V` -/
private noncomputable abbrev Fn {W : C.Opens} (e : W ≤ π ⁻¹ᵁ V) : Type u := Fg (π.app V).hom e

private theorem flat_Fn [Flat π] (hV : IsAffineOpen V) {W : C.Opens} (hW : IsAffineOpen W)
    (e : W ≤ π ⁻¹ᵁ V) : Module.Flat Γ(T, V) (Fn π e) := Flat.flat_appLE π hV hW e

private theorem isAffineOpen_inf [IsSeparated π] (hV : IsAffineOpen V) {W W' : C.Opens}
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (e : W ≤ π ⁻¹ᵁ V) (e' : W' ≤ π ⁻¹ᵁ V) :
    IsAffineOpen (W ⊓ W') := by
  have : IsAffine V := hV
  have h1 : (π ∣_ V) ≫ terminal.from V.toScheme = terminal.from (π ⁻¹ᵁ V).toScheme :=
    Subsingleton.elim _ _
  have : (π ⁻¹ᵁ V).toScheme.IsSeparated := ⟨by rw [← h1]; infer_instance⟩
  have key : ∀ O : C.Opens, O ≤ π ⁻¹ᵁ V → (π ⁻¹ᵁ V).ι ''ᵁ ((π ⁻¹ᵁ V).ι ⁻¹ᵁ O) = O := by
    intro O hO
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.2 hO
  have h2 : ∀ O : C.Opens, IsAffineOpen O → O ≤ π ⁻¹ᵁ V → IsAffineOpen ((π ⁻¹ᵁ V).ι ⁻¹ᵁ O) := by
    intro O hO hOV
    rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (π ⁻¹ᵁ V).ι, key O hOV]
    exact hO
  have h3 := ((h2 W hW e).inf (h2 W' hW' e')).image_of_isOpenImmersion (π ⁻¹ᵁ V).ι
  rw [← Scheme.Hom.preimage_inf, key _ (inf_le_left.trans e)] at h3
  exact h3

/-- the scalars as functions on an open -/
private noncomputable def scalar {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))
    (U : Y.Opens) : k →+* Γ(Y, U) :=
  (resO le_top).comp (globalScalarMap f)

section Point

variable {Ω : Type u} [Field Ω] [Algebra Γ(T, V) Ω]

/-- functions on an open of a scheme over a field, as an algebra -/
private noncomputable abbrev FF {Y : Scheme.{u}} (f : Y ⟶ Spec (.of Ω)) (U : Y.Opens) : Type u :=
  Fg (globalScalarMap f) (le_top : U ≤ ⊤)

private noncomputable instance instAlgebraFF {Y : Scheme.{u}} (f : Y ⟶ Spec (.of Ω)) (U : Y.Opens) :
    Algebra Γ(T, V) (FF f U) :=
  ((algebraMap Ω (FF f U)).comp (algebraMap Γ(T, V) Ω)).toAlgebra

private instance instIsScalarTowerFF {Y : Scheme.{u}} (f : Y ⟶ Spec (.of Ω)) (U : Y.Opens) :
    IsScalarTower Γ(T, V) Ω (FF f U) := .of_algebraMap_eq' rfl

variable (hV : IsAffineOpen V) (Ω)

/-- the point of `T` given by a ring map from the functions on `V` to a field -/
private noncomputable def pt : Spec (.of Ω) ⟶ T :=
  Spec.map (CommRingCat.ofHom (algebraMap Γ(T, V) Ω)) ≫ hV.fromSpec

private theorem pt_preimage : (⊤ : (Spec (.of Ω)).Opens) ≤ pt Ω hV ⁻¹ᵁ V := by
  intro x _
  change hV.fromSpec (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, V) Ω)) x) ∈ V
  have h := hV.range_fromSpec
  have h1 : hV.fromSpec (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, V) Ω)) x) ∈
    Set.range hV.fromSpec := ⟨_, rfl⟩
  rw [h] at h1
  exact h1

private theorem pt_appLE : (pt Ω hV).appLE V ⊤ (pt_preimage Ω hV) =
    CommRingCat.ofHom (algebraMap Γ(T, V) Ω) ≫ (Scheme.ΓSpecIso (.of Ω)).inv := by
  have e1 : (⊤ : (Spec Γ(T, V)).Opens) ≤ hV.fromSpec ⁻¹ᵁ V := by rw [hV.fromSpec_preimage_self]
  have h1 : hV.fromSpec.appLE V ⊤ e1 = (Scheme.ΓSpecIso Γ(T, V)).inv := by
    rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    exact (congrArg _ (((Spec Γ(T, V)).presheaf.map_id _).symm.trans
      (congrArg _ (Subsingleton.elim _ _))).symm).trans (Category.comp_id _)
  have h2 : (pt Ω hV).appLE V ⊤ (pt_preimage Ω hV) =
      hV.fromSpec.appLE V ⊤ e1 ≫
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, V) Ω))).appLE ⊤ ⊤ le_top :=
    (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
  rw [h2, h1]
  have h3 : (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, V) Ω))).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, V) Ω))).appTop := Scheme.Hom.appLE_eq_app _
  rw [h3]
  exact (Scheme.ΓSpecIso_inv_naturality _).symm

/-- the geometric fibre -/
private noncomputable abbrev fib : Scheme.{u} := pullback π (pt Ω hV)
private noncomputable abbrev toC : fib π Ω hV ⟶ C := pullback.fst π (pt Ω hV)
private noncomputable abbrev toΩ : fib π Ω hV ⟶ Spec (.of Ω) := pullback.snd π (pt Ω hV)

private theorem toC_mem (y : fib π Ω hV) : toC π Ω hV y ∈ π ⁻¹ᵁ V := by
  have h1 : (toC π Ω hV ≫ π) y = (toΩ π Ω hV ≫ pt Ω hV) y := by rw [pullback.condition]
  change (toC π Ω hV ≫ π) y ∈ V
  rw [h1]
  exact pt_preimage Ω hV (Set.mem_univ (toΩ π Ω hV y))

/-- functions pulled back to the fibre -/
private noncomputable def toFib (W : C.Opens) : Γ(C, W) →+* Γ(fib π Ω hV, toC π Ω hV ⁻¹ᵁ W) :=
  ((toC π Ω hV).app W).hom

private theorem resO_toFib {W W' : C.Opens} (h : W' ≤ W) (x : Γ(C, W)) :
    resO (fun _ hz => h hz : toC π Ω hV ⁻¹ᵁ W' ≤ toC π Ω hV ⁻¹ᵁ W) (toFib π Ω hV W x) =
      toFib π Ω hV W' (resO h x) :=
  (ConcreteCategory.congr_hom ((toC π Ω hV).naturality (homOfLE h).op) x).symm

private theorem scalar_eq (U : (fib π Ω hV).Opens) :
    CommRingCat.ofHom (scalar (toΩ π Ω hV) U) =
      (Scheme.ΓSpecIso (.of Ω)).inv ≫ (toΩ π Ω hV).appLE ⊤ U le_top := by
  ext a
  rfl

private theorem isPushout_st {W : C.Opens} (hW : IsAffineOpen W) (e : W ≤ π ⁻¹ᵁ V) :
    IsPushout (CommRingCat.ofHom (algebraMap Γ(T, V) Ω)) (π.appLE V W e)
      (CommRingCat.ofHom (scalar (toΩ π Ω hV) (toC π Ω hV ⁻¹ᵁ W)))
      ((toC π Ω hV).app W) := by
  have H : IsPullback (toC π Ω hV) (toΩ π Ω hV) π (pt Ω hV) := IsPullback.of_hasPullback _ _
  have hUY : toC π Ω hV ⁻¹ᵁ W = toC π Ω hV ⁻¹ᵁ W ⊓ toΩ π Ω hV ⁻¹ᵁ ⊤ := by simp
  have h1 := (isIso_pushoutSection_iff H (pt_preimage Ω hV) e hUY).1
    (isIso_pushoutSection_of_isAffineOpen H (pt_preimage Ω hV) e hUY hV (isAffineOpen_top _) hW)
  refine h1.flip.of_iso (Iso.refl _) (Scheme.ΓSpecIso (.of Ω)) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [pt_appLE]; simp
  · simp
  · rw [scalar_eq]; simp
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact Scheme.Hom.appLE_eq_app _

private theorem toFib_st {W : C.Opens} (hW : IsAffineOpen W) (e : W ≤ π ⁻¹ᵁ V) (a : Γ(T, V)) :
    toFib π Ω hV W (st π e a) = scalar (toΩ π Ω hV) _ (algebraMap Γ(T, V) Ω a) :=
  (ConcreteCategory.congr_hom (isPushout_st π Ω hV hW e).w a).symm

/-- restriction of functions to the fibre, as an algebra map -/
private noncomputable def bc {W : C.Opens} (hW : IsAffineOpen W) (e : W ≤ π ⁻¹ᵁ V) :
    Fn π e →ₐ[Γ(T, V)] FF (toΩ π Ω hV) (toC π Ω hV ⁻¹ᵁ W) :=
  { toFib π Ω hV W with commutes' := toFib_st π Ω hV hW e }

private theorem isBaseChange_bc {W : C.Opens} (hW : IsAffineOpen W) (e : W ≤ π ⁻¹ᵁ V) :
    IsBaseChange Ω (bc π Ω hV hW e).toLinearMap := by
  let _ : Algebra (Fn π e) (FF (toΩ π Ω hV) (toC π Ω hV ⁻¹ᵁ W)) := (toFib π Ω hV W).toAlgebra
  have : IsScalarTower Γ(T, V) (Fn π e) (FF (toΩ π Ω hV) (toC π Ω hV ⁻¹ᵁ W)) :=
    .of_algebraMap_eq fun a => (toFib_st π Ω hV hW e a).symm
  have h1 : Algebra.IsPushout Γ(T, V) Ω (Fn π e) (FF (toΩ π Ω hV) (toC π Ω hV ⁻¹ᵁ W)) :=
    CommRingCat.isPushout_iff_isPushout.1 (isPushout_st π Ω hV hW e)
  exact h1.out

end Point

end Fibres

section Exactness

variable {C T : Scheme.{u}} (π : C ⟶ T) {V : T.Opens} (hV : IsAffineOpen V)
variable {ι κ : Type} [Finite ι] [Fintype κ] {W : ι → C.Opens} (hW : ∀ a, W a ≤ π ⁻¹ᵁ V)

section Fibre

variable (Ω : Type u) [Field Ω] [Algebra Γ(T, V) Ω]

/-- the traces of the opens on the fibre -/
private noncomputable abbrev WΩ (W : ι → C.Opens) (a : ι) : (fib π Ω hV).Opens := toC π Ω hV ⁻¹ᵁ W a

/-- the augmentation on the fibre -/
private noncomputable abbrev D₀Ω (x : κ → ∀ a, Γ(C, W a)) :
    (κ → Ω) →ₗ[Ω] ∀ a, FF (toΩ π Ω hV) (WΩ π hV Ω W a) :=
  D₀ (globalScalarMap (toΩ π Ω hV)) (W := WΩ π hV Ω W) (fun _ => le_top)
    (fun i a => toFib π Ω hV (W a) (x i a))

/-- the first differential on the fibre -/
private noncomputable abbrev D₁Ω (g : ∀ a b, Γ(C, W a ⊓ W b)) :
    (∀ a, FF (toΩ π Ω hV) (WΩ π hV Ω W a)) →ₗ[Ω]
      ∀ ab : ι × ι, FF (toΩ π Ω hV) (WΩ π hV Ω W ab.1 ⊓ WΩ π hV Ω W ab.2) :=
  D₁ (globalScalarMap (toΩ π Ω hV)) (W := WΩ π hV Ω W) (fun _ => le_top)
    (fun a b => toFib π Ω hV (W a ⊓ W b) (g a b))

variable (W) in
/-- the second differential on the fibre -/
private noncomputable abbrev D₂Ω :
    (∀ ab : ι × ι, FF (toΩ π Ω hV) (WΩ π hV Ω W ab.1 ⊓ WΩ π hV Ω W ab.2)) →ₗ[Ω]
      ∀ q : ι × ι × ι,
        FF (toΩ π Ω hV) ((WΩ π hV Ω W q.1 ⊓ WΩ π hV Ω W q.2.1) ⊓ WΩ π hV Ω W q.2.2) :=
  D₂ (globalScalarMap (toΩ π Ω hV)) (W := WΩ π hV Ω W) (fun _ => le_top)

variable [IsSeparated π] (hWaff : ∀ a, IsAffineOpen (W a))

omit [Finite ι] in
include hWaff hW hV in
private theorem aff₂ (a b : ι) : IsAffineOpen (W a ⊓ W b) :=
  isAffineOpen_inf π hV (hWaff a) (hWaff b) (hW a) (hW b)

omit [Finite ι] in
include hWaff hW hV in
private theorem aff₃ (a b c : ι) : IsAffineOpen ((W a ⊓ W b) ⊓ W c) :=
  isAffineOpen_inf π hV (aff₂ π hV hW hWaff a b) (hWaff c) (inf_le_left.trans (hW a)) (hW c)

omit [Fintype κ] in
private theorem bc₀ [Finite κ] : IsBaseChange Ω (LinearMap.pi fun i : κ =>
    Algebra.linearMap Γ(T, V) Ω ∘ₗ LinearMap.proj i) :=
  IsBaseChange.pi (fun _ : κ => Algebra.linearMap Γ(T, V) Ω) fun _ => IsBaseChange.linearMap _ _

omit [IsSeparated π] in
private theorem bc₁ : IsBaseChange Ω (LinearMap.pi fun a : ι =>
    (bc π Ω hV (hWaff a) (hW a)).toLinearMap ∘ₗ LinearMap.proj a) :=
  IsBaseChange.pi (fun a : ι => (bc π Ω hV (hWaff a) (hW a)).toLinearMap) fun a =>
    isBaseChange_bc π Ω hV (hWaff a) (hW a)

private theorem bc₂ : IsBaseChange Ω (LinearMap.pi fun ab : ι × ι =>
    (bc π Ω hV (aff₂ π hV hW hWaff ab.1 ab.2) (inf_le_left.trans (hW ab.1))).toLinearMap ∘ₗ
      LinearMap.proj ab) :=
  IsBaseChange.pi (fun ab : ι × ι =>
    (bc π Ω hV (aff₂ π hV hW hWaff ab.1 ab.2) (inf_le_left.trans (hW ab.1))).toLinearMap) fun ab =>
      isBaseChange_bc π Ω hV (aff₂ π hV hW hWaff ab.1 ab.2) (inf_le_left.trans (hW ab.1))

private theorem bc₃ : IsBaseChange Ω (LinearMap.pi fun q : ι × ι × ι =>
    (bc π Ω hV (aff₃ π hV hW hWaff q.1 q.2.1 q.2.2)
      ((inf_le_left.trans inf_le_left).trans (hW q.1))).toLinearMap ∘ₗ LinearMap.proj q) :=
  IsBaseChange.pi (fun q : ι × ι × ι =>
    (bc π Ω hV (aff₃ π hV hW hWaff q.1 q.2.1 q.2.2)
      ((inf_le_left.trans inf_le_left).trans (hW q.1))).toLinearMap) fun q =>
        isBaseChange_bc π Ω hV (aff₃ π hV hW hWaff q.1 q.2.1 q.2.2)
          ((inf_le_left.trans inf_le_left).trans (hW q.1))

omit [Finite ι] [IsSeparated π] in
private theorem fibre₀ (x : κ → ∀ a, Γ(C, W a)) (v : κ → Γ(T, V)) :
    D₀Ω π hV Ω x (LinearMap.pi (fun i : κ =>
      Algebra.linearMap Γ(T, V) Ω ∘ₗ LinearMap.proj i) v) =
    LinearMap.pi (fun a : ι => (bc π Ω hV (hWaff a) (hW a)).toLinearMap ∘ₗ LinearMap.proj a)
      (D₀ (π.app V).hom hW x v) := by
  funext a
  change (∑ i, resO _ (globalScalarMap (toΩ π Ω hV) (algebraMap Γ(T, V) Ω (v i))) *
    toFib π Ω hV (W a) (x i a) : Γ(fib π Ω hV, toC π Ω hV ⁻¹ᵁ W a)) =
      toFib π Ω hV (W a) (∑ i, st π (hW a) (v i) * x i a)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, toFib_st π Ω hV (hWaff a) (hW a)]
  rfl

omit [Finite ι] in
private theorem fibre₁ (g : ∀ a b, Γ(C, W a ⊓ W b)) (f : ∀ a, Fn π (hW a)) :
    D₁Ω π hV Ω g (LinearMap.pi (fun a : ι =>
      (bc π Ω hV (hWaff a) (hW a)).toLinearMap ∘ₗ LinearMap.proj a) f) =
    LinearMap.pi (fun ab : ι × ι =>
      (bc π Ω hV (aff₂ π hV hW hWaff ab.1 ab.2) (inf_le_left.trans (hW ab.1))).toLinearMap ∘ₗ
        LinearMap.proj ab) (D₁ (π.app V).hom hW g f) := by
  funext ab
  change (resO _ (toFib π Ω hV _ (show Γ(C, W ab.2) from f ab.2)) - toFib π Ω hV _ (g ab.1 ab.2) *
    resO _ (toFib π Ω hV _ (show Γ(C, W ab.1) from f ab.1)) :
      Γ(fib π Ω hV, toC π Ω hV ⁻¹ᵁ (W ab.1 ⊓ W ab.2))) =
    toFib π Ω hV _ (resO _ (show Γ(C, W ab.2) from f ab.2) - g ab.1 ab.2 *
      resO _ (show Γ(C, W ab.1) from f ab.1))
  rw [map_sub, map_mul, ← resO_toFib, ← resO_toFib]

omit [Finite ι] in
private theorem fibre₂ (c : ∀ ab : ι × ι, Fn π
    ((inf_le_left : W ab.1 ⊓ W ab.2 ≤ W ab.1).trans (hW ab.1))) :
    D₂Ω π hV W Ω (LinearMap.pi (fun ab : ι × ι =>
      (bc π Ω hV (aff₂ π hV hW hWaff ab.1 ab.2) (inf_le_left.trans (hW ab.1))).toLinearMap ∘ₗ
        LinearMap.proj ab) c) =
    LinearMap.pi (fun q : ι × ι × ι =>
      (bc π Ω hV (aff₃ π hV hW hWaff q.1 q.2.1 q.2.2)
        ((inf_le_left.trans inf_le_left).trans (hW q.1))).toLinearMap ∘ₗ LinearMap.proj q)
          (D₂ (π.app V).hom hW c) := by
  funext q
  change (resO _ (toFib π Ω hV _ (show Γ(C, W q.2.1 ⊓ W q.2.2) from c q.2)) -
      resO _ (toFib π Ω hV _ (show Γ(C, W q.1 ⊓ W q.2.2) from c (q.1, q.2.2))) +
      resO _ (toFib π Ω hV _ (show Γ(C, W q.1 ⊓ W q.2.1) from c (q.1, q.2.1))) :
        Γ(fib π Ω hV, toC π Ω hV ⁻¹ᵁ ((W q.1 ⊓ W q.2.1) ⊓ W q.2.2))) =
    toFib π Ω hV _ (resO _ (show Γ(C, W q.2.1 ⊓ W q.2.2) from c q.2) -
      resO _ (show Γ(C, W q.1 ⊓ W q.2.2) from c (q.1, q.2.2)) +
      resO _ (show Γ(C, W q.1 ⊓ W q.2.1) from c (q.1, q.2.1)))
  rw [map_add, map_sub, ← resO_toFib, ← resO_toFib, ← resO_toFib]

end Fibre

variable [IsSeparated π] [Flat π] (hWaff : ∀ a, IsAffineOpen (W a)) [IsNoetherianRing Γ(T, V)]

include hWaff in
/-- Exactness of the relative complex in the first two degrees, tested on geometric fibres. -/
private theorem rel_exact₂ (x : κ → ∀ a, Γ(C, W a)) (g : ∀ a b, Γ(C, W a ⊓ W b))
    (hzero : D₁ (π.app V).hom hW g ∘ₗ D₀ (π.app V).hom hW x = 0)
    (hfib : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra Γ(T, V) Ω],
      Function.Injective (D₀Ω π hV Ω x) ∧ Function.Exact (D₀Ω π hV Ω x) (D₁Ω π hV Ω g)) :
    Function.Injective (D₀ (π.app V).hom hW x) ∧
      Function.Exact (D₀ (π.app V).hom hW x) (D₁ (π.app V).hom hW g) := by
  have : ∀ a, Module.Flat Γ(T, V) (Fn π (hW a)) := fun a => flat_Fn π hV (hWaff a) (hW a)
  have : ∀ ab : ι × ι, Module.Flat Γ(T, V)
      (Fn π ((inf_le_left : W ab.1 ⊓ W ab.2 ≤ W ab.1).trans (hW ab.1))) := fun ab =>
    flat_Fn π hV (aff₂ π hV hW hWaff ab.1 ab.2) _
  have : Module.Flat Γ(T, V) (∀ a, Fn π (hW a)) := flat_pi _
  have : Module.Flat Γ(T, V) (∀ ab : ι × ι,
      Fn π ((inf_le_left : W ab.1 ⊓ W ab.2 ≤ W ab.1).trans (hW ab.1))) := flat_pi _
  have : Module.Flat Γ(T, V) (κ → Γ(T, V)) := flat_pi _
  refine Module.Flat.injective_and_exact_of_isAlgClosed (D₀ (π.app V).hom hW x)
    (D₁ (π.app V).hom hW g) hzero fun Ω _ _ _ => ?_
  obtain ⟨h1, h2⟩ := hfib Ω
  have b₀ := bc₀ (T := T) (V := V) (κ := κ) Ω
  have b₁ := bc₁ π hV hW Ω hWaff
  have b₂ := bc₂ π hV hW Ω hWaff
  exact ⟨lTensor_injective_of_isBaseChange b₀ b₁ _ _ (fibre₀ π hV hW Ω hWaff x) h1,
    lTensor_exact_of_isBaseChange b₀ b₁ b₂ _ _ (fibre₀ π hV hW Ω hWaff x) _ _
      (fibre₁ π hV hW Ω hWaff g) h2⟩

include hWaff in
/-- Exactness of the relative complex in degree one, tested on geometric fibres. -/
private theorem rel_exact₃ (x : κ → ∀ a, Γ(C, W a)) (g : ∀ a b, Γ(C, W a ⊓ W b))
    (hzero : D₁ (π.app V).hom hW g ∘ₗ D₀ (π.app V).hom hW x = 0)
    (hzero' : D₂ (π.app V).hom hW ∘ₗ D₁ (π.app V).hom hW g = 0)
    (hfib : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra Γ(T, V) Ω],
      Function.Injective (D₀Ω π hV Ω x) ∧ Function.Exact (D₀Ω π hV Ω x) (D₁Ω π hV Ω g) ∧
        Function.Exact (D₁Ω π hV Ω g) (D₂Ω π hV W Ω)) :
    Function.Exact (D₁ (π.app V).hom hW g) (D₂ (π.app V).hom hW) := by
  have : ∀ a, Module.Flat Γ(T, V) (Fn π (hW a)) := fun a => flat_Fn π hV (hWaff a) (hW a)
  have : ∀ ab : ι × ι, Module.Flat Γ(T, V)
      (Fn π ((inf_le_left : W ab.1 ⊓ W ab.2 ≤ W ab.1).trans (hW ab.1))) := fun ab =>
    flat_Fn π hV (aff₂ π hV hW hWaff ab.1 ab.2) _
  have : ∀ q : ι × ι × ι, Module.Flat Γ(T, V)
      (Fn π (((inf_le_left : (W q.1 ⊓ W q.2.1) ⊓ W q.2.2 ≤ W q.1 ⊓ W q.2.1).trans
        inf_le_left).trans (hW q.1))) := fun q =>
    flat_Fn π hV (aff₃ π hV hW hWaff q.1 q.2.1 q.2.2) _
  have : Module.Flat Γ(T, V) (∀ a, Fn π (hW a)) := flat_pi _
  have : Module.Flat Γ(T, V) (∀ ab : ι × ι,
      Fn π ((inf_le_left : W ab.1 ⊓ W ab.2 ≤ W ab.1).trans (hW ab.1))) := flat_pi _
  have : Module.Flat Γ(T, V) (∀ q : ι × ι × ι,
      Fn π (((inf_le_left : (W q.1 ⊓ W q.2.1) ⊓ W q.2.2 ≤ W q.1 ⊓ W q.2.1).trans
        inf_le_left).trans (hW q.1))) := flat_pi _
  have : Module.Flat Γ(T, V) (κ → Γ(T, V)) := flat_pi _
  refine Module.Flat.exact_of_isAlgClosed (D₀ (π.app V).hom hW x) (D₁ (π.app V).hom hW g)
    (D₂ (π.app V).hom hW) hzero hzero' fun Ω _ _ _ => ?_
  obtain ⟨h1, h2, h3⟩ := hfib Ω
  have b₀ := bc₀ (T := T) (V := V) (κ := κ) Ω
  have b₁ := bc₁ π hV hW Ω hWaff
  have b₂ := bc₂ π hV hW Ω hWaff
  have b₃ := bc₃ π hV hW Ω hWaff
  exact ⟨lTensor_injective_of_isBaseChange b₀ b₁ _ _ (fibre₀ π hV hW Ω hWaff x) h1,
    lTensor_exact_of_isBaseChange b₀ b₁ b₂ _ _ (fibre₀ π hV hW Ω hWaff x) _ _
      (fibre₁ π hV hW Ω hWaff g) h2,
    lTensor_exact_of_isBaseChange b₁ b₂ b₃ _ _ (fibre₁ π hV hW Ω hWaff g) _ _
      (fibre₂ π hV hW Ω hWaff) h3⟩

end Exactness

section StructureSheaf

variable {C T : Scheme.{u}} (π : C ⟶ T) {V : T.Opens} (hV : IsAffineOpen V)
variable {ι : Type} [Finite ι] {W : ι → C.Opens} (hW : ∀ a, W a ≤ π ⁻¹ᵁ V)

section Fib

variable (Ω : Type u) [Field Ω] [Algebra Γ(T, V) Ω]

omit [Finite ι] in
private theorem cover_fib (hcov : π ⁻¹ᵁ V ≤ ⨆ a, W a) :
    (⊤ : (fib π Ω hV).Opens) ≤ ⨆ a, WΩ π hV Ω W a := by
  intro y _
  obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (hcov (toC_mem π Ω hV y))
  exact Opens.mem_iSup.2 ⟨a, ha⟩

omit [Finite ι] in
private theorem D₁Ω_one : D₁Ω π hV Ω (fun a b => (1 : Γ(C, W a ⊓ W b))) =
    D₁ (globalScalarMap (toΩ π Ω hV)) (W := WΩ π hV Ω W) (fun _ => le_top) (fun _ _ => 1) := by
  have h : (fun a b => toFib π Ω hV (W a ⊓ W b) (1 : Γ(C, W a ⊓ W b)) :
      ∀ a b, Γ(fib π Ω hV, WΩ π hV Ω W a ⊓ WΩ π hV Ω W b)) = fun _ _ => 1 :=
    funext fun a => funext fun b => map_one _
  exact congrArg (D₁ (globalScalarMap (toΩ π Ω hV)) (W := WΩ π hV Ω W) (fun _ => le_top)) h

omit [Finite ι] in
private theorem fibre_one_exact [HasConstantGlobalSections (toΩ π Ω hV)]
    (hcov : π ⁻¹ᵁ V ≤ ⨆ a, W a) :
    Function.Injective (D₀Ω π hV Ω (fun (_ : Unit) a => (1 : Γ(C, W a)))) ∧
      Function.Exact (D₀Ω π hV Ω (fun (_ : Unit) a => (1 : Γ(C, W a))))
        (D₁Ω π hV Ω (fun a b => (1 : Γ(C, W a ⊓ W b)))) := by
  rw [D₁Ω_one]
  refine (exact_iff (globalScalarMap (toΩ π Ω hV)) (fun _ => le_top)
    (M := structureModule (fib π Ω hV)) (t := fun _ => (1 : Γ(fib π Ω hV, ⊤)))
    (fun a => isFrameOn_one _) (cover_fib π hV Ω hcov) (fun _ => (1 : Γ(fib π Ω hV, ⊤))) _
    (fun _ a => by rw [map_one, one_smul]) _ (fun a b => one_smul _ _)).2 ?_
  have h1 := HasConstantGlobalSections.bijective (f := toΩ π Ω hV)
  have h2 : (fun v : Unit → Ω => ∑ i, globalScalarMap (toΩ π Ω hV) (v i) •
      (show Γ(structureModule (fib π Ω hV), ⊤) from (1 : Γ(fib π Ω hV, ⊤)))) =
      globalScalarMap (toΩ π Ω hV) ∘ (Equiv.funUnique Unit Ω) := by
    funext v
    rw [Fintype.sum_unique]
    exact mul_one (globalScalarMap (toΩ π Ω hV) (v ()))
  rw [h2]
  exact h1.comp (Equiv.bijective _)

private theorem fibre_two_exact (h : Subsingleton
    (cohomology (toΩ π Ω hV) (structureModule (fib π Ω hV)) 1))
    (hcov : π ⁻¹ᵁ V ≤ ⨆ a, W a) :
    Function.Exact (D₁Ω π hV Ω (fun a b => (1 : Γ(C, W a ⊓ W b)))) (D₂Ω π hV W Ω) := by
  rw [D₁Ω_one]
  intro c
  constructor
  · intro hc
    obtain ⟨t, ht⟩ := CoherentCurveLinearSeries.exists_sub_eq_of_cocycle (toΩ π Ω hV) h
      (WΩ π hV Ω W)
      (top_le_iff.1 (cover_fib π hV Ω hcov)) (fun a b => c (a, b))
        (fun a b e => congrFun hc (a, b, e))
    refine ⟨t, ?_⟩
    funext ab
    refine Eq.trans ?_ (ht ab.1 ab.2).symm
    exact congrArg (fun z : Γ(fib π Ω hV, WΩ π hV Ω W ab.1 ⊓ WΩ π hV Ω W ab.2) =>
      resO inf_le_right (show Γ(fib π Ω hV, WΩ π hV Ω W ab.2) from t ab.2) - z) (one_mul _)
  · rintro ⟨t, rfl⟩
    exact LinearMap.congr_fun (D₂_comp_D₁ _ _) t

end Fib

variable [IsSeparated π] [Flat π] [IsNoetherianRing Γ(T, V)] (hWaff : ∀ a, IsAffineOpen (W a))
  (hcov : π ⁻¹ᵁ V ≤ ⨆ a, W a)

omit [Finite ι] [IsSeparated π] [Flat π] [IsNoetherianRing Γ(T, V)] in
private theorem zero₁ : D₁ (π.app V).hom hW (fun _ _ => 1) ∘ₗ
    D₀ (π.app V).hom hW (fun (_ : Unit) _ => 1) = 0 :=
  D₁_comp_D₀ (π.app V).hom hW (M := structureModule C) (t := fun _ => (1 : Γ(C, ⊤)))
    (fun a => isFrameOn_one _) (fun _ => (1 : Γ(C, π ⁻¹ᵁ V))) _
    (fun _ a => by
      rw [one_smul]
      exact (map_one (resO le_top)).trans (map_one (resO (hW a))).symm) _ (fun a b => one_smul _ _)

include hW hWaff hcov in
private theorem bijective_app_of_cover
    (hfib : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra Γ(T, V) Ω],
      HasConstantGlobalSections (toΩ π Ω hV)) : Function.Bijective (π.app V) := by
  have h1 := rel_exact₂ π hV hW hWaff (fun (_ : Unit) a => (1 : Γ(C, W a))) (fun a b => 1)
    (zero₁ π hW) (fun Ω _ _ _ => by
      have := hfib Ω
      exact fibre_one_exact π hV Ω hcov)
  have h2 := (exact_iff (π.app V).hom hW (M := structureModule C) (t := fun _ => (1 : Γ(C, ⊤)))
    (fun a => isFrameOn_one _) hcov (fun _ => (1 : Γ(C, π ⁻¹ᵁ V))) _
    (fun _ a => by
      rw [one_smul]
      exact (map_one (resO le_top)).trans (map_one (resO (hW a))).symm) _
        (fun a b => one_smul _ _)).1 h1
  have h3 : (fun v : Unit → Γ(T, V) => ∑ i, (π.app V).hom (v i) •
      (show Γ(structureModule C, π ⁻¹ᵁ V) from (1 : Γ(C, π ⁻¹ᵁ V)))) =
      π.app V ∘ (Equiv.funUnique Unit Γ(T, V)) := by
    funext v
    rw [Fintype.sum_unique]
    exact mul_one ((π.app V).hom (v ()))
  rw [h3] at h2
  exact (Function.Bijective.of_comp_iff _ (Equiv.bijective _)).1 h2

include hW hWaff hcov in
private theorem cech_rel (hfib : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra Γ(T, V) Ω],
    HasConstantGlobalSections (toΩ π Ω hV) ∧
      Subsingleton (cohomology (toΩ π Ω hV) (structureModule (fib π Ω hV)) 1))
    (c : ∀ a b, Γ(C, W a ⊓ W b))
    (hc : ∀ a b e, resO (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        (W a ⊓ W b) ⊓ W e ≤ W b ⊓ W e) (c b e) -
      resO (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        (W a ⊓ W b) ⊓ W e ≤ W a ⊓ W e) (c a e) + resO inf_le_left (c a b) = 0) :
    ∃ t : ∀ a, Γ(C, W a), ∀ a b, c a b =
      resO (inf_le_right : W a ⊓ W b ≤ W b) (t b) - resO (inf_le_left : W a ⊓ W b ≤ W a) (t a) := by
  have h1 := rel_exact₃ π hV hW hWaff (fun (_ : Unit) a => (1 : Γ(C, W a))) (fun a b => 1)
    (zero₁ π hW) (D₂_comp_D₁ _ _) (fun Ω _ _ _ => by
      obtain ⟨h1, h2⟩ := hfib Ω
      obtain ⟨h3, h4⟩ := fibre_one_exact π hV Ω hcov
      exact ⟨h3, h4, fibre_two_exact π hV Ω h2 hcov⟩)
  obtain ⟨t, ht⟩ := (h1 (fun ab => c ab.1 ab.2)).1 (funext fun q => hc q.1 q.2.1 q.2.2)
  refine ⟨t, fun a b => ?_⟩
  have h2 := congrFun ht (a, b)
  refine h2.symm.trans ?_
  exact congrArg (fun z : Γ(C, W a ⊓ W b) =>
      resO inf_le_right (show Γ(C, W b) from t b) - z) (one_mul _)

end StructureSheaf

section Module

variable {C T : Scheme.{u}} (π : C ⟶ T) {V : T.Opens} (hV : IsAffineOpen V)
variable {ι κ : Type} [Finite ι] [Fintype κ] {W : ι → C.Opens} (hW : ∀ a, W a ≤ π ⁻¹ᵁ V)

variable [IsSeparated π] [Flat π] [IsNoetherianRing Γ(T, V)] (hWaff : ∀ a, IsAffineOpen (W a))
  (hcov : π ⁻¹ᵁ V ≤ ⨆ a, W a)

include hV hW hWaff hcov in
private theorem basis_rel {L : C.Modules} {t : ι → Γ(L, ⊤)} (ht : ∀ a, IsFrameOn (t a) (W a))
    (z : κ → Γ(L, ⊤))
    (hfib : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra Γ(T, V) Ω],
      Function.Bijective (fun v : κ → Ω => ∑ i, globalScalarMap (toΩ π Ω hV) (v i) •
        (show Γ((Scheme.Modules.pullback (toC π Ω hV)).obj L, ⊤) from
          localPullback (toC π Ω hV) L ⊤ (z i)))) :
    Function.Bijective (fun v : κ → Γ(T, V) => ∑ i, (π.app V).hom (v i) •
      restr L (le_top : π ⁻¹ᵁ V ≤ ⊤) (z i)) := by
  choose x hx using fun (i : κ) (a : ι) => (ht a).exists_smul_res_eq le_rfl (restr L le_top (z i))
  have hx' : ∀ i a, x i a • restr L (le_top : W a ≤ ⊤) (t a) = restr L le_top (z i) := hx
  choose g hg using fun (a b : ι) => (ht b).exists_smul_res_eq (inf_le_right : W a ⊓ W b ≤ W b)
    (restr L le_top (t a))
  have hg' : ∀ a b, g a b • restr L (le_top : W a ⊓ W b ≤ ⊤) (t b) = restr L le_top (t a) := hg
  have hx'' : ∀ i a, x i a • restr L (le_top : W a ≤ ⊤) (t a) =
      restr L (hW a) (restr L (le_top : π ⁻¹ᵁ V ≤ ⊤) (z i)) := by
    intro i a
    rw [restr_restr]; exact hx' i a
  refine (exact_iff (π.app V).hom hW ht hcov _ x hx'' g hg').1 ?_
  refine rel_exact₂ π hV hW hWaff x g (D₁_comp_D₀ _ _ ht _ x hx'' g hg') fun Ω _ _ _ => ?_
  refine (exact_iff (globalScalarMap (toΩ π Ω hV)) (fun _ => le_top)
    (M := (Scheme.Modules.pullback (toC π Ω hV)).obj L)
    (t := fun a => localPullback (toC π Ω hV) L ⊤ (t a))
    (fun a => (ht a).pullbackGlobal (toC π Ω hV)) (cover_fib π hV Ω hcov)
    (fun i => localPullback (toC π Ω hV) L ⊤ (z i)) _ (fun i a => ?_) _ (fun a b => ?_)).2
    (hfib Ω)
  · exact smul_res_pullbackGlobal (toC π Ω hV) L (x i a) (t a) (z i) (hx' i a)
  · exact smul_res_pullbackGlobal (toC π Ω hV) L (g a b) (t b) (t a) (hg' a b)

end Module

section Main

variable {C T : Scheme.{u}} (π : C ⟶ T) [Flat π] [IsSeparated π] {V : T.Opens}
  (hV : IsAffineOpen V) [IsNoetherianRing Γ(T, V)]

include hV

/-- **Direct image of the structure sheaf.** Let `π : C ⟶ T` be a flat, separated and quasi-compact
morphism and `V` an affine open of `T` with Noetherian coordinate ring. If the fibre of `π` at every
geometric point of `V` has only constant global functions, then pulling back functions is a
bijection from the functions on `V` to the functions on `π⁻¹V`. -/
theorem bijective_app [QuasiCompact π]
    (hfib : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ T), (∀ x, p x ∈ V) →
      HasConstantGlobalSections (pullback.snd π p)) : Function.Bijective (π.app V) := by
  obtain ⟨n, W, -, hWaff, hW, hcov, -⟩ := exists_finite_affine_cover
    (S := fun _ : Unit => (show Γ(structureModule C, ⊤) from (1 : Γ(C, ⊤)))) (O := π ⁻¹ᵁ V)
    (fun y _ => ⟨(), (isFrameOn_one ⊤).le_frameLocus trivial⟩) (π.isCompact_preimage hV.isCompact)
  exact bijective_app_of_cover π hV hW hWaff hcov fun Ω _ _ _ =>
    hfib Ω (pt Ω hV) fun x => pt_preimage Ω hV (Set.mem_univ x)

/-- **Čech cocycles of the structure sheaf in a flat family.** Let `π : C ⟶ T` be a flat and
separated morphism, `V` an affine open of `T` with Noetherian coordinate ring and `W` a finite cover
of `π⁻¹V` by affine opens. If the fibre `Y` of `π` at every geometric point of `V` has only constant
global functions and `H¹(Y, 𝒪_Y) = 0`, then every Čech 1-cocycle `c` of functions on `W` is the
coboundary of a family `t` of functions: `c a b = t b - t a` on `W a ⊓ W b`. -/
theorem exists_sub_eq_of_cocycle {ι : Type} [Finite ι] {W : ι → C.Opens}
    (hW : ∀ a, W a ≤ π ⁻¹ᵁ V) (hWaff : ∀ a, IsAffineOpen (W a)) (hcov : π ⁻¹ᵁ V ≤ ⨆ a, W a)
    (hfib : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ T), (∀ x, p x ∈ V) →
      HasConstantGlobalSections (pullback.snd π p) ∧
        Subsingleton (cohomology (pullback.snd π p) (structureModule _) 1))
    (c : ∀ a b, Γ(C, W a ⊓ W b))
    (hc : ∀ a b e, resO (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        (W a ⊓ W b) ⊓ W e ≤ W b ⊓ W e) (c b e) -
      resO (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        (W a ⊓ W b) ⊓ W e ≤ W a ⊓ W e) (c a e) + resO inf_le_left (c a b) = 0) :
    ∃ t : ∀ a, Γ(C, W a), ∀ a b, c a b = resO (inf_le_right : W a ⊓ W b ≤ W b) (t b) -
      resO (inf_le_left : W a ⊓ W b ≤ W a) (t a) := by
  exact cech_rel π hV hW hWaff hcov (fun Ω _ _ _ =>
    hfib Ω (pt Ω hV) fun x => pt_preimage Ω hV (Set.mem_univ x)) c hc

/-- **Bases of a direct image, tested on geometric fibres.** Let `π : C ⟶ T` be a flat, separated
and quasi-compact morphism, `V` an affine open of `T` with Noetherian coordinate ring, `L` a sheaf
of modules on `C` and `z` a finite family of global sections of `L` of which one is a frame near
each point of `π⁻¹V`. If for every geometric point of `V` the pullbacks of the `z i` to the fibre
form a basis of the global sections there, then the restrictions of the `z i` form a basis of the
sections of `L` over `π⁻¹V`, as a module over the functions on `V`. -/
theorem bijective_sum_smul [QuasiCompact π] {L : C.Modules} {κ : Type} [Fintype κ]
    (z : κ → Γ(L, ⊤)) (hz : ∀ c ∈ π ⁻¹ᵁ V, ∃ i, c ∈ frameLocus (z i))
    (hfib : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ T), (∀ x, p x ∈ V) →
      Function.Bijective fun v : κ → Ω => ∑ i, globalScalarMap (pullback.snd π p) (v i) •
        (show Γ((Scheme.Modules.pullback (pullback.fst π p)).obj L, ⊤) from
          localPullback (pullback.fst π p) L ⊤ (z i))) :
    Function.Bijective fun v : κ → Γ(T, V) => ∑ i, (π.app V).hom (v i) •
      restr L (le_top : π ⁻¹ᵁ V ≤ ⊤) (z i) := by
  obtain ⟨n, W, l, hWaff, hW, hcov, hl⟩ := exists_finite_affine_cover hz
    (π.isCompact_preimage hV.isCompact)
  exact basis_rel π hV hW hWaff hcov (t := fun a => z (l a))
    (fun a => (isFrameOn_frameLocus _).mono (hl a)) z fun Ω _ _ _ =>
      hfib Ω (pt Ω hV) fun x => pt_preimage Ω hV (Set.mem_univ x)

end Main

end MathlibExt.AlgebraicGeometry.FlatDirectImage
