/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Algebra.Module.Projective

/-!
# Bounded word length in the automorphism group of an infinite-dimensional vector space

Let `V` be a vector space over a division ring `K` that is not finite-dimensional. For every generating
set `X` of the group `V ≃ₗ[K] V` of linear automorphisms, the word length with respect to `X` is
bounded: every automorphism is a product of at most `N` elements of `X ∪ X⁻¹` for some `N`
(the group has the Bergman property).

## Main declarations

* `LinearEquiv.exists_forall_wordLength_le_of_not_finite`
-/

@[expose] public noncomputable section

open Module Function

universe u v

namespace LinearEquiv.BoundedWordLength

universe w z

private structure LengthData (G : Type*) [Group G] where
  val : G → ℕ
  one : val 1 = 0
  mul : ∀ a b, val (a * b) ≤ val a + val b
  inv : ∀ a, val a⁻¹ = val a

namespace LengthData

variable {G H : Type*} [Group G] [Group H]

private def pull (L : LengthData H) (f : G →* H) : LengthData G where
  val a := L.val (f a)
  one := by simp [L.one]
  mul a b := by simpa only [map_mul] using L.mul (f a) (f b)
  inv a := by simpa only [map_inv] using L.inv (f a)

private lemma conjugate (L : LengthData G) (a b : G) :
    L.val (a * b * a⁻¹) ≤ 2 * L.val a + L.val b := by
  have h₁ := L.mul (a * b) a⁻¹
  have h₂ := L.mul a b
  rw [L.inv] at h₁
  omega

private lemma le_mul_right (L : LengthData G) (a b : G) :
    L.val a ≤ L.val (a * b) + L.val b := by
  have h := L.mul (a * b) b⁻¹
  simpa only [mul_inv_cancel_right, L.inv] using h

private lemma le_mul_left (L : LengthData G) (a b : G) :
    L.val b ≤ L.val (a * b) + L.val a := by
  have h := L.mul a⁻¹ (a * b)
  simpa only [inv_mul_cancel_left, L.inv, Nat.add_comm] using h

end LengthData

variable {K : Type u} [DivisionRing K]
variable {A : Type v} [AddCommGroup A] [Module K A]
variable {B : Type w} [AddCommGroup B] [Module K B]
variable {C : Type z} [AddCommGroup C] [Module K C]

private def transport (e : A ≃ₗ[K] B) : (A ≃ₗ[K] A) ≃* (B ≃ₗ[K] B) where
  toFun a := e.symm.trans (a.trans e)
  invFun b := e.trans (b.trans e.symm)
  left_inv a := by ext x; simp
  right_inv b := by ext x; simp
  map_mul' a b := by ext x; simp

@[simp] private lemma transport_apply (e : A ≃ₗ[K] B) (a : A ≃ₗ[K] A) (x : B) :
    transport e a x = e (a (e.symm x)) := rfl

private def first : (A ≃ₗ[K] A) →* ((A × B) ≃ₗ[K] (A × B)) where
  toFun a := a.prodCongr (LinearEquiv.refl K B)
  map_one' := by ext x <;> rfl
  map_mul' a b := by ext x <;> rfl

private def second : (B ≃ₗ[K] B) →* ((A × B) ≃ₗ[K] (A × B)) where
  toFun b := (LinearEquiv.refl K A).prodCongr b
  map_one' := by ext x <;> rfl
  map_mul' a b := by ext x <;> rfl

@[simp] private lemma first_apply (a : A ≃ₗ[K] A) (x : A × B) :
    first a x = (a x.1, x.2) := rfl

@[simp] private lemma second_apply (a : B ≃ₗ[K] B) (x : A × B) :
    second a x = (x.1, a x.2) := rfl

private def block (e : (A × B) ≃ₗ[K] C) : (A ≃ₗ[K] A) →* (C ≃ₗ[K] C) :=
  (transport e).toMonoidHom.comp first

@[simp] private lemma block_apply (e : (A × B) ≃ₗ[K] C) (a : A ≃ₗ[K] A) (x : C) :
    block e a x = e (a (e.symm x).1, (e.symm x).2) := rfl

private def diagonal {I : Type*} (a : I → (A ≃ₗ[K] A)) : (I →₀ A) ≃ₗ[K] (I →₀ A) := by
  classical
  exact (finsuppLequivDFinsupp K).trans
    ((DFinsupp.mapRange.linearEquiv a).trans (finsuppLequivDFinsupp K).symm)

@[simp] private lemma diagonal_apply {I : Type*} (a : I → (A ≃ₗ[K] A)) (x : I →₀ A) (i : I) :
    diagonal a x i = a i (x i) := rfl

private def coord {I : Type*} (i : I) : (A ≃ₗ[K] A) →* ((I →₀ A) ≃ₗ[K] (I →₀ A)) := by
  classical
  exact
    { toFun := fun a => diagonal (fun j => if j = i then a else 1)
      map_one' := by ext x j; simp
      map_mul' := by
        intro a b
        ext x j
        by_cases h : j = i <;> simp [h] }

@[simp] private lemma coord_apply_same {I : Type*} (i : I) (a : A ≃ₗ[K] A) (x : I →₀ A) :
    coord i a x i = a (x i) := by
  classical
  simp [coord]

@[simp] private lemma coord_apply_ne {I : Type*} {i j : I} (h : j ≠ i)
    (a : A ≃ₗ[K] A) (x : I →₀ A) : coord i a x j = x j := by
  classical
  simp [coord, h]

private lemma split_exists (h : Cardinal.aleph0 ≤ Module.rank K A) :
    Nonempty ((A × A) ≃ₗ[K] A) := by
  apply nonempty_linearEquiv_of_rank_eq
  simpa only [rank_prod'] using Cardinal.add_eq_self h

private lemma countable_sum_exists (h : Cardinal.aleph0 ≤ Module.rank K A) :
    Nonempty ((ℕ →₀ A) ≃ₗ[K] A) := by
  apply nonempty_linearEquiv_of_rank_eq
  simpa only [rank_finsupp, Cardinal.mk_nat, Cardinal.lift_aleph0,
    Cardinal.lift_id'] using Cardinal.aleph0_mul_eq h

private lemma integer_sum_exists (h : Cardinal.aleph0 ≤ Module.rank K A) :
    Nonempty ((ℤ →₀ A) ≃ₗ[K] A) := by
  apply nonempty_linearEquiv_of_rank_eq
  simpa only [rank_finsupp, Cardinal.mk_int, Cardinal.lift_aleph0,
    Cardinal.lift_id'] using Cardinal.aleph0_mul_eq h

private def LiftAt {I : Type*} (i : I) (a : A ≃ₗ[K] A)
    (g : (I →₀ A) ≃ₗ[K] (I →₀ A)) : Prop :=
  (∀ x, g (Finsupp.single i x) = Finsupp.single i (a x)) ∧
    (∀ x, g x i = a (x i))

private lemma diagonal_lift (a : ℕ → (A ≃ₗ[K] A)) (i : ℕ) :
    LiftAt i (a i) (diagonal a) := by
  constructor
  · intro x
    ext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  · intro x; rfl

private lemma bounded_lifts (L : LengthData ((ℕ →₀ A) ≃ₗ[K] (ℕ →₀ A))) :
    ∃ i m : ℕ, ∀ a : A ≃ₗ[K] A, ∃ g,
      L.val g ≤ m ∧ LiftAt i a g := by
  by_contra hn
  have h : ∀ i : ℕ, ∃ a : A ≃ₗ[K] A, ∀ g,
      L.val g ≤ i → ¬ LiftAt i a g := by
    intro i
    by_contra hi
    push Not at hi
    exact hn ⟨i, i, hi⟩
  choose a ha using h
  let g := diagonal a
  exact ha (L.val g) g le_rfl (diagonal_lift a (L.val g))

private lemma coord_eq_add {I : Type*} (i : I) (a : A ≃ₗ[K] A) (x : I →₀ A) :
    coord i a x = x + Finsupp.single i (a (x i) - x i) := by
  classical
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [coord_apply_ne h, h]

private lemma lift_conjugate {I : Type*} {i : I} {a : A ≃ₗ[K] A}
    {g : (I →₀ A) ≃ₗ[K] (I →₀ A)} (hg : LiftAt i a g) (t : A ≃ₗ[K] A) :
    g * coord i t * g⁻¹ = coord i (a * t * a⁻¹) := by
  suffices hh : g * coord i t = coord i (a * t * a⁻¹) * g by
    rw [hh, mul_inv_cancel_right]
  ext x j
  change g (coord i t x) j = coord i (a * t * a⁻¹) (g x) j
  rw [coord_eq_add, map_add, hg.1, coord_eq_add, hg.2]
  simp [map_sub]

@[simp] private lemma diagonal_symm_apply {I : Type*} (a : I → (A ≃ₗ[K] A))
    (x : I →₀ A) (i : I) : (diagonal a).symm x i = (a i).symm (x i) := rfl

private def shift : (ℤ →₀ A) ≃ₗ[K] (ℤ →₀ A) :=
  Finsupp.lcongr (Equiv.addRight (1 : ℤ)) (LinearEquiv.refl K A)

@[simp] private lemma shift_apply (x : ℤ →₀ A) (i : ℤ) :
    shift (K := K) x i = x (i - 1) := rfl

@[simp] private lemma shift_symm_apply (x : ℤ →₀ A) (i : ℤ) :
    (shift (K := K)).symm x i = x (i + 1) := rfl

private def step (a : A ≃ₗ[K] A) : (ℤ →₀ A) ≃ₗ[K] (ℤ →₀ A) :=
  diagonal (fun i => if 0 ≤ i then a else 1)

private lemma step_commutator (a : A ≃ₗ[K] A) :
    step a * shift * (step a)⁻¹ * shift⁻¹ = coord (0 : ℤ) a := by
  ext x i
  change (step a) (shift ((step a).symm (shift.symm x))) i = coord 0 a x i
  simp only [step, diagonal_apply, shift_apply, diagonal_symm_apply,
    show i - 1 + 1 = i by omega, shift_symm_apply]
  by_cases hi : i = 0
  · subst i
    simp only [le_refl, ite_true, coord_apply_same]
    rfl
  · rw [coord_apply_ne hi]
    by_cases h : 0 ≤ i
    · have hh : 0 ≤ i - 1 := by omega
      simp only [ite_eq_left h, ite_eq_left hh, LinearEquiv.apply_symm_apply]
    · have hh : ¬0 ≤ i - 1 := by omega
      simp only [ite_eq_right h, ite_eq_right hh]
      rfl

private lemma bounded_inner (L : LengthData ((ℕ →₀ A) ≃ₗ[K] (ℕ →₀ A)))
    (e : (ℤ →₀ A) ≃ₗ[K] A) :
    ∃ i N : ℕ, ∀ a : A ≃ₗ[K] A,
      L.val (coord i (transport e (coord (0 : ℤ) a))) ≤ N := by
  obtain ⟨i, m, hm⟩ := bounded_lifts L
  let t := coord i (transport e shift)
  refine ⟨i, 2 * m + 2 * L.val t, ?_⟩
  intro a
  obtain ⟨g, hg, hga⟩ := hm (transport e (step a))
  have heq : g * t * g⁻¹ * t⁻¹ = coord i (transport e (coord (0 : ℤ) a)) := by
    change g * coord i (transport e shift) * g⁻¹ *
      (coord i (transport e shift))⁻¹ = _
    rw [lift_conjugate hga]
    simp only [← map_inv, ← map_mul]
    rw [step_commutator]
  rw [← heq]
  have h₁ := L.conjugate g t
  have h₂ := L.mul (g * t * g⁻¹) t⁻¹
  rw [L.inv] at h₂
  omega

private def splitRetraction (f : A →ₗ[K] B) (p : B →ₗ[K] A)
    (hp : ∀ x, p (f x) = x) : (A × LinearMap.ker p) ≃ₗ[K] B :=
  { f.coprod (LinearMap.ker p).subtype with
    invFun := fun x => (p x, ⟨x - f (p x), by simp [hp]⟩)
    left_inv := by
      rintro ⟨x, y⟩
      apply Prod.ext
      · simp [hp]
      · apply Subtype.ext
        simp [hp]
    right_inv := by intro x; simp }

@[simp] private lemma splitRetraction_apply (f : A →ₗ[K] B) (p : B →ₗ[K] A)
    (hp : ∀ x, p (f x) = x) (x : A × LinearMap.ker p) :
    splitRetraction f p hp x = f x.1 + x.2 := rfl

private lemma splitRetraction_block (f : A →ₗ[K] B) (p : B →ₗ[K] A)
    (hp : ∀ x, p (f x) = x) (a : A ≃ₗ[K] A) (x : B) :
    block (splitRetraction f p hp) a x = x + f (a (p x) - p x) := by
  change f (a (p x)) + (x - f (p x)) = _
  simp only [map_sub]
  abel

private def lower (f : A →ₗ[K] B) : (A × B) ≃ₗ[K] (A × B) :=
  (LinearEquiv.refl K A).skewProd (LinearEquiv.refl K B) f

@[simp] private lemma lower_apply (f : A →ₗ[K] B) (x : A × B) :
    lower f x = (x.1, x.2 + f x.1) := rfl

private def upper (f : B →ₗ[K] A) : (A × B) ≃ₗ[K] (A × B) :=
  transport (LinearEquiv.prodComm K B A) (lower f)

@[simp] private lemma upper_apply (f : B →ₗ[K] A) (x : A × B) :
    upper f x = (x.1 + f x.2, x.2) := rfl

private def regroup (s : (A × A) ≃ₗ[K] A) : ((A × B) × A) ≃ₗ[K] (A × B) where
  toFun x := (s (x.1.1, x.2), x.1.2)
  invFun x := (((s.symm x.1).1, x.2), (s.symm x.1).2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    apply Prod.ext
    · simpa only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk] using
        map_add s (x.1.1, x.2) (y.1.1, y.2)
    · rfl
  map_smul' c x := by
    apply Prod.ext
    · simpa only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, RingHom.id_apply] using
        map_smul s c (x.1.1, x.2)
    · rfl

@[simp] private lemma regroup_apply (s : (A × A) ≃ₗ[K] A) (x : (A × B) × A) :
    regroup s x = (s (x.1.1, x.2), x.1.2) := rfl

@[simp] private lemma regroup_symm_apply (s : (A × A) ≃ₗ[K] A) (x : A × B) :
    (regroup s).symm x = (((s.symm x.1).1, x.2), (s.symm x.1).2) := rfl

private lemma lower_factor (s : (A × A) ≃ₗ[K] A) (f : A →ₗ[K] B) :
    lower f =
      block (regroup s) (lower (f.comp (s.toLinearMap.comp (LinearMap.inl K A A)))) *
      block (regroup ((LinearEquiv.prodComm K A A).trans s))
        (lower (f.comp (s.toLinearMap.comp (LinearMap.inr K A A)))) := by
  apply LinearEquiv.ext
  intro x
  simp only [mul_apply_eq_comp, block_apply, regroup_apply, regroup_symm_apply,
    lower_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.inl_apply,
    LinearMap.inr_apply, LinearEquiv.trans_apply, LinearEquiv.trans_symm,
    LinearEquiv.prodComm_apply, LinearEquiv.symm_prodComm, Prod.fst_swap, Prod.snd_swap,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Prod.mk.eta]
  apply Prod.ext
  · simp
  · change x.2 + f x.1 = (x.2 + f (s (0, (s.symm x.1).2))) +
      f (s ((s.symm x.1).1, 0))
    rw [add_assoc, ← map_add, ← map_add]
    simp

private lemma fix_first_shape (g : (A × B) ≃ₗ[K] (A × B))
    (hg : ∀ x, g (x, 0) = (x, 0)) (x : A × B) :
    g x = (x.1 + (g (0, x.2)).1, (g (0, x.2)).2) := by
  have hh := g.map_add (x.1, 0) (0, x.2)
  rw [hg] at hh
  rw [show (x.1, 0) + (0, x.2) = x by ext <;> simp] at hh
  rw [hh]
  ext <;> simp

private lemma fix_first_inverse (g : (A × B) ≃ₗ[K] (A × B))
    (hg : ∀ x, g (x, 0) = (x, 0)) : ∀ x, g.symm (x, 0) = (x, 0) := by
  intro x
  apply g.injective
  rw [g.apply_symm_apply, hg]

private lemma fix_first_factor (g : (A × B) ≃ₗ[K] (A × B))
    (hg : ∀ x, g (x, 0) = (x, 0)) :
    ∃ a : B ≃ₗ[K] B, ∃ f : B →ₗ[K] A, g = second a * upper f := by
  have hg' : ∀ x : A × B, (g x).2 = (g (0, x.2)).2 :=
    fun x => (congrArg Prod.snd (fix_first_shape g hg x) : _)
  have hi' : ∀ x : A × B, (g.symm x).2 = (g.symm (0, x.2)).2 :=
    fun x => (congrArg Prod.snd (fix_first_shape g.symm (fix_first_inverse g hg) x) : _)
  let a : B ≃ₗ[K] B :=
    { (LinearMap.snd K A B).comp (g.toLinearMap.comp (LinearMap.inr K A B)) with
      invFun := fun y => (g.symm (0, y)).2
      left_inv := by
        intro y
        have hh := congrArg Prod.snd (g.symm_apply_apply (0, y))
        rw [hi'] at hh
        exact hh
      right_inv := by
        intro y
        have hh := congrArg Prod.snd (g.apply_symm_apply (0, y))
        rw [hg'] at hh
        exact hh }
  let f := (LinearMap.fst K A B).comp (g.toLinearMap.comp (LinearMap.inr K A B))
  refine ⟨a, f, ?_⟩
  apply LinearEquiv.ext
  intro x
  exact fix_first_shape g hg x

private def smaller (s : (A × A) ≃ₗ[K] A) : (A × A) ≃ₗ[K] (A × A) :=
  ((LinearEquiv.refl K A).prodCongr s.symm).trans
    ((LinearEquiv.prodAssoc K A A A).symm.trans
      (s.prodCongr (LinearEquiv.refl K A)))

@[simp] private lemma smaller_inl (s : (A × A) ≃ₗ[K] A) (x : A) :
    smaller s (x, 0) = (s (x, 0), 0) := by
  change (s (x, (s.symm 0).1), (s.symm 0).2) = _
  rw [map_zero]
  rfl

section SameUniverse

variable {D E : Type v} [AddCommGroup D] [Module K D]
  [AddCommGroup E] [Module K E]

private lemma complement_rank {p q : Submodule K A} (h : IsCompl p q) :
    Module.rank K q = Module.rank K (A ⧸ p) :=
  (Submodule.quotientEquivOfIsCompl p q h).rank_eq.symm

private lemma extend_injections (f : D →ₗ[K] A) (g : D →ₗ[K] E)
    (hf : Injective f) (hg : Injective g)
    (hc : Module.rank K (A ⧸ LinearMap.range f) =
      Module.rank K (E ⧸ LinearMap.range g)) :
    ∃ e : A ≃ₗ[K] E, ∀ x, e (f x) = g x := by
  obtain ⟨p, hp⟩ := (LinearMap.range f).exists_isCompl
  obtain ⟨q, hq⟩ := (LinearMap.range g).exists_isCompl
  obtain ⟨c⟩ := nonempty_linearEquiv_of_rank_eq
    ((complement_rank hp).trans (hc.trans (complement_rank hq).symm))
  let d := (LinearEquiv.ofInjective f hf).symm.trans (LinearEquiv.ofInjective g hg)
  refine ⟨(Submodule.prodEquivOfIsCompl _ _ hp).symm.trans
    ((d.prodCongr c).trans (Submodule.prodEquivOfIsCompl _ _ hq)), ?_⟩
  intro x
  have hx : f x ∈ LinearMap.range f := ⟨x, rfl⟩
  change (Submodule.prodEquivOfIsCompl _ _ hq)
    ((d.prodCongr c) ((Submodule.prodEquivOfIsCompl _ _ hp).symm (f x))) = g x
  rw [show f x = (⟨f x, hx⟩ : LinearMap.range f).val from rfl,
    Submodule.prodEquivOfIsCompl_symm_apply_left]
  simp only [LinearEquiv.prodCongr_apply, map_zero,
    Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero]
  change g ((LinearEquiv.ofInjective f hf).symm ((LinearEquiv.ofInjective f hf) x)) = g x
  rw [LinearEquiv.symm_apply_apply]

private lemma codim_lower_of_disjoint (f : D →ₗ[K] A) (g : E →ₗ[K] A)
    (hg : Injective g) (hd : Disjoint (LinearMap.range f) (LinearMap.range g)) :
    Module.rank K E ≤ Module.rank K (A ⧸ LinearMap.range f) := by
  apply LinearMap.rank_le_of_injective ((LinearMap.range f).mkQ.comp g)
  intro x y hxy
  apply hg
  apply sub_eq_zero.mp
  have hh : g (x - y) ∈ LinearMap.range f := by
    apply (Submodule.Quotient.mk_eq_zero (p := LinearMap.range f)).mp
    change (LinearMap.range f).mkQ (g (x - y)) = 0
    simpa only [map_sub, LinearMap.comp_apply, sub_eq_zero] using hxy
  have hz : g (x - y) = 0 :=
    (Submodule.disjoint_def.mp hd) _ hh ⟨x - y, rfl⟩
  simpa only [map_sub] using hz

private lemma injective_part (f : D →ₗ[K] A)
    (hf : Module.rank K (LinearMap.range f) = Module.rank K A) :
    ∃ j : A →ₗ[K] D, Injective (f.comp j) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq hf.symm
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    f.range_rangeRestrict
  have hfs : ∀ x, f (s x) = x := fun x => congrArg Subtype.val (LinearMap.congr_fun hs x)
  refine ⟨s.comp e.toLinearMap, ?_⟩
  intro x y hxy
  apply e.injective
  apply Subtype.ext
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, hfs] using hxy

private lemma common_injection (hA : Cardinal.aleph0 ≤ Module.rank K A)
    (p q : D →ₗ[K] A) (hp : Surjective p) (hq : Surjective q) :
    ∃ j : A →ₗ[K] D, Injective (p.comp j) ∧ Injective (q.comp j) := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hqs : ∀ x, q (s x) = x := LinearMap.congr_fun hs
  let f := p.comp s
  by_cases hf : Module.rank K (LinearMap.range f) = Module.rank K A
  · obtain ⟨j, hj⟩ := injective_part f hf
    refine ⟨s.comp j, hj, ?_⟩
    intro x y hxy
    have hh : j x = j y := by
      simpa only [LinearMap.comp_apply, hqs] using hxy
    apply hj
    exact congrArg f hh
  · have hflt : Module.rank K (LinearMap.range f) < Module.rank K A :=
      lt_of_le_of_ne (Submodule.rank_le _) hf
    have hk : Module.rank K (LinearMap.ker f) = Module.rank K A :=
      Cardinal.eq_of_add_eq_of_aleph0_le f.rank_range_add_rank_ker hflt hA
    obtain ⟨ek⟩ := nonempty_linearEquiv_of_rank_eq hk.symm
    let k := s.comp ((LinearMap.ker f).subtype.comp ek.toLinearMap)
    have hpk : ∀ x, p (k x) = 0 := by
      intro x
      exact (ek x).property
    have hqk : ∀ x, q (k x) = (ek x).val := by
      intro x
      exact hqs (ek x)
    let r := p.comp (LinearMap.ker q).subtype
    have hsup : LinearMap.range f ⊔ LinearMap.range r = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨z, rfl⟩ := hp x
      have hz : z - s (q z) ∈ LinearMap.ker q := by
        simp [hqs]
      apply Submodule.mem_sup.mpr
      refine ⟨f (q z), ⟨q z, rfl⟩, r ⟨z - s (q z), hz⟩,
        ⟨⟨z - s (q z), hz⟩, rfl⟩, ?_⟩
      simp [f, r]
    have hadd : Module.rank K (LinearMap.range f) +
        Module.rank K (LinearMap.range r) = Module.rank K A := by
      apply le_antisymm
      · exact Cardinal.add_le_of_le hA (Submodule.rank_le _) (Submodule.rank_le _)
      · have hh := Submodule.rank_add_le_rank_add_rank (LinearMap.range f) (LinearMap.range r)
        rw [hsup, rank_top] at hh
        exact hh
    have hr : Module.rank K (LinearMap.range r) = Module.rank K A :=
      Cardinal.eq_of_add_eq_of_aleph0_le hadd hflt hA
    obtain ⟨j, hj⟩ := injective_part r hr
    refine ⟨(LinearMap.ker q).subtype.comp j + k, ?_, ?_⟩
    · intro x y hxy
      apply hj
      change p (j x) = p (j y)
      simpa only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hpk,
        add_zero, Submodule.subtype_apply] using hxy
    · intro x y hxy
      apply ek.injective
      apply Subtype.ext
      simpa only [LinearMap.comp_apply, LinearMap.add_apply, map_add,
        Submodule.subtype_apply, LinearMap.map_coe_ker, hqk, zero_add] using hxy

private lemma half_codim (s : (A × A) ≃ₗ[K] A) (f : A →ₗ[K] A) (hf : Injective f) :
    Module.rank K (A ⧸ LinearMap.range
      (f.comp (s.toLinearMap.comp (LinearMap.inl K A A)))) = Module.rank K A := by
  apply le_antisymm (rank_quotient_le _)
  apply codim_lower_of_disjoint _ (f.comp (s.toLinearMap.comp (LinearMap.inr K A A)))
    (hf.comp (s.injective.comp LinearMap.inr_injective))
  rw [Submodule.disjoint_def]
  rintro x ⟨y, rfl⟩ ⟨z, hz⟩
  have hh : (0, z) = (y, 0) := s.injective (hf hz)
  have hy : y = 0 := (congrArg Prod.fst hh).symm
  change f (s (y, 0)) = 0
  rw [hy]
  exact map_zero (f.comp s.toLinearMap)

private lemma some_block_bounded (hA : Cardinal.aleph0 ≤ Module.rank K A)
    (L : LengthData (A ≃ₗ[K] A)) :
    ∃ e : (A × A) ≃ₗ[K] A, ∃ N : ℕ, ∀ a : A ≃ₗ[K] A,
      L.val (block e a) ≤ N := by
  obtain ⟨en⟩ := countable_sum_exists hA
  obtain ⟨ez⟩ := integer_sum_exists hA
  let L' := L.pull (transport en).toMonoidHom
  obtain ⟨i, N, hN⟩ := bounded_inner L' ez
  let f : A →ₗ[K] (ℕ →₀ A) :=
    (Finsupp.lsingle i).comp (ez.toLinearMap.comp (Finsupp.lsingle (0 : ℤ)))
  let p : (ℕ →₀ A) →ₗ[K] A :=
    (FunLike.evalLinearMap K (ℤ →₀ A) (0 : ℤ)).comp
      (ez.symm.toLinearMap.comp (FunLike.evalLinearMap K (ℕ →₀ A) i))
  have hp : ∀ x, p (f x) = x := by intro x; simp [p, f, FunLike.evalLinearMap_apply]
  let j : A →ₗ[K] LinearMap.ker p :=
    (Finsupp.lsingle (i + 1)).codRestrict (LinearMap.ker p) (by
      intro x
      simp [p, FunLike.evalLinearMap_apply])
  have hj : Injective j := by
    intro x y hxy
    have hh := congrArg (fun v : LinearMap.ker p => (v.val) (i + 1)) hxy
    change (Finsupp.single (i + 1) x) (i + 1) =
      (Finsupp.single (i + 1) y) (i + 1) at hh
    simpa using hh
  have hr : Module.rank K (LinearMap.ker p) = Module.rank K A :=
    le_antisymm ((Submodule.rank_le _).trans_eq en.rank_eq)
      (j.rank_le_of_injective hj)
  obtain ⟨c⟩ := nonempty_linearEquiv_of_rank_eq hr.symm
  let d := ((LinearEquiv.refl K A).prodCongr c).trans (splitRetraction f p hp)
  refine ⟨d.trans en, N, fun a => ?_⟩
  have hd : block d a = coord i (transport ez (coord (0 : ℤ) a)) := by
    apply LinearEquiv.ext
    intro x
    have hd' : block d a = block (splitRetraction f p hp) a := by
      ext x
      simp [d, block]
    rw [hd', splitRetraction_block, coord_eq_add]
    apply congrArg (fun v => x + v)
    change Finsupp.single i (ez (Finsupp.single 0
      (a ((ez.symm (x i)) 0) - (ez.symm (x i)) 0))) =
      Finsupp.single i (ez (coord 0 a (ez.symm (x i))) - x i)
    rw [coord_eq_add, map_add, ez.apply_symm_apply, add_sub_cancel_left]
  have heq : block (d.trans en) a = transport en (block d a) := by
    ext x
    simp [block]
  rw [heq, hd]
  exact hN a

private lemma blocks_bounded (hA : Cardinal.aleph0 ≤ Module.rank K A)
    (L : LengthData (A ≃ₗ[K] A)) (e : (D × E) ≃ₗ[K] A)
    (hD : Module.rank K D = Module.rank K A)
    (hE : Module.rank K E = Module.rank K A) :
    ∃ N : ℕ, ∀ a : D ≃ₗ[K] D, L.val (block e a) ≤ N := by
  obtain ⟨e₀, N, hN⟩ := some_block_bounded hA L
  obtain ⟨d⟩ := nonempty_linearEquiv_of_rank_eq hD.symm
  obtain ⟨c⟩ := nonempty_linearEquiv_of_rank_eq hE.symm
  let r := e₀.symm.trans ((d.prodCongr c).trans e)
  refine ⟨2 * L.val r + N, fun a => ?_⟩
  let a₀ := transport d.symm a
  have heq : block e a = r * block e₀ a₀ * r⁻¹ := by
    ext x
    simp [r, a₀, block]
  rw [heq]
  exact (L.conjugate r (block e₀ a₀)).trans
    (Nat.add_le_add_left (hN a₀) _)

private lemma lower_bounded (hA : Cardinal.aleph0 ≤ Module.rank K A)
    (L : LengthData ((A × A) ≃ₗ[K] (A × A))) :
    ∃ N : ℕ, ∀ f : A →ₗ[K] A, L.val (lower f) ≤ N := by
  obtain ⟨s⟩ := split_exists hA
  have hr : Module.rank K (A × A) = Module.rank K A := s.rank_eq
  have hW : Cardinal.aleph0 ≤ Module.rank K (A × A) := by rwa [hr]
  obtain ⟨N₁, hN₁⟩ := blocks_bounded hW L (regroup s) rfl hr.symm
  obtain ⟨N₂, hN₂⟩ := blocks_bounded hW L
    (regroup ((LinearEquiv.prodComm K A A).trans s)) rfl hr.symm
  refine ⟨N₁ + N₂, fun f => ?_⟩
  rw [lower_factor s]
  exact (L.mul _ _).trans (Nat.add_le_add (hN₁ _) (hN₂ _))

private lemma upper_bounded (hA : Cardinal.aleph0 ≤ Module.rank K A)
    (L : LengthData ((A × A) ≃ₗ[K] (A × A))) :
    ∃ N : ℕ, ∀ f : A →ₗ[K] A, L.val (upper f) ≤ N := by
  exact lower_bounded hA
    (L.pull (transport (LinearEquiv.prodComm K A A)).toMonoidHom)

private lemma first_bounded (hA : Cardinal.aleph0 ≤ Module.rank K A)
    (L : LengthData ((A × A) ≃ₗ[K] (A × A))) :
    ∃ N : ℕ, ∀ a : A ≃ₗ[K] A, L.val (first a) ≤ N := by
  have hr : Module.rank K (A × A) = Module.rank K A := by
    rw [rank_prod', Cardinal.add_eq_self hA]
  exact blocks_bounded (hr.symm ▸ hA) L (LinearEquiv.refl K (A × A)) hr.symm hr.symm

private lemma second_bounded (hA : Cardinal.aleph0 ≤ Module.rank K A)
    (L : LengthData ((A × A) ≃ₗ[K] (A × A))) :
    ∃ N : ℕ, ∀ a : A ≃ₗ[K] A, L.val (second a) ≤ N := by
  obtain ⟨N, hN⟩ := first_bounded hA
    (L.pull (transport (LinearEquiv.prodComm K A A)).toMonoidHom)
  refine ⟨N, fun a => ?_⟩
  have heq : second a = transport (LinearEquiv.prodComm K A A) (first a) := by
    ext x <;> rfl
  rw [heq]
  exact hN a

private lemma fixed_first_bounded (hA : Cardinal.aleph0 ≤ Module.rank K A)
    (L : LengthData ((A × A) ≃ₗ[K] (A × A))) :
    ∃ N : ℕ, ∀ g : (A × A) ≃ₗ[K] (A × A),
      (∀ x, g (x, 0) = (x, 0)) → L.val g ≤ N := by
  obtain ⟨N₁, hN₁⟩ := second_bounded hA L
  obtain ⟨N₂, hN₂⟩ := upper_bounded hA L
  refine ⟨N₁ + N₂, fun g hg => ?_⟩
  obtain ⟨a, f, rfl⟩ := fix_first_factor g hg
  exact (L.mul _ _).trans (Nat.add_le_add (hN₁ a) (hN₂ f))

private lemma straighten (u : A →ₗ[K] A) (hu : Injective u)
    (j : A →ₗ[K] (A × A)) (a : A ≃ₗ[K] A)
    (ha : ∀ x, a (j x).1 = u x) :
    ∃ t : A →ₗ[K] A, ∀ x,
      (lower t * first a : (A × A) ≃ₗ[K] (A × A)) (j x) = (u x, 0) := by
  let t := -((LinearMap.snd K A A).comp j).comp u.leftInverse
  refine ⟨t, fun x => ?_⟩
  change (a (j x).1, (j x).2 + t (a (j x).1)) = (u x, 0)
  rw [ha]
  have hh := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hu) x
  simp [t, hh]

private lemma product_bounded (hA : Cardinal.aleph0 ≤ Module.rank K A)
    (L : LengthData ((A × A) ≃ₗ[K] (A × A))) :
    ∃ N : ℕ, ∀ g : (A × A) ≃ₗ[K] (A × A), L.val g ≤ N := by
  obtain ⟨s⟩ := split_exists hA
  obtain ⟨N₁, hN₁⟩ := first_bounded hA L
  obtain ⟨N₂, hN₂⟩ := lower_bounded hA L
  obtain ⟨N₃, hN₃⟩ := fixed_first_bounded hA L
  refine ⟨2 * (N₁ + N₂) + 2 * L.val (smaller s) + N₃, fun g => ?_⟩
  let p : (A × A) →ₗ[K] A := LinearMap.fst K A A
  let q := p.comp g.toLinearMap
  have hp : Surjective p := fun x => ⟨(x, 0), rfl⟩
  have hq : Surjective q := hp.comp g.surjective
  obtain ⟨j, hj₁, hj₂⟩ := common_injection hA p q hp hq
  let u := s.toLinearMap.comp (LinearMap.inl K A A)
  have hu : Injective u := s.injective.comp LinearMap.inl_injective
  let j₀ := j.comp u
  let f₁ := p.comp j₀
  let f₂ := q.comp j₀
  have hf₁ : Injective f₁ := hj₁.comp hu
  have hf₂ : Injective f₂ := hj₂.comp hu
  have hc₁ : Module.rank K (A ⧸ LinearMap.range f₁) = Module.rank K A :=
    half_codim s (p.comp j) hj₁
  have hc₂ : Module.rank K (A ⧸ LinearMap.range f₂) = Module.rank K A :=
    half_codim s (q.comp j) hj₂
  have hcu : Module.rank K (A ⧸ LinearMap.range u) = Module.rank K A :=
    half_codim s (LinearMap.id : A →ₗ[K] A) injective_id
  obtain ⟨a₁, ha₁⟩ := extend_injections f₁ u hf₁ hu (hc₁.trans hcu.symm)
  obtain ⟨a₂, ha₂⟩ := extend_injections f₂ u hf₂ hu (hc₂.trans hcu.symm)
  obtain ⟨t₁, ht₁⟩ := straighten u hu j₀ a₁ ha₁
  obtain ⟨t₂, ht₂⟩ := straighten u hu (g.toLinearMap.comp j₀) a₂ ha₂
  let k₁ := lower t₁ * first a₁
  let k₂ := lower t₂ * first a₂
  have hk₁ : L.val k₁ ≤ N₂ + N₁ :=
    (L.mul _ _).trans (Nat.add_le_add (hN₂ _) (hN₁ _))
  have hk₂ : L.val k₂ ≤ N₂ + N₁ :=
    (L.mul _ _).trans (Nat.add_le_add (hN₂ _) (hN₁ _))
  let h := k₂ * g * k₁⁻¹
  have hh : ∀ x, h (u x, 0) = (u x, 0) := by
    intro x
    calc
      h (u x, 0) = h (k₁ (j₀ x)) := congrArg h (ht₁ x).symm
      _ = (u x, 0) := by
        change k₂ (g (k₁.symm (k₁ (j₀ x)))) = _
        rw [k₁.symm_apply_apply]
        exact ht₂ x
  let h' := transport (smaller s).symm h
  have hh' : ∀ x, h' (x, 0) = (x, 0) := by
    intro x
    change (smaller s).symm (h ((smaller s) (x, 0))) = _
    rw [smaller_inl]
    change (smaller s).symm (h (u x, 0)) = _
    rw [hh]
    change (smaller s).symm (s (x, 0), 0) = _
    rw [← smaller_inl]
    exact (smaller s).symm_apply_apply _
  have hN := hN₃ h' hh'
  have heq : h = smaller s * h' * (smaller s)⁻¹ := by
    change h = smaller s * ((smaller s)⁻¹ * h * smaller s) * (smaller s)⁻¹
    group
  have hb : L.val h ≤ 2 * L.val (smaller s) + N₃ := by
    rw [heq]
    exact (L.conjugate _ _).trans (Nat.add_le_add_left hN _)
  have hg₁ := L.le_mul_left k₂ g
  have hg₂ := L.le_mul_right (k₂ * g) k₁⁻¹
  rw [L.inv] at hg₂
  change L.val (k₂ * g) ≤ L.val h + L.val k₁ at hg₂
  omega

private lemma all_bounded (hA : Cardinal.aleph0 ≤ Module.rank K A)
    (L : LengthData (A ≃ₗ[K] A)) :
    ∃ N : ℕ, ∀ g : A ≃ₗ[K] A, L.val g ≤ N := by
  obtain ⟨s⟩ := split_exists hA
  obtain ⟨N, hN⟩ := product_bounded hA (L.pull (transport s).toMonoidHom)
  refine ⟨N, fun g => ?_⟩
  obtain ⟨g', rfl⟩ := (transport s).surjective g
  exact hN g'

end SameUniverse

end LinearEquiv.BoundedWordLength

namespace LinearEquiv

/-- If `V` is not a finite-dimensional `K`-vector space, then for every generating set `X` of the
automorphism group `V ≃ₗ[K] V` the word length with respect to `X` is bounded. -/
theorem exists_forall_wordLength_le_of_not_finite
    (K : Type u) [DivisionRing K]
    (V : Type v) [AddCommGroup V] [Module K V]
    (hV : ¬ Module.Finite K V)
    (X : Set (V ≃ₗ[K] V)) (hX : Subgroup.closure X = ⊤) :
    ∃ N : ℕ, ∀ g : V ≃ₗ[K] V,
      (Group.Generators.ofSet hX).wordLength g ≤ N := by
  let P := Group.Generators.ofSet hX
  let L : LinearEquiv.BoundedWordLength.LengthData (V ≃ₗ[K] V) :=
    { val := P.wordLength
      one := P.wordLength_one
      mul := P.wordLength_mul_le
      inv := P.wordLength_inv }
  have h : Cardinal.aleph0 ≤ Module.rank K V := by
    rw [← not_lt, Module.rank_lt_aleph0_iff]
    exact hV
  exact LinearEquiv.BoundedWordLength.all_bounded h L

end LinearEquiv
