/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LinearGroupEquationallyNoetherian
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import MathlibExt.GroupTheory.SL2ZFreeSubgroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Free groups are equationally Noetherian

Every system of equations over a free group in finitely many unknowns has the same solutions as one
of its finite subsystems. The rank of the free group may be infinite. Equations, which have
coefficients in the group, and their solutions are expressed as in
`MathlibExt.GroupTheory.LinearGroupEquationallyNoetherian`.

## Main result

* `equationallyNoetherian_of_isFreeGroup`: free groups are equationally Noetherian.

## References

* V. S. Guba, *Equivalence of infinite systems of equations in free groups and semigroups to finite
  subsystems*, Mat. Zametki, 1986 (not read; unverified)

The route through matrices and Hilbert's basis theorem appears in O. Kharlampovich and A. Myasnikov,
*Implicit function theorem over free groups*, §5.5.5 (read in arXiv:math/0312509v3, p. 57, a 2026
revision of the journal version).
-/

public section

namespace MathlibExt.GroupTheory

open Matrix.SpecialLinearGroup SL2ZFreeSubgroup
open Monoid (Coprod)

/-- The integers acting on the free group on `ℤ` by translation of its generators. -/
private def translate : Multiplicative ℤ →* MulAut (FreeGroup ℤ) where
  toFun n := FreeGroup.freeGroupCongr (Equiv.addRight n.toAdd)
  map_one' := by ext w; simp
  map_mul' m n := by
    ext w
    simp [FreeGroup.map.comp, Function.comp_def, add_assoc, add_comm n.toAdd]

/-- The homomorphism sending the generator `n` to `a ^ n * b * (a ^ n)⁻¹`, where `a` and `b` are the
two generators of the target. -/
private def conjugates : FreeGroup ℤ →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun n => .of 0 ^ n * .of 1 * (.of 0 ^ n)⁻¹

private theorem conjugates_injective : Function.Injective conjugates := by
  let π : FreeGroup (Fin 2) →* FreeGroup ℤ ⋊[translate] Multiplicative ℤ :=
    FreeGroup.lift ![SemidirectProduct.inr (.ofAdd 1), SemidirectProduct.inl (.of 0)]
  have h : π.comp conjugates = SemidirectProduct.inl := by
    ext n : 1
    have h1 : (Multiplicative.ofAdd (1 : ℤ)) ^ n = .ofAdd n := by simp [← ofAdd_zsmul]
    have h2 : translate (.ofAdd n) (.of 0) = .of n := by simp [translate]
    simp only [π, conjugates, MonoidHom.comp_apply, FreeGroup.lift_apply_of, map_mul, map_inv,
      map_zpow, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← map_zpow, ← map_inv, ← SemidirectProduct.inl_aut, h1, h2]
  refine Function.Injective.of_comp (f := π) ?_
  rw [← MonoidHom.coe_comp, h]
  exact SemidirectProduct.inl_injective

/-- The lower shear `[[1, 0], [2, 1]]` conjugated by the upper shear `[[1, 2 * t], [0, 1]]`. -/
private def conjugateShear {A : Type*} [CommRing A] (t : A) :
    Matrix.SpecialLinearGroup (Fin 2) A :=
  transvection (show (0 : Fin 2) ≠ 1 by decide) (2 * t) *
    transvection (show (1 : Fin 2) ≠ 0 by decide) 2 *
      (transvection (show (0 : Fin 2) ≠ 1 by decide) (2 * t))⁻¹

private theorem map_conjugateShear {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (t : A) :
    map f (conjugateShear t) = conjugateShear (f t) := by
  have h {i j : Fin 2} (hij : i ≠ j) (c : A) :
      map f (transvection hij c) = transvection hij (f c) := by
    ext
    simp [transvection_coe, Matrix.one_apply, Matrix.single_apply, apply_ite f]
  simp only [conjugateShear, map_mul, map_inv, h, map_ofNat]

private theorem shearMap_conjugates (n : ℤ) :
    shearMap (conjugates (.of n)) = conjugateShear n := by
  have h : generators 0 ^ n = transvection (show (0 : Fin 2) ≠ 1 by decide) (2 * n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [zpow_add_one, ih, mul_add, mul_one, transvection_add]; rfl
    | pred n ih =>
      rw [zpow_sub_one, ih, mul_sub, mul_one, sub_eq_add_neg, transvection_add, ← transvection_inv]
      rfl
  simp only [conjugates, FreeGroup.lift_apply_of, map_mul, map_inv, map_zpow, shearMap_of, h]
  rfl

/-- An element of a free group is `1` if every map from the generators to `ℤ` sends it to `1`. -/
private theorem eq_one_of_forall_map_eq_one {α : Type*} {w : FreeGroup α}
    (h : ∀ e : α → ℤ, FreeGroup.map e w = 1) : w = 1 := by
  cases isEmpty_or_nonempty α
  · exact Subsingleton.elim _ _
  obtain ⟨L, rfl⟩ : ∃ L, FreeGroup.mk L = w := Quot.exists_rep w
  -- a map that is injective on the finitely many generators in `w` has a left inverse there
  let s : Set α := {a | a ∈ L.map Prod.fst}
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.mp (L.map Prod.fst).finite_toSet.countable
  let e (a : α) : ℤ := f a
  have he : Set.InjOn e s := fun a ha b hb hab => hf ha hb (Nat.cast_injective hab)
  have hr : FreeGroup.map (Function.invFunOn e s ∘ e) (.mk L) = .mk L := by
    rw [FreeGroup.map.mk]
    refine congrArg _ ((List.map_congr_left fun p hp => ?_).trans L.map_id)
    exact Prod.ext (he.leftInvOn_invFunOn (List.mem_map_of_mem hp)) rfl
  rw [← hr, ← FreeGroup.map.comp, h e, map_one]

/-- The homomorphism from the free group on `α` to `SL(2, ℤ[α])` that sends the generator `a` to
the lower shear conjugated by the upper shear with coefficient `2 * a`. -/
private noncomputable def genericShears (α : Type*) :
    FreeGroup α →* Matrix.SpecialLinearGroup (Fin 2) (MvPolynomial α ℤ) :=
  FreeGroup.lift fun a => conjugateShear (MvPolynomial.X a)

private theorem genericShears_injective (α : Type*) : Function.Injective (genericShears α) := by
  refine (injective_iff_map_eq_one _).mpr fun w hw => eq_one_of_forall_map_eq_one fun e => ?_
  have h : (map (MvPolynomial.eval e)).comp (genericShears α) =
      (shearMap.comp conjugates).comp (FreeGroup.map e) := by
    ext a : 1
    simp [genericShears, map_conjugateShear, shearMap_conjugates]
  refine (shearMap_injective.comp conjugates_injective) ?_
  simpa [hw] using (DFunLike.congr_fun h w).symm

/-- **Free groups are equationally Noetherian.** Let $G$ be a free group, of finite or infinite
rank, and let $X$ be a finite set of unknowns. An equation over $G$ in these unknowns is an element
$w$ of the free product $G * F(X)$ of $G$ with the free group on $X$. A family
$x = (x_t)_{t \in X}$ of elements of $G$ is a solution of $w$ if the homomorphism $G * F(X) \to G$
that is the identity on $G$ and sends each unknown $t$ to $x_t$ maps $w$ to $1$. Then every set $S$
of equations over $G$ in the unknowns $X$, finite or infinite, has a finite subset $S_0$ such that
the common solutions of the equations in $S_0$ are exactly the common solutions of the equations in
$S$. Groups with this property for every finite $X$ are called equationally Noetherian.

Source: V. S. Guba, *Equivalence of infinite systems of equations in free groups and semigroups to
finite subsystems*, Mat. Zametki, 1986 (not read; unverified). -/
theorem equationallyNoetherian_of_isFreeGroup {G X : Type*} [Group G] [IsFreeGroup G] [Finite X]
    (S : Set (Coprod G (FreeGroup X))) :
    ∃ S₀ ⊆ S, S₀.Finite ∧
      {x : X → G | ∀ w ∈ S₀, Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) w = 1} =
        {x : X → G | ∀ w ∈ S, Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) w = 1} :=
  equationallyNoetherian_of_injective_generalLinearGroup
    ((mapGL (FractionRing (MvPolynomial (IsFreeGroup.Generators G) ℤ))).comp
      ((genericShears _).comp (IsFreeGroup.toFreeGroup G).toMonoidHom))
    (mapGL_injective.comp
      ((genericShears_injective _).comp (IsFreeGroup.toFreeGroup G).injective)) S

end MathlibExt.GroupTheory
