/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.RelativeTensorBarWords
public import Mathlib.Data.Fin.Rev
public meta import Lean.Elab.Tactic.Omega

/-!
# Every interior face on ordered relative tensor-bar coordinates

Let k be a commutative ring, R a possibly noncommutative k-algebra, M a right R-module
and N a left R-module. In degree n+1 the interior face numbered j+1, for j∈Fin n,
sends the ordered pure tensor with algebra word a to the degree-n pure tensor with
word mergeTuple(a,j). Thus it multiplies a_j a_(j+1), retaining the displayed factor order.

Tensor-power coordinates identify this face with monad multiplication at the selected
position. The formulas apply to arbitrary coefficient modules and retain the algebra
factor order.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace ModuleCat.RelativeTensorBar

variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]

local instance : MonObj (ringUnderlying k R) := ringMonObj k R

private theorem mergeTuple_init {d : ℕ} (a : Fin (d + 2) → R) (j : Fin d) :
    Fin.init (mergeTuple a j.castSucc) = mergeTuple (Fin.init a) j := by
  funext i
  have hlt : i.castSucc < j.castSucc ↔ i < j := Iff.rfl
  have heq : i.castSucc = j.castSucc ↔ i = j := Fin.castSucc_inj
  have hc (z : Fin d) : z.castSucc.succ = z.succ.castSucc := Fin.ext rfl
  simp only [Fin.init, mergeTuple, hlt, heq, hc]

private theorem mergeTuple_last_castSucc {d : ℕ} (a : Fin (d + 2) → R) (j : Fin d) :
    mergeTuple a j.castSucc (Fin.last d) = a (Fin.last (d + 1)) := by
  have hlt : ¬ (Fin.last d : Fin (d + 1)) < j.castSucc := by
    change ¬ d < j.val
    omega
  have hne : (Fin.last d : Fin (d + 1)) ≠ j.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    have hj := j.isLt
    change d = j.val at hv
    omega
  simpa only [mergeTuple, if_neg hlt, if_neg hne]

private theorem mergeTuple_init_last (d : ℕ) (a : Fin (d + 2) → R) :
    Fin.init (mergeTuple a (Fin.last d)) = Fin.init (Fin.init a) := by
  funext i
  have hi : i.castSucc < (Fin.last d : Fin (d + 1)) := i.isLt
  simp only [Fin.init, mergeTuple, if_pos hi]

private theorem mergeTuple_last (d : ℕ) (a : Fin (d + 2) → R) :
    mergeTuple a (Fin.last d) (Fin.last d) =
      a (Fin.last d).castSucc * a (Fin.last (d + 1)) := by
  simpa only [mergeTuple, lt_irrefl, if_false, if_true]

/-- Splitting off the last tensor factor identifies the same actual tensor-monad power. -/
theorem powerPure_right_succ (d : ℕ) (X : ModuleCat.{u} k)
    (a : Fin (d + 1) → R) (x : X) :
    powerPure k R (d + 1) X a x =
      powerPure k R d ((Monad.tensorMonad (ringUnderlying k R)).obj X)
        (Fin.init a) (a (Fin.last d) ⊗ₜ[k] x) := by
  induction d generalizing X a x with
  | zero =>
    simpa only [powerPure_one, powerPure_zero]
  | succ d ih =>
    let T := Monad.tensorMonad (ringUnderlying k R)
    let e := eqToIso (Monad.monadPow_succ_obj_eq T d (T.obj X))
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    change (eqToHom (Monad.monadPow_succ_obj_eq T (d + 1) X)).hom
        (powerPure k R (d + 2) X a x) =
      (eqToHom (Monad.monadPow_succ_obj_eq T d (T.obj X))).hom
        (powerPure k R (d + 1) (T.obj X) (Fin.init a)
          (a (Fin.last (d + 1)) ⊗ₜ[k] x))
    rw [powerPure_succ, powerPure_succ, ih]
    simpa only [← Fin.tail_init_eq_init_tail]

/-- Every coefficient map acts only on the last factor of the actual ordered tensor-monad coordinates. -/
theorem powerPure_map (d : ℕ) {X Y : ModuleCat.{u} k} (f : X ⟶ Y)
    (a : Fin d → R) (x : X) :
    ((Monad.monadPow (Monad.tensorMonad (ringUnderlying k R)) d).map f).hom
        (powerPure k R d X a x) = powerPure k R d Y a (f.hom x) := by
  induction d generalizing X Y f a x with
  | zero =>
    simpa only [powerPure_zero]
  | succ d ih =>
    let T := Monad.tensorMonad (ringUnderlying k R)
    rw [powerPure_right_succ, powerPure_right_succ]
    change ((Monad.monadPow T d).map (T.map f)).hom
        (powerPure k R d (T.obj X) (Fin.init a) (a (Fin.last d) ⊗ₜ[k] x)) =
      powerPure k R d (T.obj Y) (Fin.init a) (a (Fin.last d) ⊗ₜ[k] f.hom x)
    have h := ih (T.map f) (Fin.init a) (a (Fin.last d) ⊗ₜ[k] x)
    change ((Monad.monadPow T d).map (T.map f)).hom
        (powerPure k R d (T.obj X) (Fin.init a) (a (Fin.last d) ⊗ₜ[k] x)) =
      powerPure k R d (T.obj Y) (Fin.init a)
        (((𝟙 (ringUnderlying k R)) ⊗ₘ f).hom (a (Fin.last d) ⊗ₜ[k] x)) at h
    simpa only [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.hom_id,
      LinearMap.id_apply] using h

private theorem powerPure_muAtPos (d : ℕ) (j : Fin d) (X : ModuleCat.{u} k)
    (a : Fin (d + 1) → R) (x : X) :
    (Monad.muAtPos (Monad.tensorMonad (ringUnderlying k R)) d j X).hom
        (powerPure k R (d + 1) X a x) = powerPure k R d X (mergeTuple a j.rev) x := by
  induction d generalizing j X a x with
  | zero => exact isEmptyElim j
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · change ((Monad.monadPow (Monad.tensorMonad (ringUnderlying k R)) d).map
        ((Monad.tensorMonad (ringUnderlying k R)).μ.app X)).hom
        (powerPure k R (d + 2) X a x) =
          powerPure k R (d + 1) X (mergeTuple a (0 : Fin (d + 1)).rev) x
      rw [powerPure_right_succ k R (d + 1) X a x]
      rw [powerPure_right_succ k R d _ (Fin.init a) (a (Fin.last (d + 1)) ⊗ₜ[k] x)]
      rw [powerPure_map, tensorMonad_mu_tmul, Fin.rev_zero,
        powerPure_right_succ k R d X (mergeTuple a (Fin.last d)) x,
        mergeTuple_init_last, mergeTuple_last]
    · change (Monad.muAtPos (Monad.tensorMonad (ringUnderlying k R)) d j
        ((Monad.tensorMonad (ringUnderlying k R)).obj X)).hom
        (powerPure k R (d + 2) X a x) =
          powerPure k R (d + 1) X (mergeTuple a j.succ.rev) x
      rw [powerPure_right_succ k R (d + 1) X a x, ih, Fin.rev_succ,
        powerPure_right_succ k R d X (mergeTuple a j.rev.castSucc) x,
        mergeTuple_init, mergeTuple_last_castSucc]

/-- The right-counted bar multiplication merges the two displayed algebra factors in every degree. -/
theorem powerPure_barMuAtPos (d : ℕ) (j : Fin d) (X : ModuleCat.{u} k)
    (a : Fin (d + 1) → R) (x : X) :
    (Monad.barMuAtPos (Monad.tensorMonad (ringUnderlying k R)) d j X).hom
        (powerPure k R (d + 1) X a x) = powerPure k R d X (mergeTuple a j) x := by
  simpa only [Monad.barMuAtPos, Fin.rev_rev] using powerPure_muAtPos k R d j.rev X a x

/-- Let k be a commutative ring and R a possibly noncommutative k-algebra, both in Type u.
Let M : ModuleCat.{u} Rᵐᵒᵖ and N : ModuleCat.{u} R be coefficient modules in that same universe.
Every interior face of an ordered relative tensor-bar generator is its adjacent product,
with no further restriction on M or N. -/
theorem barPure_d_interior (M : ModuleCat.{u} Rᵐᵒᵖ) (N : ModuleCat.{u} R)
    (d : ℕ) (j : Fin d) (x : M) (a : Fin (d + 1) → R) (y : N) :
    ((literalBar k R M N).map (SimplexCategory.δ j.succ.castSucc).op).hom
        (barPure k R M N (d + 1) x a y) =
      barPure k R M N d x (mergeTuple a j) y := by
  let _ : ModObj (ringUnderlying k R) (leftUnderlying k R N) := leftModObj k R N
  change (((Monad.monoidalBar (rightUnderlying k R M) (ringUnderlying k R)
    (leftUnderlying k R N) (rightAction k R M) (rightAction_one k R M)
    (rightAction_assoc k R M)).map (SimplexCategory.δ j.succ.castSucc).op).app
      (Discrete.mk PUnit.unit)).hom (barPure k R M N (d + 1) x a y) = _
  rw [Monad.monoidalBar_dInterior]
  simp only [barPure_val]
  change ((𝟙 (rightUnderlying k R M)) ⊗ₘ
    Monad.barMuAtPos (Monad.tensorMonad (ringUnderlying k R)) d j (leftUnderlying k R N)).hom
      ((show (rightUnderlying k R M).carrier from x) ⊗ₜ[k]
        powerPure k R (d + 1) (leftUnderlying k R N) a
          (show (leftUnderlying k R N).carrier from y)) =
    (show (rightUnderlying k R M).carrier from x) ⊗ₜ[k]
      powerPure k R d (leftUnderlying k R N) (mergeTuple a j)
        (show (leftUnderlying k R N).carrier from y)
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul, powerPure_barMuAtPos]

end ModuleCat.RelativeTensorBar
