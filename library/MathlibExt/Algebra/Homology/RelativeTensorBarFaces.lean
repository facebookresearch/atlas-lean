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
  simp only [mergeTuple, if_neg hlt, if_neg hne, Fin.succ_last]

private theorem mergeTuple_init_last (d : ℕ) (a : Fin (d + 2) → R) :
    Fin.init (mergeTuple a (Fin.last d)) = Fin.init (Fin.init a) := by
  funext i
  have hi : i.castSucc < (Fin.last d : Fin (d + 1)) := i.isLt
  simp only [Fin.init, mergeTuple, if_pos hi]

private theorem mergeTuple_last (d : ℕ) (a : Fin (d + 2) → R) :
    mergeTuple a (Fin.last d) (Fin.last d) =
      a (Fin.last d).castSucc * a (Fin.last (d + 1)) := by
  simp only [mergeTuple, lt_irrefl, if_false, if_true, Fin.succ_last]

/-- Splitting off the last tensor factor identifies the same actual tensor-monad power. -/
theorem powerPure_right_succ (d : ℕ) (X : ModuleCat.{u} k)
    (a : Fin (d + 1) → R) (x : X) :
    powerPure k R (d + 1) X a x =
      powerPure k R d ((Monad.tensorMonad (ringUnderlying k R)).obj X)
        (Fin.init a) (a (Fin.last d) ⊗ₜ[k] x) := by
  induction d generalizing X with
  | zero =>
    let T := Monad.tensorMonad (ringUnderlying k R)
    let z : T.obj X := a (Fin.last 0) ⊗ₜ[k] x
    exact Eq.trans (powerPure_one k R X a x)
      (Eq.trans (congrArg (fun s : R => s ⊗ₜ[k] x) (congrArg a Fin.last_zero.symm))
        (powerPure_zero k R (T.obj X) (Fin.init a) z).symm)
  | succ d ih =>
    let T := Monad.tensorMonad (ringUnderlying k R)
    let e := eqToIso (Monad.monadPow_succ_obj_eq T d (T.obj X))
    let lastFactor : T.obj X := a (Fin.last (d + 1)) ⊗ₜ[k] x
    let tailLast : T.obj X := Fin.tail a (Fin.last d) ⊗ₜ[k] x
    have hlast : tailLast = lastFactor :=
      congrArg (fun s : R => s ⊗ₜ[k] x) (congrArg a (Fin.succ_last d))
    have hhead : a 0 = Fin.init a 0 :=
      (congrArg a (Fin.castSucc_zero (n := d + 1))).symm
    have htail : powerPure k R (d + 1) X (Fin.tail a) x =
        powerPure k R d (T.obj X) (Fin.tail (Fin.init a)) lastFactor :=
      Eq.trans (ih X (Fin.tail a) x)
        (congrArg₂ (powerPure k R d (T.obj X)) (Fin.tail_init_eq_init_tail a).symm hlast)
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    change (eqToHom (Monad.monadPow_succ_obj_eq T (d + 1) X)).hom
        (powerPure k R (d + 2) X a x) =
      (eqToHom (Monad.monadPow_succ_obj_eq T d (T.obj X))).hom
        (powerPure k R (d + 1) (T.obj X) (Fin.init a) lastFactor)
    refine Eq.trans (powerPure_succ k R (d + 1) X a x) ?_
    refine Eq.trans (congrArg (fun z : (T.monadPow d).obj (T.obj X) => a 0 ⊗ₜ[k] z) htail) ?_
    refine Eq.trans (congrArg (fun s : R => s ⊗ₜ[k]
      powerPure k R d (T.obj X) (Fin.tail (Fin.init a)) lastFactor) hhead) ?_
    exact (powerPure_succ k R d (T.obj X) (Fin.init a) lastFactor).symm

/-- Every coefficient map acts only on the last factor of the actual ordered tensor-monad coordinates. -/
theorem powerPure_map (d : ℕ) {X Y : ModuleCat.{u} k} (f : X ⟶ Y)
    (a : Fin d → R) (x : X) :
    ((Monad.monadPow (Monad.tensorMonad (ringUnderlying k R)) d).map f).hom
        (powerPure k R d X a x) = powerPure k R d Y a (f.hom x) := by
  induction d generalizing X Y with
  | zero =>
    change f.hom (powerPure k R 0 X a x) = powerPure k R 0 Y a (f.hom x)
    exact Eq.trans (congrArg (fun z : X => f.hom z) (powerPure_zero k R X a x))
      (powerPure_zero k R Y a (f.hom x)).symm
  | succ d ih =>
    let T := Monad.tensorMonad (ringUnderlying k R)
    let input : T.obj X := a (Fin.last d) ⊗ₜ[k] x
    let output : T.obj Y := a (Fin.last d) ⊗ₜ[k] f.hom x
    have hfactor : (T.map f).hom input = output :=
      ModuleCat.MonoidalCategory.whiskerLeft_apply (ringUnderlying k R) f (a (Fin.last d)) x
    refine Eq.trans (congrArg (fun z : (T.monadPow (d + 1)).obj X =>
      ((T.monadPow (d + 1)).map f).hom z) (powerPure_right_succ k R d X a x)) ?_
    change ((T.monadPow d).map (T.map f)).hom
        (powerPure k R d (T.obj X) (Fin.init a) input) =
      powerPure k R (d + 1) Y a (f.hom x)
    refine Eq.trans (ih (T.map f) (Fin.init a) input) ?_
    exact Eq.trans (congrArg (powerPure k R d (T.obj Y) (Fin.init a)) hfactor)
      (powerPure_right_succ k R d Y a (f.hom x)).symm

private theorem powerPure_muAtPos (d : ℕ) (j : Fin d) (X : ModuleCat.{u} k)
    (a : Fin (d + 1) → R) (x : X) :
    (Monad.muAtPos (Monad.tensorMonad (ringUnderlying k R)) d j X).hom
        (powerPure k R (d + 1) X a x) = powerPure k R d X (mergeTuple a j.rev) x := by
  induction d generalizing X with
  | zero => exact isEmptyElim j
  | succ d ih =>
    let T := Monad.tensorMonad (ringUnderlying k R)
    let lastFactor : T.obj X := a (Fin.last (d + 1)) ⊗ₜ[k] x
    have hreadout (i : Fin (d + 1)) (b : Fin d → R) (s : R)
        (hb : Fin.init (mergeTuple a i) = b) (hs : mergeTuple a i (Fin.last d) = s) :
        powerPure k R (d + 1) X (mergeTuple a i) x =
          powerPure k R d (T.obj X) b (s ⊗ₜ[k] x) :=
      Eq.trans (powerPure_right_succ k R d X (mergeTuple a i) x)
        (congrArg₂ (powerPure k R d (T.obj X)) hb (congrArg (fun r : R => r ⊗ₜ[k] x) hs))
    refine Fin.cases ?_ (fun j => ?_) j
    · let firstFactors : Fin d → R := Fin.init (Fin.init a)
      let penultimate : R := a (Fin.last d).castSucc
      let pairedFactors : T.obj (T.obj X) := penultimate ⊗ₜ[k] lastFactor
      let merged : R := penultimate * a (Fin.last (d + 1))
      let mapped := (T.monadPow d).map (T.μ.app X)
      change mapped.hom (powerPure k R (d + 2) X a x) =
        powerPure k R (d + 1) X (mergeTuple a (0 : Fin (d + 1)).rev) x
      have hinput : powerPure k R (d + 2) X a x =
          powerPure k R d (T.obj (T.obj X)) firstFactors pairedFactors :=
        Eq.trans (powerPure_right_succ k R (d + 1) X a x)
          (powerPure_right_succ k R d (T.obj X) (Fin.init a) lastFactor)
      have hμ : (T.μ.app X).hom pairedFactors = (merged ⊗ₜ[k] x : T.obj X) :=
        tensorMonad_mu_tmul k R X penultimate (a (Fin.last (d + 1))) x
      have htarget : powerPure k R (d + 1) X (mergeTuple a (0 : Fin (d + 1)).rev) x =
          powerPure k R d (T.obj X) firstFactors (merged ⊗ₜ[k] x) :=
        Eq.trans (congrArg (fun i : Fin (d + 1) =>
          powerPure k R (d + 1) X (mergeTuple a i) x) (Fin.rev_zero d))
          (hreadout (Fin.last d) firstFactors merged
            (mergeTuple_init_last (R := R) d a) (mergeTuple_last (R := R) d a))
      refine Eq.trans (congrArg (fun z : (T.monadPow d).obj (T.obj (T.obj X)) =>
        mapped.hom z) hinput) ?_
      refine Eq.trans (powerPure_map k R d (T.μ.app X) firstFactors pairedFactors) ?_
      exact Eq.trans (congrArg (powerPure k R d (T.obj X) firstFactors) hμ) htarget.symm
    · let μ := Monad.muAtPos T d j (T.obj X)
      change μ.hom (powerPure k R (d + 2) X a x) =
        powerPure k R (d + 1) X (mergeTuple a j.succ.rev) x
      have htarget : powerPure k R (d + 1) X (mergeTuple a j.succ.rev) x =
          powerPure k R d (T.obj X) (mergeTuple (Fin.init a) j.rev) lastFactor :=
        Eq.trans (congrArg (fun i : Fin (d + 1) =>
          powerPure k R (d + 1) X (mergeTuple a i) x) (Fin.rev_succ j))
          (hreadout j.rev.castSucc (mergeTuple (Fin.init a) j.rev) (a (Fin.last (d + 1)))
            (mergeTuple_init (R := R) a j.rev) (mergeTuple_last_castSucc (R := R) a j.rev))
      refine Eq.trans (congrArg (fun z : (T.monadPow (d + 1)).obj (T.obj X) => μ.hom z)
        (powerPure_right_succ k R (d + 1) X a x)) ?_
      exact Eq.trans (ih j (T.obj X) (Fin.init a) lastFactor) htarget.symm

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
  rfl

end ModuleCat.RelativeTensorBar
