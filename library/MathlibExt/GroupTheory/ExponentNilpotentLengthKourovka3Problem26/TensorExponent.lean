/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.FinCases

/-!
# Exponent of an affine tensor action over the field of three elements

A swap of two tensor factors can double the order of a linear map. Here the two signs
from the exchanged factors cancel. Adding translations does not increase the exponent
bound either: in homogeneous coordinates the dimension is only nine.
-/

open Module

namespace MathlibExt.GroupTheory.AffineTensor

local notation "K" => ZMod 3
local notation "E" => Fin 2 → K
local notation "M" => Matrix (Fin 2) (Fin 2) K
local notation "V" => (Fin 3 → Fin 2) → K
local notation "U" => V × K

/-- Coordinates of the pure tensor of three vectors in the plane over `ZMod 3`. -/
@[expose] public def pureTensor (x : Fin 3 → E) : V := fun i => ∏ j, x j (i j)

/-- On the tensor cube of the plane over `ZMod 3` with one extra coordinate, two linear
endomorphisms agree at height zero if they agree there on every pure tensor. -/
public lemma eq_on_plane {f g : End K U}
    (h : ∀ x, f (pureTensor x, 0) = g (pureTensor x, 0)) (v : V) : f (v, 0) = g (v, 0) := by
  let ι := LinearMap.inl K V K
  suffices f.comp ι = g.comp ι from LinearMap.congr_fun this v
  apply (Pi.basisFun K (Fin 3 → Fin 2)).ext
  intro i
  have he : pureTensor (fun j => Pi.single (i j) 1) = Pi.single i 1 := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [pureTensor]
    rw [Pi.single_eq_of_ne hk]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne hj _)
  rw [Pi.basisFun_apply, ← he]
  exact h (fun j => Pi.single (i j) 1)

-- Check the 81 possible arrays of entries, avoiding any enumeration of the tensor group.
private lemma pow_twelve {A : M} (h : IsUnit A) : A ^ 12 = 1 ∨ A ^ 12 = -1 := by
  have signs : ∀ a b c d : K, a * d - b * c ≠ 0 →
      (!![a, b; c, d] : M) ^ 12 = 1 ∨ (!![a, b; c, d] : M) ^ 12 = -1 := by decide +kernel
  have hd := (Matrix.isUnit_iff_isUnit_det A).mp h |>.ne_zero
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.eta_fin_two A]
  exact signs _ _ _ _ hd

private lemma swap_signs (D : Fin 3 → M) (hD : ∀ j, IsUnit (D j))
    (σ : Equiv.Perm (Fin 3)) (hs : ∀ j, σ (σ j) = j) (x : Fin 3 → E) :
    pureTensor (fun j => ((D j * D (σ j)) ^ 36).mulVec (x j)) = pureTensor x := by
  let F := fun j => (D j * D (σ j)) ^ 36
  let s := fun j => F j 0 0
  have sign (j) : F j = 1 ∨ F j = -1 := by
    unfold F
    rw [show 36 = 12 * 3 by rfl, pow_mul]
    rcases pow_twelve ((hD j).mul (hD (σ j))) with e | e <;> simp [e, pow_succ]
  -- The products around a two-cycle are conjugate, so their scalar signs coincide.
  have pair (j) : F (σ j) = F j := by
    apply (hD j).mul_right_inj.mp
    have he : D j * F (σ j) = F j * D j := by
      unfold F
      rw [hs, mul_pow_mul]
    rw [he]
    rcases sign j with e | e <;> simp [e]
  have cancel : ∏ j, s j = 1 := by
    refine Finset.prod_ninvolution σ ?_ ?_ (fun _ => Finset.mem_univ _) hs
    · intro j
      unfold s
      rw [pair]
      rcases sign j with e | e <;> simp [e]
    · intro j hj he
      apply hj
      unfold s F
      rw [he, ← sq, ← pow_mul, show 2 * 36 = 12 * 6 by rfl, pow_mul]
      rcases pow_twelve (hD j) with e | e <;> simp [e, pow_succ]
  have act (j) : (F j).mulVec (x j) = s j • x j := by
    unfold s
    rcases sign j with e | e <;> simp [e, Matrix.neg_mulVec]
  funext i
  change ∏ j, (F j).mulVec (x j) (i j) = ∏ j, x j (i j)
  simp only [act, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, cancel, one_mul]

private lemma permutation_cases (σ : Equiv.Perm (Fin 3)) :
    (∀ j, σ (σ j) = j) ∨ ∀ j, σ (σ (σ j)) = j := by
  have table : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      let t := ![a, b, c]
      (∀ j, t (t j) = j) ∨ ∀ j, t (t (t j)) = j := by decide +kernel
  have he : ![σ 0, σ 1, σ 2] = ⇑σ := by funext j; fin_cases j <;> rfl
  have h := table (σ 0) (σ 1) (σ 2) (by simp) (by simp) (by simp)
  simpa only [he] using h

private lemma diagonal_pow (f : End K U) (D : Fin 3 → M)
    (hf : ∀ x, f (pureTensor x, 0) = (pureTensor (fun j => (D j).mulVec (x j)), 0))
    (n : ℕ) (x : Fin 3 → E) :
    (f ^ n) (pureTensor x, 0) = (pureTensor (fun j => (D j ^ n).mulVec (x j)), 0) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ', mul_apply_eq_comp, ih, hf, Matrix.mulVec_mulVec]

private lemma pow_on_plane (f : End K U) (D : Fin 3 → M) (hD : ∀ j, IsUnit (D j))
    (σ : Equiv.Perm (Fin 3))
    (hf : ∀ x, f (pureTensor x, 0) = (pureTensor (fun j => (D j).mulVec (x (σ j))), 0))
    (v : V) : (f ^ 72) (v, 0) = (v, 0) := by
  suffices ∀ x, (f ^ 72) (pureTensor x, 0) = (pureTensor x, 0) from
    eq_on_plane (g := 1) this v
  intro x
  rcases permutation_cases σ with hs | hs
  · let A := fun j => D j * D (σ j)
    have ha (y) : (f ^ 2) (pureTensor y, 0) = (pureTensor (fun j => (A j).mulVec (y j)), 0) := by
      simp only [sq, mul_apply_eq_comp, hf, Matrix.mulVec_mulVec, hs, A]
    rw [show 72 = 2 * 36 by rfl, pow_mul, diagonal_pow _ A ha, swap_signs D hD σ hs]
  · let A := fun j => D j * (D (σ j) * D (σ (σ j)))
    have ha (y) : (f ^ 3) (pureTensor y, 0) = (pureTensor (fun j => (A j).mulVec (y j)), 0) := by
      simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, hf, Matrix.mulVec_mulVec, hs, A]
    have hA (j) : A j ^ 24 = 1 := by
      have hu : IsUnit (A j) := (hD j).mul ((hD _).mul (hD _))
      rw [show 24 = 12 * 2 by rfl, pow_mul]
      rcases pow_twelve hu with e | e <;> simp [e]
    rw [show 72 = 3 * 24 by rfl, pow_mul, diagonal_pow _ A ha]
    simp only [hA, Matrix.one_mulVec]

-- In characteristic three, f^72 - 1 is the ninth power of f^8 - 1. If this is
-- nilpotent, the dimension bound already forces the ninth power to vanish.
private lemma collapse (f : End K U) (h : (f ^ 72 - 1) ^ 2 = 0) : f ^ 72 = 1 := by
  have hd : finrank K U = 9 := by
    rw [finrank_prod, finrank_self, finrank_pi]
    simp
  have : CharP (End K U) 3 := charP_of_injective_algebraMap (algebraMap K (End K U)).injective 3
  have frob : (f ^ 8 - 1) ^ 9 = f ^ 72 - 1 := by
    rw [show 9 = 3 ^ 2 by rfl, sub_pow_char_pow_of_commute 3 2 (Commute.one_right _),
      ← pow_mul, one_pow, show 8 * 3 ^ 2 = 72 by rfl]
  rw [← frob, ← pow_mul] at h
  have hk := End.ker_pow_eq_ker_pow_finrank_of_le (f := (f ^ 8 - 1 : End K U))
    (m := 9 * 2) (show finrank K U ≤ 9 * 2 by omega)
  rw [hd, h, frob, LinearMap.ker_zero] at hk
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp hk.symm)

/-- A linear endomorphism of the tensor cube of the plane over `ZMod 3` with one extra
coordinate has 72nd power one if it preserves that coordinate and acts at height zero
on pure tensors by permuting the three slots and applying an invertible matrix in each slot. -/
public lemma pow_eq_one (f : End K U) (h : ∀ u, (f u).2 = u.2)
    (D : Fin 3 → M) (hD : ∀ j, IsUnit (D j)) (σ : Equiv.Perm (Fin 3))
    (hf : ∀ x, f (pureTensor x, 0) = (pureTensor (fun j => (D j).mulVec (x (σ j))), 0)) :
    f ^ 72 = 1 := by
  have height (n : ℕ) (u : U) : ((f ^ n) u).2 = u.2 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, h, ih]
  apply collapse
  refine LinearMap.ext fun u => ?_
  rw [sq, mul_apply_eq_comp]
  have he : (f ^ 72 - 1 : End K U) u = (((f ^ 72 - 1 : End K U) u).1, 0) := by
    refine Prod.ext rfl ?_
    simp [height]
  rw [he, LinearMap.sub_apply, pow_on_plane f D hD σ hf, one_apply_eq_self, sub_self]
  rfl

end MathlibExt.GroupTheory.AffineTensor
