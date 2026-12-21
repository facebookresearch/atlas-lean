/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.UnshuffleCoordinates
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Tactic.FinCases
public import Lean.Elab.Tactic.Omega

/-!
# The signed degree-two unshuffle

There are exactly two `(1,1)` shuffles. Their signs are one and minus
one. Applying the existing unshuffle generator formula and the native
degree-one equivalences therefore sends `x∧y` to `x⊗y−y⊗x` in the
ordinary tensor square. Naturality comes from the unshuffle and the
degree-one equivalences.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN

namespace exteriorPower

open scoped TensorProduct
open AlgebraicTopology.EilenbergZilber

private def straightShuffle : Shuffle 1 1 where
  perm := Equiv.refl (Fin 2)
  isShuffle := by
    constructor
    · intro i j hij
      have h : i = j := Subsingleton.elim _ _
      subst j
      exact False.elim ((lt_irrefl i) hij)
    · intro i j hij
      have h : i = j := Subsingleton.elim _ _
      subst j
      exact False.elim ((lt_irrefl i) hij)

private def reverseShuffle : Shuffle 1 1 where
  perm := Equiv.swap (0 : Fin 2) 1
  isShuffle := by
    constructor
    · intro i j hij
      have h : i = j := Subsingleton.elim _ _
      subst j
      exact False.elim ((lt_irrefl i) hij)
    · intro i j hij
      have h : i = j := Subsingleton.elim _ _
      subst j
      exact False.elim ((lt_irrefl i) hij)

private theorem straight_ne_reverse : straightShuffle ≠ reverseShuffle := by
  intro h
  have e := congrArg (fun s : Shuffle 1 1 => s.perm 0) h
  simp [straightShuffle, reverseShuffle] at e

private theorem shuffle_one_one_cases (s : Shuffle 1 1) :
    s = straightShuffle ∨ s = reverseShuffle := by
  by_cases h₀ : s.perm 0 = 0
  · have hn : s.perm 1 ≠ 0 := by
      intro h
      have e := s.perm.injective (h.trans h₀.symm)
      exact (by decide : (1 : Fin 2) ≠ 0) e
    have h₁ : s.perm 1 = 1 := by omega
    left
    apply Shuffle.ext
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa [straightShuffle] using h₀
    · simpa [straightShuffle] using h₁
  · have h₀' : s.perm 0 = 1 := by omega
    have hn : s.perm 1 ≠ 1 := by
      intro h
      have e := s.perm.injective (h.trans h₀'.symm)
      exact (by decide : (1 : Fin 2) ≠ 0) e
    have h₁ : s.perm 1 = 0 := by omega
    right
    apply Shuffle.ext
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa [reverseShuffle] using h₀'
    · simpa [reverseShuffle] using h₁

private theorem univ_shuffle_one_one : (Finset.univ : Finset (Shuffle 1 1)) =
    {straightShuffle, reverseShuffle} := by
  classical
  ext s
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact shuffle_one_one_cases s

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]

/-- The two signed shuffles give the ordinary alternating sum of the two degree-one factors.

\(\Delta_{1,1}(x\wedge y)=\iota_1(x)\otimes\iota_1(y)
-\iota_1(y)\otimes\iota_1(x)\).

Source: derived here. -/
theorem unshuffle_one_one_ιMulti (v : Fin 2 → M) :
    unshuffle R M 1 1 (ιMulti R 2 v) =
      ιMulti R 1 (fun _ => v 0) ⊗ₜ[R] ιMulti R 1 (fun _ => v 1) -
        ιMulti R 1 (fun _ => v 1) ⊗ₜ[R] ιMulti R 1 (fun _ => v 0) := by
  classical
  have h₀₀ : (fun i : Fin 1 => v (straightShuffle.perm (Fin.castAdd 1 i))) =
      (fun _ : Fin 1 => v 0) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have h₀₁ : (fun i : Fin 1 => v (straightShuffle.perm (Fin.natAdd 1 i))) =
      (fun _ : Fin 1 => v 1) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have h₁₀ : (fun i : Fin 1 => v (reverseShuffle.perm (Fin.castAdd 1 i))) =
      (fun _ : Fin 1 => v 1) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [reverseShuffle]
  have h₁₁ : (fun i : Fin 1 => v (reverseShuffle.perm (Fin.natAdd 1 i))) =
      (fun _ : Fin 1 => v 0) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [reverseShuffle]
  have hs₀ : Equiv.Perm.sign straightShuffle.perm = 1 :=
    Equiv.Perm.sign_refl (α := Fin 2)
  have hs₁ : Equiv.Perm.sign reverseShuffle.perm = -1 := by
    exact Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
  rw [unshuffle_apply_ιMulti_shuffles]
  rw [univ_shuffle_one_one, Finset.sum_pair straight_ne_reverse]
  rw [h₀₀, h₀₁, h₁₀, h₁₁, hs₀, hs₁, one_smul, Units.neg_smul, one_smul]
  exact (sub_eq_add_neg _ _).symm

/-- The degree-one equivalences transport the signed unshuffle to the ordinary tensor square.

\(\delta:\bigwedge_R^2M\to M\otimes_RM\).

Source: derived here. -/
def twoTensorUnshuffle : ⋀[R]^2 M →ₗ[R] M ⊗[R] M :=
  (TensorProduct.map (oneEquiv R M).toLinearMap (oneEquiv R M).toLinearMap).comp
    (unshuffle R M 1 1)

/-- A degree-two wedge generator maps to its signed tensor difference.

\(\delta(x\wedge y)=x\otimes y-y\otimes x\).

Source: derived here. -/
theorem twoTensorUnshuffle_ιMulti (v : Fin 2 → M) :
    twoTensorUnshuffle R M (ιMulti R 2 v) = v 0 ⊗ₜ[R] v 1 - v 1 ⊗ₜ[R] v 0 := by
  rw [twoTensorUnshuffle, LinearMap.comp_apply, unshuffle_one_one_ιMulti, map_sub]
  simp only [TensorProduct.map_tmul, oneEquiv_ιMulti]

variable {N : Type uN} [AddCommGroup N] [Module R N]

/-- The signed tensor inclusion commutes with the exterior and tensor maps of a linear map.

\((f\otimes f)\circ\delta_M=\delta_N\circ\bigwedge^2f\).

Source: derived here. -/
theorem twoTensorUnshuffle_naturality (f : M →ₗ[R] N) :
    (TensorProduct.map f f).comp (twoTensorUnshuffle R M) =
      (twoTensorUnshuffle R N).comp (map 2 f) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change TensorProduct.map f f (twoTensorUnshuffle R M (ιMulti R 2 v)) =
    twoTensorUnshuffle R N (map 2 f (ιMulti R 2 v))
  simp only [twoTensorUnshuffle_ιMulti, map_sub, TensorProduct.map_tmul, map_apply_ιMulti]

end exteriorPower
