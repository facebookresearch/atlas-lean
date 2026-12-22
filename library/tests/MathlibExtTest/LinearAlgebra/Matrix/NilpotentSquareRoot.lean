/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.NilpotentSquareRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.LinearAlgebra.Dimension.Constructions

open Module Module.End Matrix LinearMap
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

noncomputable section

-- Both lengths two or less: the paired presentation constructs a root even in characteristic two.
-- Choosing (2,2), (2,1), or (1,0) checks an equal pair, an unequal pair, or an unpaired singleton.
private abbrev Idx (a b : ℕ) := Σ _ : Fin 1, Fin a ⊕ Fin b
private abbrev pairedMatrix (a b : ℕ) : Matrix (Idx a b) (Idx a b) (ZMod 2) :=
  blockDiagonal' fun _ : Fin 1 => fromBlocks (jordanBlock a 0) 0 0 (jordanBlock b 0)

private lemma small_block_sq (m : ℕ) (hm : m ≤ 2) : (jordanBlock m (0 : ZMod 2)) ^ 2 = 0 := by
  interval_cases m
  · exact Subsingleton.elim _ _
  · ext i j; fin_cases i; fin_cases j; simp [pow_two, Matrix.mul_apply, jordanBlock_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_apply,
      Fin.sum_univ_two, jordanBlock_apply]

example (a b : ℕ) (ha : 0 < a) (hb : b ≤ a) (hab : a ≤ b + 1) (hsmall : a ≤ 2) :
    ∃ R : End (ZMod 2) (Idx a b → ZMod 2), R ^ 2 = (pairedMatrix a b).mulVecLin := by
  classical
  let v := Pi.basisFun (ZMod 2) (Idx a b)
  let T : End (ZMod 2) (Idx a b → ZMod 2) := (pairedMatrix a b).mulVecLin
  have hnil : T ^ 2 = 0 := by
    have hz : (pairedMatrix a b) ^ 2 = 0 := by
      rw [pairedMatrix, ← blockDiagonal'_pow]
      ext ⟨i, x⟩ ⟨j, y⟩
      obtain rfl : i = j := Subsingleton.elim _ _
      simp only [blockDiagonal'_apply_eq, Pi.pow_apply, fromBlocks_diagonal_pow,
        small_block_sq _ hsmall, small_block_sq _ (hb.trans hsmall)]
      cases x <;> cases y <;> rfl
    change (Matrix.toLin v v (pairedMatrix a b)) ^ 2 = 0
    rw [← Matrix.toLin_pow, hz, map_zero]
  refine (T.exists_sq_eq_iff_pairedJordanBlocks ⟨2, hnil⟩).mpr ?_
  refine ⟨1, fun _ => a, fun _ => b, v, fun _ => ⟨ha, hb, hab⟩, ?_⟩
  exact LinearMap.toMatrix_toLin v v (pairedMatrix a b)

-- The empty Jordan family is allowed; in dimension zero the zero map itself is a square root.
example {K : Type*} [Field K] :
    (0 : End K (Fin 0 → K)).HasPairedNilpotentJordanBlocks :=
  ((0 : End K (Fin 0 → K)).exists_sq_eq_iff_pairedJordanBlocks IsNilpotent.zero).mp ⟨0, by simp⟩

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma noRootOfRankTwo (T : End K V) (hn : IsNilpotent T)
    (hd : finrank K (range T) = 2) (hs : T ^ 2 ≠ 0) : ¬ ∃ R : End K V, R ^ 2 = T := by
  rintro ⟨R, rfl⟩
  have hi : Set.MapsTo R (range (R ^ 2)) (range (R ^ 2)) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨R x, rfl⟩
  have : FiniteDimensional K (range (R ^ 2)) := Module.finite_of_finrank_eq_succ hd
  obtain ⟨m, hm⟩ := End.isNilpotent.restrict hi hn.of_pow
  have hk := End.ker_pow_le_ker_pow_finrank (R.restrict hi) m
  rw [hm, ker_zero, hd, top_le_iff, ker_eq_top] at hk
  apply hs
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val (LinearMap.congr_fun hk ⟨(R ^ 2) x, ⟨x, rfl⟩⟩)

variable (K) (n : ℕ)

private def padPair : (K × K) →ₗ[K] Fin (n + 3) → K :=
  (fst K K K).vecCons ((snd K K K).vecCons 0)

private def middlePair : (Fin (n + 3) → K) →ₗ[K] K × K :=
  (proj (R := K) (0 : Fin (n + 2)).succ).prod (proj (0 : Fin (n + 1)).succ.succ)

/-- The coordinate shift `(x₀, x₁, x₂, …) ↦ (x₁, x₂, 0, …)`: a three-chain and `n` zero blocks. -/
private def shift : End K (Fin (n + 3) → K) := padPair K n ∘ₗ middlePair K n

private lemma shift_nilpotent : IsNilpotent (shift K n) := by
  refine ⟨3, LinearMap.ext fun x ↦ ?_⟩
  change Matrix.vecCons 0 (Matrix.vecCons 0 0) = (0 : Fin (n + 3) → K)
  simp

private lemma shift_noRoot : ¬ ∃ R : End K (Fin (n + 3) → K), R ^ 2 = shift K n := by
  apply noRootOfRankTwo
  · exact shift_nilpotent K n
  · have hs : Function.Surjective (middlePair K n) := by
      rintro ⟨a, b⟩
      exact ⟨Matrix.vecCons 0 (Matrix.vecCons a (Matrix.vecCons b 0)), rfl⟩
    have hi : Function.Injective (padPair K n) := by
      intro x y h
      exact Prod.ext (congrFun h 0) (congrFun h (0 : Fin (n + 2)).succ)
    rw [shift, range_comp_of_range_eq_top _ (range_eq_top.mpr hs), finrank_range_of_inj hi]
    simp
  · intro h
    exact one_ne_zero (show (1 : K) = 0 from congrFun (LinearMap.congr_fun h (fun _ ↦ 1)) 0)

-- Block sizes (3,1,1,1): ambient dimension six alone does not rule out index three.
example : ¬ (shift K 3).HasPairedNilpotentJordanBlocks := fun hp =>
  shift_noRoot K 3 (((shift K 3).exists_sq_eq_iff_pairedJordanBlocks (shift_nilpotent K 3)).2 hp)

-- Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed.,
-- [§8C, Exercise 1, p. 324](https://linear.axler.net/LADR4e.pdf#page=338), for this complex shift.
example : ¬ ∃ R : End ℂ (Fin 3 → ℂ), R ^ 2 = shift ℂ 0 := shift_noRoot ℂ 0
