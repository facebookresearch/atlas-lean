/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

namespace MathlibExt.Complexity.SmallBias

open Finset
open scoped BigOperators

open Matrix

private lemma recover_moment {K I : Type*} [Field K] [CharP K 2] (x : I → K) (S : Finset I)
    (k : ℕ) (constant : (∑ _i ∈ S, (1 : K)) = 0)
    (odd : ∀ j < k / 2, (∑ i ∈ S, x i ^ (2 * j + 1)) = 0) :
    ∀ d < k, (∑ i ∈ S, x i^d) = 0 := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lt; by_cases z : d=0
    · simpa [z] using constant
    · rcases Nat.even_or_odd d with ⟨r,e⟩|⟨r,e⟩
      · have smaller : r < d := by omega
        have eq : d = r*2 := by omega
        simp_rw [eq,pow_mul, ← sum_pow_char]; rw [ih r smaller (by omega),zero_pow (by decide)]
      · have eq : d=2*r+1 := by omega
        rw [eq]; exact odd _ (by omega)

/-- **Odd moments suffice for a short-sum binary generator.**
For integers $\ell>0$ and $k\ge0$, there is a binary matrix with $2^\ell$
columns and $1+\ell\lfloor k/2\rfloor$ rows in which no nonempty choice of at most $k$
columns sums to zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition; Theorem 6.32, p. 154, treats $1\le k\le 2^\ell$ with $(k-1)\ell+1$ rows;
Exercise 6.27, p. 167, asks to show that deleting the rows of the nonzero even powers keeps
every nonempty sum of at most $k$ columns nonzero, and to deduce the smaller subspace in
Corollary 6.33 (pp. 154–155). The row count for every natural $k$, including $k=0$ and
$k>2^\ell$, is derived here. -/
theorem odd_moment_column_compression (l k : ℕ) (hl : 0 < l) :
    ∃ H : Matrix (Fin (1+l*(k/2))) (Fin (2^l)) (ZMod 2),
      ∀ S : Finset (Fin (2^l)), S.Nonempty → S.card ≤ k → (∑ j ∈ S, H.col j) ≠ 0 := by
  classical
  -- Witness: a constant row plus the binary coordinates of the odd powers below `k` in the
  -- field with `2^l` elements; even powers need no rows.
  let K := GaloisField 2 l; let _ := Fintype.ofFinite K
  let E := (Fintype.equivFinOfCardEq (show Fintype.card K = 2^l by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 l hl.ne')).symm
  let B := (Module.finBasisOfFinrankEq (ZMod 2) K (GaloisField.finrank 2 hl.ne')).equivFun
  let R := Option (Fin l × Fin (k/2))
  let idx : R ≃ Fin (1+l*(k/2)) := Fintype.equivFinOfCardEq
    (by simp [R,Fintype.card_prod,Nat.add_comm])
  let row (r : R) (i : Fin (2^l)) : ZMod 2 := match r with
    | none => 1
    | some (b,j) => B (E i ^ (2*j.val+1)) b
  let H : Matrix (Fin (1+l*(k/2))) (Fin (2^l)) (ZMod 2) := fun r i => row (idx.symm r) i
  refine ⟨H,?_⟩; intro S non num van
  have all (r : R) : ∑ i ∈ S, row r i = 0 := by
    have h := congrFun van (idx r); rw [Finset.sum_apply] at h
    change ∑ i ∈ S, row (idx.symm (idx r)) i = 0 at h; simpa using h
  have zero : (∑ _i ∈ S, (1 : K)) = 0 := by
    have h : (∑ _i ∈ S, (1:ZMod 2)) = 0 := all none
    simpa only [map_sum,map_one,map_zero] using congrArg (algebraMap (ZMod 2) K) h
  have odd (j) (hj : j < k/2) : (∑ i ∈ S, E i^(2*j+1)) = 0 := by
    apply B.injective; ext b
    simpa [row,map_sum,Finset.sum_apply] using all (some (b,⟨j,hj⟩))
  have moments := recover_moment E S k zero odd
  let e := (S.equivFinOfCardEq (rfl : S.card=S.card)).symm
  have inj : Function.Injective (fun j : Fin S.card => E (e j).val) :=
    E.injective.comp (Subtype.val_injective.comp e.injective)
  have nonsingular := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (v := fun _ => (1 : K)) inj (fun j => by
      simp only [one_mul]
      rw [Fintype.sum_equiv e _ (fun i : S => E i.val ^ j.val) (fun _ => rfl),
        sum_coe_sort S (fun a => E a ^ j.val)]
      exact moments _ (lt_of_lt_of_le j.isLt num))
  exact one_ne_zero (congrFun nonsingular ⟨0,card_pos.mpr non⟩)

end MathlibExt.Complexity.SmallBias
