/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CoppersmithWinograd
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# The Coppersmith–Winograd border rank theorem

This module proves `coppersmith_winograd_border_rank`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.CoppersmithWinogradBorderRankWanted

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

universe u v w x

/-- **Trilinear border rank at most `r`.** Let `F` be a field and `T : A → B → C → F` a
coefficient array. Then `T` has trilinear border rank at most `r` when there are a natural
number `h` and an array `S : A → B → C → F[ε]` of trilinear rank at most `r` over the
polynomial ring such that, for every `a`, `b` and `c`, the coefficients of `S a b c` vanish
below order `h` and the order-`h` coefficient equals `T a b c`. This is the `ε`-formalism for
border rank over an arbitrary field. -/
def HasTrilinearBorderRankAtMost {F : Type u} {A : Type v} {B : Type w} {C : Type x}
    [Field F] (T : A → B → C → F) (r : ℕ) : Prop :=
  ∃ h : ℕ, ∃ S : A → B → C → Polynomial F,
    HasTrilinearRankAtMost S r ∧
      ∀ a b c, (∀ i < h, (S a b c).coeff i = 0) ∧ (S a b c).coeff h = T a b c

/-- **Tensor border rank at most `r`.** Let `F` be a field, let `A` and `C` be finite types,
and let `T` be a trilinear tensor over `F` indexed by `A`, `B` and `C`. Then `T` has tensor
border rank at most `r` when its coefficient array has trilinear border rank at most `r`. -/
def HasTensorBorderRankAtMost {F : Type u} {A : Type v} {B : Type w} {C : Type x}
    [Field F] [Fintype A] [Fintype C] (T : TrilinearTensor F A B C) (r : ℕ) : Prop :=
  HasTrilinearBorderRankAtMost (trilinearTensorCoefficients F A B C T) r

/-- **Concise trilinear tensor.** Let `F` be a field and `T` a trilinear tensor over `F`
indexed by `Fin (q + 2)` in each factor, with coefficient array `t`. Then `T` is concise when
each of its three flattenings has full rank `q + 2`: the matrices over `F` with entries
`t a b c` read with rows indexed by one factor and columns by the product of the other two
factors. -/
def IsConcise {F : Type u} [Field F] {q : ℕ}
    (T : TrilinearTensor F (Fin (q + 2)) (Fin (q + 2)) (Fin (q + 2))) : Prop :=
  let t := trilinearTensorCoefficients F _ _ _ T
  Matrix.rank (fun (a : Fin (q + 2)) (bc : Fin (q + 2) × Fin (q + 2)) => t a bc.1 bc.2) =
    q + 2 ∧
  Matrix.rank (fun (b : Fin (q + 2)) (ac : Fin (q + 2) × Fin (q + 2)) => t ac.1 b ac.2) =
    q + 2 ∧
  Matrix.rank (fun (c : Fin (q + 2)) (ab : Fin (q + 2) × Fin (q + 2)) => t ab.1 ab.2 c) =
    q + 2

section Helpers

open Polynomial

variable {F : Type u} [Field F] {q : ℕ}

private theorem card_le_of_borderRank {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {T : A → B → C → F} {r : ℕ}
    (hT : HasTrilinearBorderRankAtMost T r)
    (hfull : Matrix.rank (fun (a : A) (bc : B × C) => T a bc.1 bc.2) = Fintype.card A) :
    Fintype.card A ≤ r := by
  classical
  obtain ⟨h, S, ⟨terms, hlength, heval⟩, hcoeff⟩ := hT
  let M : Matrix A (B × C) (Polynomial F) := fun a bc => S a bc.1 bc.2
  let L : Matrix A (Fin terms.length) (Polynomial F) := fun a i => (terms.get i).left a
  let R : Matrix (Fin terms.length) (B × C) (Polynomial F) :=
    fun i bc => (terms.get i).middle bc.1 * (terms.get i).right bc.2
  have hfactor : M = L * R := by
    apply Matrix.ext
    intro a bc
    change S a bc.1 bc.2 = _
    rw [heval, Matrix.mul_apply]
    conv_lhs => rw [← List.ofFn_get terms, List.map_ofFn, List.sum_ofFn]
    simp [L, R, RankOneTrilinearTerm.eval, mul_assoc]
  -- Divide out the common power before specializing the polynomial matrix.
  have hdvd (a : A) (bc : B × C) : (X : Polynomial F) ^ h ∣ M a bc :=
    X_pow_dvd_iff.mpr (hcoeff a bc.1 bc.2).1
  choose entry hentry using hdvd
  let N : Matrix A (B × C) (Polynomial F) := entry
  have hscale : M = (X : Polynomial F) ^ h • N := Matrix.ext hentry
  let P : Matrix A (B × C) F := fun a bc => T a bc.1 bc.2
  let ev : Polynomial F →+* F := evalRingHom 0
  have hspecialize : N.map ev = P := by
    ext a bc
    change (entry a bc).eval 0 = T a bc.1 bc.2
    rw [← coeff_zero_eq_eval_zero, ← coeff_X_pow_mul (entry a bc) h 0, zero_add, ← hentry]
    exact (hcoeff a bc.1 bc.2).2
  -- Lift a right inverse of the specialization to find a nonsingular square product.
  have hsurj := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (show P.rank = _ from hfull)
  choose column hcolumn using fun a : A => hsurj (fun i => (1 : Matrix A A F) i a)
  let D : Matrix (B × C) A F := fun bc a => column a bc
  have hright : P * D = 1 := by
    ext i j
    exact congrFun (hcolumn j) i
  have hdet : (N * D.map Polynomial.C).det ≠ 0 := by
    intro hz
    have hmap : (N * D.map Polynomial.C).map ev = 1 := by
      rw [Matrix.map_mul, hspecialize, ← hright]
      congr 1
      ext i j
      exact eval_C
    have he := congrArg ev hz
    rw [ev.map_det] at he
    change ((N * D.map Polynomial.C).map ev).det = ev 0 at he
    rw [hmap, Matrix.det_one, ev.map_zero] at he
    exact one_ne_zero he
  calc
    Fintype.card A = (N * D.map Polynomial.C).rank := (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ N.rank := Matrix.rank_mul_le_left _ _
    _ = M.rank := by
      rw [hscale, Matrix.rank_smul_of_mem_nonZeroDivisors]
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ X_ne_zero)
    _ ≤ L.rank := hfactor ▸ Matrix.rank_mul_le_left L R
    _ ≤ terms.length := by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width L
    _ ≤ r := hlength

private def delta (i a : Fin (q + 2)) : F :=
  if a = i then 1 else 0

private def middle (a : Fin (q + 2)) : F :=
  if 0 < a.val ∧ a.val ≤ q then 1 else 0

private def diagonal (a b : Fin (q + 2)) : F :=
  if a = b then middle a else 0

private theorem diagonal_comm (a b : Fin (q + 2)) : diagonal (F := F) a b = diagonal b a := by
  by_cases hab : a = b
  · rw [hab]
  · simp [diagonal, hab, Ne.symm hab]

private theorem sum_delta (a : Fin (q + 2)) :
    (∑ i : Fin q, delta i.castSucc.succ a) = middle (F := F) a := by
  by_cases ha : 0 < a.val ∧ a.val ≤ q
  · let j : Fin q := ⟨a.val - 1, by omega⟩
    have hj : j.castSucc.succ = a := Fin.ext (by simp [j]; omega)
    rw [Finset.sum_eq_single j]
    · simp [delta, hj, middle, ha]
    · intro i _ hij
      have hi : i.castSucc.succ ≠ a := by
        rw [← hj]
        exact fun e => hij (Fin.castSucc_injective _ (Fin.succ_injective _ e))
      simp [delta, Ne.symm hi]
    · simp
  · rw [middle, ite_eq_right ha]
    apply Finset.sum_eq_zero
    intro i _
    have hi : i.castSucc.succ ≠ a := by
      intro e
      apply ha
      rw [← e]
      exact ⟨Nat.zero_lt_succ _, i.isLt⟩
    simp [delta, Ne.symm hi]

private theorem sum_delta_mul (a b : Fin (q + 2)) :
    (∑ i : Fin q, delta i.castSucc.succ a * delta i.castSucc.succ b) =
      diagonal (F := F) a b := by
  by_cases hab : a = b
  · subst b
    rw [diagonal, ite_eq_left rfl, ← sum_delta]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : a = i.castSucc.succ <;> simp [delta, h]
  · rw [diagonal, ite_eq_right hab]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : a = i.castSucc.succ
    · simp [delta, h, show b ≠ i.castSucc.succ from fun e => hab (h.trans e.symm)]
    · simp [delta, h]

private theorem cw_coeff (hq : 0 < q) (a b c : Fin (q + 2)) :
    trilinearTensorCoefficients F _ _ _ (coppersmithWinogradTensor F q hq) a b c =
      delta 0 a * diagonal b c + delta 0 b * diagonal a c +
      delta 0 c * diagonal a b + delta (Fin.last (q + 1)) a * delta 0 b * delta 0 c +
      delta 0 a * delta (Fin.last (q + 1)) b * delta 0 c +
      delta 0 a * delta 0 b * delta (Fin.last (q + 1)) c := by
  rw [coppersmithWinogradTensor_coefficients]
  simp only [delta, diagonal, middle, mul_ite, mul_zero, mul_one, ← ite_and,
    and_assoc, and_left_comm, and_comm]
  ring

private theorem cw_concise (F : Type u) [Field F] (hq : 0 < q) :
    IsConcise (coppersmithWinogradTensor F q hq) := by
  let t := trilinearTensorCoefficients F _ _ _ (coppersmithWinogradTensor F q hq)
  let M : Matrix (Fin (q + 2)) (Fin (q + 2) × Fin (q + 2)) F := fun a bc => t a bc.1 bc.2
  let l := Fin.last (q + 1)
  -- The columns indexed by these pairs form an identity submatrix.
  let col (i : Fin (q + 2)) : Fin (q + 2) × Fin (q + 2) :=
    (0, if i = 0 then l else if i = l then 0 else i)
  have hl : l ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [l, Fin.val_last] at hv
  have hmid (i : Fin (q + 2)) (h0 : i ≠ 0) (hlast : i ≠ l) :
      0 < i.val ∧ i.val ≤ q := by
    have hv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
    have hvl : i.val ≠ q + 1 := fun h => hlast (Fin.ext h)
    have := i.isLt
    omega
  have hselect : M.submatrix id col = 1 := by
    ext a i
    change t a 0 (col i).2 = _
    rw [Matrix.one_apply]
    simp only [t, cw_coeff]
    by_cases h0 : i = 0
    · subst i
      by_cases ha : a = l <;> simp [col, delta, diagonal, middle, ha, l, hl, Ne.symm hl]
    · by_cases hlast : i = l
      · subst i
        by_cases ha : a = 0 <;> simp [col, delta, diagonal, middle, ha, l, hl, Ne.symm hl]
      · by_cases hai : a = i
        · subst a
          simp [col, delta, diagonal, middle, h0, hlast, hmid i h0 hlast, Ne.symm h0]
        · have hi : i ≠ Fin.last (q + 1) := hlast
          simp [col, delta, diagonal, h0, hlast, hi, hai, Ne.symm h0]
  have hrank : M.rank = q + 2 := by
    have h := Matrix.rank_submatrix_le M id col
    rw [hselect, Matrix.rank_one, Fintype.card_fin] at h
    exact le_antisymm (by simpa using Matrix.rank_le_card_height M) h
  have hswap (a b c : Fin (q + 2)) : t b a c = t a b c := by
    simp only [t, cw_coeff, diagonal_comm b a]
    ring
  have hrotate (a b c : Fin (q + 2)) : t b c a = t a b c := by
    simp only [t, cw_coeff, diagonal_comm b a, diagonal_comm c a]
    ring
  have hm : (fun (b : Fin (q + 2)) (ac : Fin (q + 2) × Fin (q + 2)) =>
      t ac.1 b ac.2) = M := funext fun b => funext fun ac => hswap b ac.1 ac.2
  have hc : (fun (c : Fin (q + 2)) (ab : Fin (q + 2) × Fin (q + 2)) =>
      t ab.1 ab.2 c) = M := funext fun c => funext fun ab => hrotate c ab.1 ab.2
  exact ⟨hrank, hm ▸ hrank, hc ▸ hrank⟩

private noncomputable def perturb (d : ℕ) (z x : F) : Polynomial F :=
  Polynomial.C z + Polynomial.C x * X ^ d

private theorem perturb_product (d : ℕ) (a b c x y z : F) :
    perturb d a x * perturb d b y * perturb d c z =
      Polynomial.C (a * b * c) +
      Polynomial.C (x * b * c + y * a * c + z * a * b) * X ^ d +
      Polynomial.C (x * y * c + x * z * b + y * z * a) * X ^ (2 * d) +
      Polynomial.C (x * y * z) * X ^ (3 * d) := by
  simp only [perturb, map_add, map_mul, pow_mul]
  ring

private theorem cw_upper (F : Type u) [Field F] (hq : 0 < q) :
    HasTensorBorderRankAtMost (coppersmithWinogradTensor F q hq) (q + 2) := by
  classical
  let l := Fin.last (q + 1)
  let v (d : ℕ) (f : Fin (q + 2) → F) a := perturb d (delta 0 a) (f a)
  let mk (p : Polynomial F) (d : ℕ) (f : Fin (q + 2) → F) :
      RankOneTrilinearTerm (Polynomial F) (Fin (q + 2)) (Fin (q + 2)) (Fin (q + 2)) :=
    ⟨fun a => p * v d f a, v d f, v d f⟩
  -- The two additional summands cancel the coefficients in degrees zero through two.
  let terms := mk (-1) 2 middle :: mk (1 - Polynomial.C (q : F) * X) 3 (delta l) ::
    (Finset.univ : Finset (Fin q)).toList.map (fun i => mk X 1 (delta i.castSucc.succ))
  let S (a b c : Fin (q + 2)) : Polynomial F :=
    (terms.map fun term => RankOneTrilinearTerm.eval term a b c).sum
  refine ⟨3, S, ⟨terms, by simp [terms], fun _ _ _ => rfl⟩, ?_⟩
  intro a b c
  have hS : S a b c =
      (∑ i : Fin q, X * (v 1 (delta i.castSucc.succ) a *
        v 1 (delta i.castSucc.succ) b * v 1 (delta i.castSucc.succ) c)) -
      (v 2 middle a * v 2 middle b * v 2 middle c) +
      (v 3 (delta l) a * v 3 (delta l) b * v 3 (delta l) c) -
      Polynomial.C (q : F) * (X * (v 3 (delta l) a * v 3 (delta l) b * v 3 (delta l) c)) := by
    simp only [S, terms, List.map_cons, List.sum_cons, List.map_map, Finset.sum_map_toList,
      Function.comp_apply, RankOneTrilinearTerm.eval, mk, mul_assoc]
    ring
  have linearSum (x y z : Fin (q + 2)) :
      (∑ i : Fin q, delta i.castSucc.succ x * delta 0 y * delta 0 z) =
        (middle x : F) * delta 0 y * delta 0 z := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_delta]
  have quadraticSum (x y z : Fin (q + 2)) :
      (∑ i : Fin q, delta i.castSucc.succ x * delta i.castSucc.succ y * delta 0 z) =
        (diagonal x y : F) * delta 0 z := by
    rw [← Finset.sum_mul, sum_delta_mul]
  constructor
  · intro n hn
    rw [hS]
    interval_cases n <;>
      simp only [coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_mul_zero,
        coeff_X_mul, v, perturb_product, coeff_C] <;>
      norm_num [Finset.sum_add_distrib, linearSum, coeff_X]
  · rw [hS, cw_coeff]
    simp only [coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_mul,
      v, perturb_product, coeff_C]
    norm_num [Finset.sum_add_distrib, quadraticSum, coeff_X, l]
    ring

end Helpers

/-- **The Coppersmith–Winograd tensor has border rank `q + 2`.** For every field `F` and every
positive integer `q`, the Coppersmith–Winograd tensor `CW_q` over `F` has tensor border rank at most
`q + 2` (in the formal polynomial sense of `HasTensorBorderRankAtMost`). Moreover, no concise tensor
in `(F^{q+2})^{⊗ 3}` has border rank less than `q + 2`: every concise trilinear tensor indexed by
`Fin (q + 2)` in each factor has tensor border rank not at most `q + 1`. The tensor `CW_q` itself is
concise, and in particular its tensor border rank is not at most `q + 1`.

Source: D. Coppersmith and S. Winograd, *Matrix multiplication via arithmetic progressions*,
Journal of Symbolic Computation 9 (1990), 251–280. -/
public theorem coppersmith_winograd_border_rank :
    ∀ (F : Type u) [Field F] (q : ℕ) (hq : 0 < q),
      HasTensorBorderRankAtMost (coppersmithWinogradTensor F q hq) (q + 2) ∧
        ¬ HasTensorBorderRankAtMost (coppersmithWinogradTensor F q hq) (q + 1) ∧
        (∀ T : TrilinearTensor F (Fin (q + 2)) (Fin (q + 2)) (Fin (q + 2)),
          IsConcise T → ¬ HasTensorBorderRankAtMost T (q + 1)) ∧
        IsConcise (coppersmithWinogradTensor F q hq)
    := by
  intro F _ q hq
  have concise := cw_concise F hq
  have lower (T : TrilinearTensor F (Fin (q + 2)) (Fin (q + 2)) (Fin (q + 2)))
      (hT : IsConcise T) : ¬ HasTensorBorderRankAtMost T (q + 1) := by
    intro h
    have hr := card_le_of_borderRank h (by simpa only [Fintype.card_fin] using hT.1)
    simp only [Fintype.card_fin] at hr
    omega
  exact ⟨cw_upper F hq, lower _ concise, lower, concise⟩

end Cslib.CoppersmithWinogradBorderRankWanted
