/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_LanglandsTunnell_ncard_charpoly_coeff_pair_eq_ncard_symm_pair_
of_finrank_eq_three.lean`
and
`P2M/Sol/S_LanglandsTunnell_ncard_charpoly_coeff_pair_eq_ncard_symm_pair_of_finrank_eq_three.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style; several private proofs have
since been shortened, some using Mathlib lemmas.
-/

module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic

@[expose] public section

open Finset

namespace CubicPairCount

section Counting

variable {F : Type*} [Field F]

private def sigma3 (r : F × F × F) : F × F × F :=
  (r.1 + r.2.1 + r.2.2, r.1 * r.2.1 + r.2.1 * r.2.2 + r.2.2 * r.1, r.1 * r.2.1 * r.2.2)

private def mulLin (p : F × F × F) : F × F × F := (p.1 + p.2.1, p.2.2 + p.1 * p.2.1, p.1 * p.2.2)

private def cube (a : F) : F × F × F := (3 * a, 3 * a ^ 2, a ^ 3)

private def IsRoot (e : F × F × F) (a : F) : Prop := a ^ 3 - e.1 * a ^ 2 + e.2.1 * a - e.2.2 = 0

private def cofactor (e : F × F × F) (a : F) : F × F := (e.1 - a, e.2.1 - a * (e.1 - a))

/-- Over a field, the first two components of `mulLin p` are those of `e` exactly when the last two
components of `p` are `cofactor e p.1`. -/
private theorem mulLin_pair_iff (e p : F × F × F) :
    (mulLin p).1 = e.1 ∧ (mulLin p).2.1 = e.2.1 ↔ p.2 = cofactor e p.1 := by
  simp only [mulLin, cofactor, Prod.ext_iff]
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨by linear_combination h1, by linear_combination h2 - p.1 * h1⟩
  · exact ⟨by linear_combination h1, by linear_combination h2 + p.1 * h1⟩

/-- For `a` and `b` in a field, `b` is a root of `cube a` exactly when `b = a`. -/
private theorem isRoot_cube_iff (a b : F) : IsRoot (cube a) b ↔ b = a := by
  rw [← sub_eq_zero (a := b), ← pow_eq_zero_iff three_ne_zero]
  simp only [IsRoot, cube]
  constructor <;> intro h <;> linear_combination h

private theorem isRoot_iff_of_isRoot {e : F × F × F} {a : F} (ha : IsRoot e a) (b : F) :
    IsRoot e b ↔ b = a ∨ b ^ 2 - (cofactor e a).1 * b + (cofactor e a).2 = 0 := by
  rw [← sub_eq_zero (a := b), ← mul_eq_zero]
  simp only [IsRoot, cofactor] at ha ⊢
  constructor <;> intro h
  · linear_combination h - ha
  · linear_combination h + ha

/-- Over a field, `(α, β, γ)` has elementary symmetric functions `e` exactly when `α` is a root of
`e`, `β` is a root of the quadratic with coefficients `cofactor e α`, and `γ` is the first
component of `cofactor e α` minus `β`. -/
private theorem sigma3_eq_iff {e : F × F × F} (α β γ : F) :
    sigma3 (α, β, γ) = e ↔ IsRoot e α ∧ β ^ 2 - (cofactor e α).1 * β + (cofactor e α).2 = 0 ∧
      γ = (cofactor e α).1 - β := by
  constructor
  · rintro rfl
    simp only [IsRoot, sigma3, cofactor]
    exact ⟨by ring, by ring, by ring⟩
  · simp only [sigma3, cofactor, IsRoot, Prod.ext_iff]
    rintro ⟨h0, h1, rfl⟩
    exact ⟨by ring, by linear_combination -h1, by linear_combination h0 - α * h1⟩

private theorem isRoot_sigma3_iff (α β γ x : F) : IsRoot (sigma3 (α, β, γ)) x ↔ x = α ∨ x = β ∨ x
    = γ := by
  rw [← sub_eq_zero (a := x), ← sub_eq_zero (a := x), ← sub_eq_zero (a := x), ← mul_eq_zero,
    ← mul_eq_zero]
  simp only [IsRoot, sigma3]
  constructor <;> intro h <;> linear_combination h

private noncomputable def cubicPoly (e : F × F × F) : Polynomial F :=
  Polynomial.X ^ 3 - Polynomial.C e.1 * Polynomial.X ^ 2 + Polynomial.C e.2.1 * Polynomial.X -
      Polynomial.C e.2.2

/-- For a field `F` and a finite field `K` that is an `F`-algebra, at most three elements of `K`
are roots of `cubicPoly e`. -/
private theorem card_roots_cubicPoly_le_three {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra F K] (e : F × F × F) :
    (univ.filter fun y : K => Polynomial.aeval y (cubicPoly e) = 0).card ≤ 3 := by
  have hdeg : (cubicPoly e).natDegree = 3 := by unfold cubicPoly; compute_degree!
  have hne : cubicPoly e ≠ 0 := by intro h; simp [h] at hdeg
  have h := (cubicPoly e).ncard_rootSet_le K
  rw [hdeg] at h
  rw [← Set.ncard_coe_finset]
  convert h
  ext y
  simp [Polynomial.mem_rootSet, hne]

variable [Fintype F] [DecidableEq F]

private scoped instance (e : F × F × F) (a : F) : Decidable (IsRoot e a) := by
  unfold IsRoot
  infer_instance

private def rootCount (e : F × F × F) : ℕ := (univ.filter fun a : F => IsRoot e a).card

private def tripleCount (e : F × F × F) : ℕ := (univ.filter fun r : F × F × F => sigma3 r = e).card

private def cubeCount (e : F × F × F) : ℕ := (univ.filter fun a : F => cube a = e).card

private def rootlessCount (e : F × F × F) : ℕ := if rootCount e = 0 then 1 else 0

private theorem card_mulLin_fibre (e : F × F × F) :
    (univ.filter fun p : F × F × F => mulLin p = e).card = rootCount e := by
  have h (p : F × F × F) : mulLin p = e ↔ IsRoot e p.1 ∧ p.2 = cofactor e p.1 := by
    rw [Prod.ext_iff, Prod.ext_iff, ← and_assoc, mulLin_pair_iff, and_comm]
    refine and_congr_left fun hp => ?_
    simp only [mulLin, hp, cofactor, IsRoot]
    constructor <;> intro h <;> linear_combination h
  refine Finset.card_nbij' (fun p => p.1) (fun a => (a, cofactor e a)) ?_ ?_ ?_ ?_ <;>
    simp +contextual [Set.MapsTo, Set.LeftInvOn, h, Prod.ext_iff]

private theorem tripleCount_eq_sum (e : F × F × F) :
    tripleCount e = ∑ α ∈ univ.filter (fun α : F => IsRoot e α),
      (univ.filter fun β : F => β ^ 2 - (cofactor e α).1 * β + (cofactor e α).2 = 0).card := by
  rw [tripleCount, ← Finset.card_sigma]
  refine Finset.card_nbij' (fun r => ⟨r.1, r.2.1⟩)
    (fun p => (p.1, p.2, (cofactor e p.1).1 - p.2)) ?_ ?_ ?_ ?_ <;>
    simp +contextual [Set.MapsTo, Set.LeftInvOn, sigma3_eq_iff]

private theorem card_cofactor_roots {e : F × F × F} {α : F} (hα : IsRoot e α) :
    (univ.filter fun β : F => β ^ 2 - (cofactor e α).1 * β + (cofactor e α).2 = 0).card
      = rootCount e - 1 + (if α ^ 2 - (cofactor e α).1 * α + (cofactor e α).2 = 0 then 1 else 0)
          := by
  simp only [rootCount, isRoot_iff_of_isRoot hα, Finset.filter_or, Finset.filter_eq', mem_univ,
    ite_true, ← Finset.insert_eq, Finset.card_insert_eq_ite, mem_filter, true_and]
  split_ifs with hm
  · have : 0 < (univ.filter fun β : F => β ^ 2 - (cofactor e α).1 * β + (cofactor e α).2 = 0).card
        :=
      Finset.card_pos.mpr ⟨α, by simpa using hm⟩
    omega
  · omega

private theorem tripleCount_eq (e : F × F × F) :
    tripleCount e = rootCount e * (rootCount e - 1)
      + (univ.filter fun α : F => IsRoot e α ∧ α ^ 2 - (cofactor e α).1 * α + (cofactor e α).2 =
          0).card := by
  rw [tripleCount_eq_sum]
  rw [Finset.sum_congr rfl fun α hα => card_cofactor_roots (mem_filter.mp hα).2]
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole, Nat.cast_id,
      Finset.filter_filter]
  rfl

private theorem rootCount_le_three (e : F × F × F) : rootCount e ≤ 3 := by
  simpa [rootCount, IsRoot, cubicPoly] using card_roots_cubicPoly_le_three (K := F) e

/-- For every `a` in a finite field, the triple `cube a` has exactly one root. -/
private theorem rootCount_cube (a : F) : rootCount (cube a) = 1 := by
  simp [rootCount, isRoot_cube_iff, Finset.filter_eq']

/-- For every `a` in a finite field, exactly one element has the same `cube` as `a`. -/
private theorem cubeCount_cube (a : F) : cubeCount (cube a) = 1 := by
  have h (b : F) : cube b = cube a ↔ b = a :=
    ⟨fun h => (isRoot_cube_iff a b).mp (h ▸ (isRoot_cube_iff b b).mpr rfl), fun h => h ▸ rfl⟩
  simp [cubeCount, h, Finset.filter_eq']

private theorem card_multiple_roots (e : F × F × F) :
    (univ.filter fun α : F => IsRoot e α ∧ α ^ 2 - (cofactor e α).1 * α + (cofactor e α).2 = 0).card
      = if rootCount e = 2 then 1 else cubeCount e := by
  by_cases hex : ∃ α : F, IsRoot e α ∧ α ^ 2 - (cofactor e α).1 * α + (cofactor e α).2 = 0
  · obtain ⟨α, hα, hm⟩ := hex
    obtain ⟨γ, rfl⟩ : ∃ γ, sigma3 (α, α, γ) = e := ⟨_, (sigma3_eq_iff α α _).mpr ⟨hα, hm, rfl⟩⟩
    rw [Finset.card_eq_one.mpr ⟨α, Finset.ext fun x => ?_⟩]
    · rcases eq_or_ne α γ with rfl | h
      · have hc : sigma3 (α, α, α) = cube α := by
          simp only [sigma3, cube, Prod.ext_iff]
          exact ⟨by ring, by ring, by ring⟩
        simp [hc, cubeCount_cube]
      · simp [rootCount, isRoot_sigma3_iff, Finset.filter_or, Finset.filter_eq',
          Finset.card_pair h]
    · simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨?_, by rintro rfl; exact ⟨hα, hm⟩⟩
      rintro ⟨hx, hd⟩
      rcases (isRoot_sigma3_iff α α γ x).mp hx with h | h | rfl
      · exact h
      · exact h
      · simp only [cofactor, sigma3] at hd
        exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination hd))
  · have hr : rootCount e ≠ 2 := by
      intro h
      obtain ⟨α, β, hne, hs⟩ := Finset.card_eq_two.mp h
      have hs (x : F) : IsRoot e x ↔ x = α ∨ x = β := by simpa using Finset.ext_iff.mp hs x
      have hα := (hs α).mpr (.inl rfl)
      have hβ := ((isRoot_iff_of_isRoot hα β).mp ((hs β).mpr (.inr rfl))).resolve_left hne.symm
      obtain ⟨γ, rfl⟩ : ∃ γ, sigma3 (α, β, γ) = e := ⟨_, (sigma3_eq_iff α β _).mpr ⟨hα, hβ, rfl⟩⟩
      have hγ := (isRoot_sigma3_iff α β γ γ).mpr (.inr (.inr rfl))
      refine hex ⟨γ, hγ, ?_⟩
      rcases (hs γ).mp hγ with rfl | rfl <;> simp only [cofactor, sigma3] <;> ring
    rw [ite_eq_right hr, cubeCount, Finset.filter_eq_empty_iff.mpr fun x _ hx => hex ⟨x, hx⟩,
      Finset.filter_eq_empty_iff.mpr]
    rintro a - rfl
    exact hex ⟨a, (isRoot_cube_iff a a).mpr rfl, by simp only [cofactor, cube]; ring⟩

private theorem count_identity (e : F × F × F) :
    3 * rootlessCount e + cubeCount e + 3 * rootCount e = tripleCount e + 3 := by
  rw [tripleCount_eq, card_multiple_roots, rootlessCount]
  have h3 := rootCount_le_three e
  have hc (hr : rootCount e ≠ 1) : cubeCount e = 0 := by
    rw [cubeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro a - rfl
    exact hr (rootCount_cube a)
  interval_cases hr : rootCount e <;> simp_all

omit [Field F] in
private theorem sum_card_fibre_mul {α : Type*} [Fintype α] (φ : α → F × F × F) (W : F × F × F → ℕ) :
    ∑ e : F × F × F, (univ.filter fun x : α => φ x = e).card * W e = ∑ x : α, W (φ x) := by
  simp [← Finset.sum_fiberwise' univ φ W]

private theorem weighted_identity (W : F × F × F → ℕ) :
    ∑ e : F × F × F, (3 * rootlessCount e + cubeCount e) * W e + 3 * ∑ p : F × F × F, W (mulLin p)
      = ∑ r : F × F × F, W (sigma3 r) + 3 * ∑ e : F × F × F, W e := by
  rw [← sum_card_fibre_mul mulLin W, ← sum_card_fibre_mul sigma3 W]
  simp only [card_mulLin_fibre, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have h := count_identity e
  unfold tripleCount at h
  linear_combination W e * h

private theorem sum_three_mul_rootlessCount_add_cubeCount :
    ∑ e : F × F × F, (3 * rootlessCount e + cubeCount e) = Fintype.card F ^ 3 := by
  have h := weighted_identity fun _ : F × F × F => 1
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul] at h
  rw [pow_three]
  linarith

/-- For every `t` and `s` in a finite field `F`, exactly `Fintype.card F` triples have a `mulLin`
image whose first two components are `t` and `s`. -/
private theorem card_mulLin_pair (t s : F) :
    (univ.filter fun p : F × F × F => (mulLin p).1 = t ∧ (mulLin p).2.1 = s).card = Fintype.card F
        := by
  rw [← Finset.card_univ]
  refine Finset.card_nbij' (fun p => p.1) (fun a => (a, cofactor (t, s, 0) a)) ?_ ?_ ?_ ?_ <;>
    simp +contextual [Set.MapsTo, Set.LeftInvOn, mulLin_pair_iff (t, s, 0), Prod.ext_iff]

omit [Field F] in
private theorem card_pair
    (t s : F) : (univ.filter fun e : F × F × F => e.1 = t ∧ e.2.1 = s).card = Fintype.card F := by
  rw [show (univ.filter fun e : F × F × F => e.1 = t ∧ e.2.1 = s) = {t} ×ˢ {s} ×ˢ univ by
    ext; simp [Prod.ext_iff, eq_comm]]
  simp

end Counting

section FieldSide

variable {F : Type*} [Field F] {F' : Type*} [Field F'] [Algebra F F'] [Module.Finite F F']

private noncomputable def elemTriple (F : Type*) [Field F] {F' : Type*} [Field F'] [Algebra F F']
    [Module.Finite F F']
    (y : F') : F × F × F :=
  (-(LinearMap.charpoly (Algebra.lmul F F' y)).coeff 2, (LinearMap.charpoly (Algebra.lmul F F'
      y)).coeff 1,
    -(LinearMap.charpoly (Algebra.lmul F F' y)).coeff 0)

private theorem charpoly_eq_cubicPoly (h3 : Module.finrank F F' = 3) (y : F') :
    LinearMap.charpoly (Algebra.lmul F F' y) = cubicPoly (elemTriple F y) := by
  have hdeg : (LinearMap.charpoly (Algebra.lmul F F' y)).natDegree = 3 := by
    rw [LinearMap.charpoly_natDegree, h3]
  conv_lhs => rw [(LinearMap.charpoly_monic (Algebra.lmul F F' y)).as_sum, hdeg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cubicPoly, elemTriple, map_neg]
  ring

/-- If the field `F'` is an extension of degree three of the field `F` and `a` in `F` is a root of
`elemTriple F y`, then `y` is the image of `a`. -/
private theorem algebraMap_eq_of_isRoot_elemTriple (h3 : Module.finrank F F' = 3) {y : F'} {a : F}
    (ha : IsRoot (elemTriple F y) a) : algebraMap F F' a = y := by
  have h : (LinearMap.charpoly (Algebra.lmul F F' y)).eval a = 0 := by
    rw [charpoly_eq_cubicPoly h3]
    simpa [cubicPoly, IsRoot] using ha
  rw [LinearMap.eval_charpoly, ← AlgHom.commutes (Algebra.lmul F F'), ← map_sub,
    ← Algebra.norm_apply, Algebra.norm_eq_zero_iff] at h
  exact sub_eq_zero.mp h

private theorem elemTriple_algebraMap (h3 : Module.finrank F F' = 3) (a : F) :
    elemTriple F (algebraMap F F' a) = cube a := by
  have hl : Algebra.lmul F F' (algebraMap F F' a) = a • (LinearMap.id : F' →ₗ[F] F') := by
    ext x
    simp [Algebra.smul_def]
  have h : LinearMap.charpoly (Algebra.lmul F F' (algebraMap F F' a)) = cubicPoly (cube a) := by
    rw [hl, ← LinearMap.charpoly_toMatrix _ (Module.finBasis F F'), map_smul,
      LinearMap.toMatrix_id, Matrix.smul_one_eq_diagonal, Matrix.charpoly_diagonal]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h3, cubicPoly, cube, map_mul,
      map_pow, map_ofNat]
    ring
  rw [elemTriple, h]
  simp [cubicPoly, Polynomial.coeff_X, Polynomial.coeff_C]

variable [Fintype F] [DecidableEq F] [Fintype F']

private theorem card_elemTriple_fibre_le (h3 : Module.finrank F F' = 3) (e : F × F × F) :
    (univ.filter fun y : F' => elemTriple F y = e).card ≤ 3 * rootlessCount e + cubeCount e := by
  classical
  unfold rootlessCount
  split_ifs with he
  · refine Nat.le_add_right_of_le ((Finset.card_le_card fun y hy => ?_).trans
      (card_roots_cubicPoly_le_three (K := F') e))
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [← hy, ← charpoly_eq_cubicPoly h3]
    exact Algebra.aeval_self_charpoly_lmul y
  · obtain ⟨a, ha⟩ := Finset.card_ne_zero.mp he
    rw [mul_zero, zero_add, cubeCount,
      ← Finset.card_image_of_injective _ (algebraMap F F').injective]
    refine Finset.card_le_card fun y hy => ?_
    simp only [mem_filter, mem_univ, true_and] at ha hy
    subst hy
    obtain rfl := algebraMap_eq_of_isRoot_elemTriple h3 ha
    simp [elemTriple_algebraMap h3]

private theorem sum_card_elemTriple_fibre (h3 : Module.finrank F F' = 3) :
    ∑ e : F × F × F, (univ.filter fun y : F' => elemTriple F y = e).card = Fintype.card F ^ 3 := by
  rw [← h3, ← Module.card_eq_pow_finrank (K := F) (V := F'), ← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm

private theorem card_elemTriple_fibre (h3 : Module.finrank F F' = 3) (e : F × F × F) :
    (univ.filter fun y : F' => elemTriple F y = e).card = 3 * rootlessCount e + cubeCount e := by
  have hle : ∀ e' ∈ (univ : Finset (F × F × F)),
      (univ.filter fun y : F' => elemTriple F y = e').card ≤ 3 * rootlessCount e' + cubeCount e' :=
    fun e' _ => card_elemTriple_fibre_le h3 e'
  have hsum : ∑ e' : F × F × F, (univ.filter fun y : F' => elemTriple F y = e').card
      = ∑ e' : F × F × F, (3 * rootlessCount e' + cubeCount e') := by
    rw [sum_card_elemTriple_fibre h3, sum_three_mul_rootlessCount_add_cubeCount]
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum e (Finset.mem_univ e)

private theorem sum_elemTriple (h3 : Module.finrank F F' = 3) (W : F × F × F → ℕ) :
    ∑ y : F', W (elemTriple F y) = ∑ e : F × F × F, (3 * rootlessCount e + cubeCount e) * W e := by
  rw [← sum_card_fibre_mul (elemTriple F) W]
  simp only [card_elemTriple_fibre h3]

private theorem card_elemTriple_pair_eq_card_sigma3_pair (h3 : Module.finrank F F' = 3) (t s : F) :
    (univ.filter fun y : F' => (elemTriple F y).1 = t ∧ (elemTriple F y).2.1 = s).card
      = (univ.filter fun r : F × F × F => (sigma3 r).1 = t ∧ (sigma3 r).2.1 = s).card := by
  have h := weighted_identity fun e : F × F × F => if e.1 = t ∧ e.2.1 = s then 1 else 0
  rw [← sum_elemTriple h3] at h
  simp only [Finset.sum_boole, Nat.cast_id, card_mulLin_pair, card_pair] at h
  omega

end FieldSide

end CubicPairCount

/-- In a cubic extension `F'` of a finite field `F`, the elements of `F'`
whose characteristic polynomial has prescribed coefficients (the negated
coefficient of `X ^ 2` equal to `t` and the coefficient of `X` equal to `s`)
are counted by the ordered triples in `F ^ 3` whose first two elementary
symmetric polynomials take the values `t` and `s`. -/
theorem ncard_charpoly_coeff_pair_eq_ncard_symm_pair_of_finrank_eq_three
    (F : Type*) [Field F] [Fintype F] (F' : Type*) [Field F'] [Algebra F F'] [Fintype F']
    (h3 : Module.finrank F F' = 3) (t s : F) :
    {y : F' | -(LinearMap.charpoly (Algebra.lmul F F' y)).coeff 2 = t ∧
        (LinearMap.charpoly (Algebra.lmul F F' y)).coeff 1 = s}.ncard
      = {r : F × F × F | r.1 + r.2.1 + r.2.2 = t ∧ r.1 * r.2.1 + r.2.1 * r.2.2 + r.2.2 * r.1 =
          s}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  simp only [Set.toFinset_setOf]
  convert CubicPairCount.card_elemTriple_pair_eq_card_sigma3_pair (F := F) (F' := F') h3 t s using 2
  rfl
  rfl
