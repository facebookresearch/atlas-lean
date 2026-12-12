/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Discriminant
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Matrix.Mul
import Mathlib

/-! # The dyadic conductor of a quartic period order -/
namespace MetaMathlibExt
namespace QuarticPeriodsSeventeen
noncomputable section
open NumberField IsCyclotomicExtension Matrix Module Finset Polynomial
private abbrev K :=
  CyclotomicField 17 ℚ

private local instance fieldCyclo : IsCyclotomicExtension ({ 17 } : Set ℕ) ℚ K :=
  CyclotomicField.isCyclotomicExtension 17 ℚ

private abbrev O :=
  𝓞 K

private def z : O :=
  (zeta_spec 17 ℚ K).toInteger

private def action : K ≃ₐ[ℚ] K :=
  (autEquivPow K (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 17))).symm
    (ZMod.unitOfCoprime 13 (by decide))

private def act : O →ₐ[ℤ] O :=
  (NumberField.RingOfIntegers.mapRingHom action.toRingHom).toIntAlgHom

private lemma ac : act z = z ^ 13 := by
  apply NumberField.RingOfIntegers.ext; change action (zeta 17 ℚ K) = (zeta 17 ℚ K) ^ 13
  exact
    autEquivPow_symm_apply_zeta K _ (ZMod.unitOfCoprime 13 (by decide : Nat.Coprime 13 17))

private lemma cyc : z ^ 17 = 1 :=
  (zeta_spec 17 ℚ K).toInteger_isPrimitiveRoot.pow_eq_one

private lemma per (i : ℕ) : z ^ i = z ^ (i % 17) := by
  conv_lhs => rw [← Nat.div_add_mod i 17, pow_add, pow_mul, cyc, one_pow, one_mul]

private def b : Module.Basis (Fin 16) ℤ O :=
  let p := (zeta_spec 17 ℚ K).integralPowerBasis
  p.basis.reindex (finCongr ((IsPrimitiveRoot.integralPowerBasis_dim _).trans (by decide)))

private lemma bv (i : Fin 16) : b i = z ^ i.val := by
  simp only [b, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    IsPrimitiveRoot.integralPowerBasis_gen];
  rfl

private abbrev V :=
  Fin 16 → ℤ

private abbrev W :=
  Fin 4 → ℤ

private def enc : V ≃ₗ[ℤ] O :=
  b.equivFun.symm

private lemma encF (v : V) : enc v = ∑ i, (v i : O) * z ^ i.val := by
  rw [enc, Module.Basis.equivFun_symm_apply]; simp only [bv, zsmul_eq_mul]

private lemma matE {k : ℕ} (A : Matrix (Fin 16) (Fin k) ℤ) (v : Fin k → ℤ) :
    enc (A *ᵥ v) = ∑ j, v j • enc (A.col j) := by
  rw [show A *ᵥ v = ∑ j, v j • A.col j by
      ext i;
      simp [Matrix.mulVec, dotProduct, mul_comm, Matrix.col]];
  simp only [map_sum, map_smul]

private def S : Matrix (Fin 16) (Fin 16) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0]

private def M : Matrix (Fin 16) (Fin 4) ℤ :=
  !![-1, 0, 0, 0;
    0, 0, 0, 0;
    -1, 0, 1, 0;
    -1, 1, 0, 0;
    0, 0, 0, 0;
    -1, 1, 0, 0;
    -1, 0, 0, 1;
    -1, 0, 0, 1;
    -1, 0, 1, 0;
    -1, 0, 1, 0;
    -1, 0, 0, 1;
    -1, 0, 0, 1;
    -1, 1, 0, 0;
    0, 0, 0, 0;
    -1, 1, 0, 0;
    -1, 0, 1, 0]

private def P : Matrix (Fin 4) (Fin 16) ℤ :=
  !![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 1600000 in
-- The explicit cyclotomic coordinate calculation uses a finite matrix and polynomial reductions.
private lemma rel :
    1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 8 + z ^ 9 + z ^ 10 + z ^ 11 +
                z ^ 12 +
              z ^ 13 +
            z ^ 14 +
          z ^ 15 +
        z ^ 16 =
      0 := by
  have N : z - 1 ≠ 0 :=
    sub_ne_zero.mpr ((zeta_spec 17 ℚ K).toInteger_isPrimitiveRoot.ne_one (by decide));
  apply mul_left_cancel₀ N; rw [mul_zero]; linear_combination cyc

private lemma colS (j : Fin 16) : act (b j) = enc (S.col j) := by
  rw [bv, map_pow, ac, ← pow_mul, per, encF]; fin_cases j
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ] ; linear_combination (1) * rel
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]
  · norm_num [S, Matrix.col, Fin.sum_univ_succ]

private lemma move (v : V) : act (enc v) = enc (S *ᵥ v) := by
  rw [matE, enc, Module.Basis.equivFun_symm_apply, map_sum]; apply sum_congr rfl; intro j _;
  rw [map_zsmul, colS]; rfl

private abbrev F :=
  act.equalizer (AlgHom.id ℤ O)

private lemma leftInv : P * M = 1 := by decide +kernel

private lemma stable : S * M = M := by decide +kernel

private lemma average : M * P * (1 + S + S * S + S * (S * S)) = 1 + S + S * S + S * (S * S) :=
  by decide +kernel

private lemma recover (v : V) (H : S *ᵥ v = v) : M *ᵥ (P *ᵥ v) = v := by
  have V0 : (1 + S + S * S + S * (S * S)) *ᵥ v = 4 • v := by
    simp only [add_mulVec, one_mulVec, ← mulVec_mulVec, H]; ext i; simp; ring
  have E := congrArg (fun B : Matrix (Fin 16) (Fin 16) ℤ ↦ B *ᵥ v) average;
  rw [← mulVec_mulVec, V0, ← mulVec_mulVec] at E; change _ = 4 • v at E;
  rw [← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply, map_nsmul, map_nsmul] at E
  funext i; have K := congrFun E i; change 4 * _ = 4 * _ at K;
  exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) K

private def emb : W →ₗ[ℤ] F :=
  (enc.toLinearMap.comp M.mulVecLin).codRestrict F.toSubmodule
    (by intro v; change act (enc (M *ᵥ v)) = enc (M *ᵥ v); rw [move, mulVec_mulVec, stable])

private def eqv : W ≃ₗ[ℤ] F :=
  LinearEquiv.ofBijective emb
    (by
      constructor
      · intro a b h;
        have E : M *ᵥ a = M *ᵥ b := enc.injective (congrArg (fun u : F ↦ u.val) h);
        have T := congrArg (fun v : V ↦ P *ᵥ v) E; change P *ᵥ (M *ᵥ a) = P *ᵥ (M *ᵥ b) at T;
        simpa only [mulVec_mulVec, leftInv, one_mulVec] using T
      · intro y; let v := enc.symm y.val;
        have H : S *ᵥ v = v :=
          enc.injective
            ((move v).symm.trans
              (by
                change act (enc (enc.symm y.val)) = enc (enc.symm y.val);
                rw [enc.apply_symm_apply]; exact y.prop));
        exact
          ⟨P *ᵥ v,
            Subtype.ext
              (by
                change enc (M *ᵥ (P *ᵥ v)) = y.val;
                rw [recover v H, enc.apply_symm_apply])⟩)

private def bas : Module.Basis (Fin 4) ℤ F :=
  Module.Basis.ofEquivFun eqv.symm

private def coord : F ≃ₗ[ℤ] W :=
  eqv.symm

private lemma basisV (j : Fin 4) : (bas j).val = enc (M.col j) := by
  rw [bas, Module.Basis.coe_ofEquivFun]; change enc (M *ᵥ Pi.single j 1) = _;
  rw [Matrix.mulVec_single_one]

private lemma reprB (j : Fin 4) : coord (bas j) = Pi.single j 1 := by
  rw [bas, Module.Basis.coe_ofEquivFun]; exact eqv.symm_apply_apply _

private lemma dec (x : F) : ∑ i, coord x i • bas i = x :=
  bas.sum_repr x

private def table (i j : Fin 4) : W :=
  ![![![-4, -2, -3, -4], ![2, 0, 1, 1], ![1, 1, 1, 1], ![0, 1, 1, 2]],
      ![![2, 0, 1, 1], ![-4, -4, -2, -3], ![1, 2, 0, 1], ![1, 1, 1, 1]],
      ![![1, 1, 1, 1], ![1, 2, 0, 1], ![-3, -4, -4, -2], ![1, 1, 2, 0]],
      ![![0, 1, 1, 2], ![1, 1, 1, 1], ![1, 1, 2, 0], ![-2, -3, -4, -4]]]
    i j

set_option maxHeartbeats 2400000 in
-- The explicit cyclotomic coordinate calculation uses a finite matrix and polynomial reductions.
private lemma multB (i j : Fin 4) : bas i * bas j = ∑ k, table i j k • bas k := by
  apply Subtype.ext; change F.val (bas i * bas j) = F.val (∑ k, table i j k • bas k);
  simp only [map_mul, map_sum, Subalgebra.val_apply, basisV, encF, zsmul_eq_mul];
  fin_cases i <;> fin_cases j
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination
        (-3 + 3 * z + z ^ 2 - z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 8 + 2 * z ^ 10 +
                  z ^ 11 -
                z ^ 12 +
              z ^ 13 +
            z ^ 14) *
          rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (2 - 2 * z + z ^ 2 - z ^ 4 - z ^ 8 + z ^ 9 - z ^ 10 - z ^ 13) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination
        (1 - z - z ^ 2 + z ^ 3 - z ^ 4 + z ^ 6 - z ^ 7 - z ^ 8 - z ^ 11 + z ^ 12 - z ^ 14) *
          rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-z ^ 2 + z ^ 4 - z ^ 5 - 2 * z ^ 6 + z ^ 8 - z ^ 9 - z ^ 10) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (2 - 2 * z + z ^ 2 - z ^ 4 - z ^ 8 + z ^ 9 - z ^ 10 - z ^ 13) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination
        (-4 + 4 * z - 2 * z ^ 2 + 2 * z ^ 3 - z ^ 7 + z ^ 8 - 2 * z ^ 9 + 2 * z ^ 10 -
              z ^ 11 +
            z ^ 12) *
          rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination
        (1 - z + z ^ 2 - 2 * z ^ 3 + z ^ 4 + z ^ 7 - z ^ 10 + z ^ 11 - z ^ 12 + z ^ 13) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (1 - z + z ^ 9) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination
        (1 - z - z ^ 2 + z ^ 3 - z ^ 4 + z ^ 6 - z ^ 7 - z ^ 8 - z ^ 11 + z ^ 12 - z ^ 14) *
          rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination
        (1 - z + z ^ 2 - 2 * z ^ 3 + z ^ 4 + z ^ 7 - z ^ 10 + z ^ 11 - z ^ 12 + z ^ 13) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-3 + 3 * z + z ^ 2 - 2 * z ^ 6 + 2 * z ^ 8 - z ^ 13 + z ^ 14) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (1 - z - z ^ 2 + z ^ 3 + z ^ 6 - z ^ 8 + z ^ 10) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-z ^ 2 + z ^ 4 - z ^ 5 - 2 * z ^ 6 + z ^ 8 - z ^ 9 - z ^ 10) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (1 - z + z ^ 9) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (1 - z - z ^ 2 + z ^ 3 + z ^ 6 - z ^ 8 + z ^ 10) * rel
  · norm_num [table, M, Matrix.col, Fin.sum_univ_succ] ;
      linear_combination (-2 + 2 * z + 2 * z ^ 2 - z ^ 3 - z ^ 4 + z ^ 5 + z ^ 6) * rel

private lemma cm (x y : F) (i : Fin 4) :
    coord (x * y) i = ∑ j, ∑ k, coord x j * coord y k * table j k i := by
  calc
    _ = coord ((∑ a, coord x a • bas a) * (∑ b, coord y b • bas b)) i := by rw [dec, dec]
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, multB, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
        reprB, Pi.single_apply, smul_eq_mul];
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true];
      rw [Finset.sum_comm]; apply sum_congr rfl; intro a _;
      apply sum_congr rfl; intro b _; ring

private lemma cone : coord (1 : F) = ![-1, -1, -1, -1] := by
  apply eqv.injective;
  rw [coord, LinearEquiv.apply_symm_apply]; apply Subtype.ext;
  change (1 : O) = enc (M *ᵥ ![-1, -1, -1, -1]); rw [encF];
  norm_num [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private def y : F :=
  bas 0

private def U : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 1, -4, 9; -1, 0, -2, 1; -1, 0, -3, 3; -1, 0, -4, 3]

private lemma byC : coord y = ![1, 0, 0, 0] := by exact (reprB 0).trans (by decide +kernel)

private lemma ccols (j : Fin 5) :
    coord (y ^ j.val) =
      ![![-1, -1, -1, -1], ![1, 0, 0, 0], ![-4, -2, -3, -4], ![9, 1, 3, 3],
          ![-31, -12, -20, -26]]
        j := by
  have step (k : ℕ) (v : W) (H : coord (y ^ k) = v) :
    coord (y ^ (k + 1)) = fun i ↦ ∑ a, ∑ b, v a * ![1, 0, 0, 0] b * table a b i := by
    ext i;
    rw [pow_succ, cm, H, byC]
  have a0 : coord (y ^ 0) = ![-1, -1, -1, -1] := by rw [pow_zero, cone]
  have a1 : coord (y ^ 1) = ![1, 0, 0, 0] := (step 0 _ a0).trans (by decide +kernel)
  have a2 : coord (y ^ 2) = ![-4, -2, -3, -4] := (step 1 _ a1).trans (by decide +kernel)
  have a3 : coord (y ^ 3) = ![9, 1, 3, 3] := (step 2 _ a2).trans (by decide +kernel)
  have a4 : coord (y ^ 4) = ![-31, -12, -20, -26] := (step 3 _ a3).trans (by decide +kernel)
  fin_cases j <;>
    first
    | exact a0
    | exact a1
    | exact a2
    | exact a3
    | exact a4

private lemma yrel :
    y ^ 4 = (-1 : F) * 1 + (1 : F) * y + (6 : F) * y ^ 2 + (-1 : F) * y ^ 3 := by
  apply coord.injective; have A := ccols 4; have B := ccols 3; have C := ccols 2;
  change coord (y ^ 4) = _ at A; change coord (y ^ 3) = _ at B; change coord (y ^ 2) = _ at C;
  rw [show
      (-1 : F) * 1 + (1 : F) * y + (6 : F) * y ^ 2 + (-1 : F) * y ^ 3 =
        (-1 : ℤ) • (1 : F) + (1 : ℤ) • y + (6 : ℤ) • (y ^ 2) + (-1 : ℤ) • (y ^ 3)
      by simp [zsmul_eq_mul],
    map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, A, B, C, byC,
    cone];
  decide +kernel

private def pack (v : W) : F :=
  ∑ i, v i • y ^ i.val

private lemma packC (v : W) : coord (pack v) = U *ᵥ v := by
  funext j; unfold pack; rw [map_sum];
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  have H (i : Fin 4) : coord (y ^ i.val) = U.col i :=
    (ccols i.castSucc).trans
      ((by decide +kernel :
          ∀ i : Fin 4,
            ![![-1, -1, -1, -1], ![1, 0, 0, 0], ![-4, -2, -3, -4], ![9, 1, 3, 3],
                  ![-31, -12, -20, -26]]
                i.castSucc =
              U.col i)
        i)
  simp_rw [H]; simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]

private lemma addP (v w : W) : pack (v + w) = pack v + pack w := by
  simp [pack, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma smulP (i : ℤ) (v : W) : pack (i • v) = i • pack v := by
  simp only [pack, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private lemma shift (v : W) : ∃ t, pack t = y * pack v := by
  refine ⟨![-1 * v 3, v 0 + (1) * v 3, v 1 + (6) * v 3, v 2 + (-1) * v 3], ?_⟩;
  simp [pack, Fin.sum_univ_succ, zsmul_eq_mul]; linear_combination -(v 3 : F) * yrel

private lemma powerP (k : ℕ) : ∃ v, pack v = y ^ k := by
  induction k with
  | zero => exact ⟨![1, 0, 0, 0], by simp [pack, Fin.sum_univ_succ]⟩
  | succ k ih =>
    obtain ⟨v, V⟩ := ih; obtain ⟨t, T⟩ := shift v
    exact ⟨t, by rw [T, V, pow_succ, mul_comm]⟩

private lemma packed : (Algebra.adjoin ℤ { y } : Set F) = Set.range pack := by
  ext z; constructor
  · intro h; change z ∈ Algebra.adjoin ℤ { y } at h;
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h; obtain ⟨f, rfl⟩ := h;
    induction f using Polynomial.induction_on' with
    | add f g F G =>
      obtain ⟨v, V⟩ := F; obtain ⟨w, W⟩ := G
      exact ⟨v + w, by rw [addP, V, W, map_add]⟩
    | monomial k c =>
      obtain ⟨v, V⟩ := powerP k
      exact
        ⟨c • v, by
          rw [smulP, V];
          change c • y ^ k = Polynomial.aeval y (Polynomial.monomial k c);
          rw [Polynomial.aeval_monomial]; simp [zsmul_eq_mul]⟩
  · rintro ⟨v, rfl⟩; apply Subalgebra.sum_mem; intro i _;
    exact
      Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ y) _) _

private lemma ordChar (x : F) : x ∈ Algebra.adjoin ℤ { y } ↔ 2 ∣ coord x 1 - coord x 3 := by
  change x ∈ (Algebra.adjoin ℤ { y } : Set F) ↔ _; rw [packed]; constructor
  · rintro ⟨v, rfl⟩; rw [packC]; simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; omega
  · intro H; let v := coord x; change 2 ∣ v 1 - v 3 at H;
    use
      ![(-3 * v 1 + -2 * v 2 + 3 * v 3) / 2, (1 * v 0 + 3 * v 1 + -6 * v 2 + 2 * v 3) / 1,
        (1 * v 2 + -1 * v 3) / 1, (-1 * v 1 + 2 * v 2 + -1 * v 3) / 2];
    apply coord.injective; rw [packC]; change U *ᵥ _ = v; funext i;
    fin_cases i <;> simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> omega

private abbrev Q :=
  QuadraticAlgebra (ZMod 2) 1 1

private local instance qirre : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) :=
  ⟨by decide⟩

private abbrev u : Q :=
  QuadraticAlgebra.omega

private def v0 : Fin 4 → Q :=
  ![1, u, 1, u + 1]

private def v1 : Fin 4 → Q :=
  ![u, 1, u + 1, 1]

private def ev (a : Fin 4 → Q) (v : W) : Q :=
  ∑ i, (v i : Q) * a i

private lemma evE (a : Fin 4 → Q) (v : W) : ev a v = ∑ i, (v i : ℤ) • a i := by
  simp [ev, zsmul_eq_mul]

private lemma evZ (a : Fin 4 → Q) : ev a 0 = 0 := by simp [ev]

private lemma evA (a : Fin 4 → Q) (v w : W) : ev a (v + w) = ev a v + ev a w := by
  simp [ev, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma evalProd (a : Fin 4 → Q) (A : ∀ i j, a i * a j = ev a (table i j)) (x y : F) :
    ev a (coord (x * y)) = ev a (coord x) * ev a (coord y) := by
  change (∑ i, (coord (x * y) i : Q) * a i) = _; simp_rw [cm]; push_cast; unfold ev;
  rw [Finset.sum_mul_sum]; simp only [Finset.sum_mul]; rw [Finset.sum_comm];
  apply sum_congr rfl; intro j _; rw [Finset.sum_comm]; apply sum_congr rfl; intro k _;
  rw [show
      (coord x j : Q) * a j * ((coord y k : Q) * a k) =
        (coord x j : Q) * (coord y k : Q) * (a j * a k)
      by ring,
    A, ev, Finset.mul_sum];
  apply sum_congr rfl; intro i _; ring

private def maps (a : Fin 4 → Q) (A : ∀ i j, a i * a j = ev a (table i j))
    (B : ev a ![-1, -1, -1, -1] = 1) : F →+* Q
    where
  toFun x := ev a (coord x)
  map_zero' := by rw [map_zero, evZ]
  map_one' := by rw [cone, B]
  map_add' x y := by rw [map_add, evA]
  map_mul' x y := evalProd a A x y

private def e0 :=
  maps v0 (by decide +kernel) (by decide +kernel)

private def e1 :=
  maps v1 (by decide +kernel) (by decide +kernel)

private def pure (v : Fin 4 → ZMod 2) (a : Fin 4 → Q) : Q :=
  ∑ i, algebraMap (ZMod 2) Q (v i) * a i

private def bit (x : F) (i : Fin 4) : ZMod 2 :=
  coord x i

private lemma link (a : Fin 4 → Q) (x : F) : ev a (coord x) = pure (bit x) a := by
  simp [ev, pure, bit]

private lemma lifts (b : Fin 4 → ZMod 2) : ∃ x : F, bit x = b := by
  use eqv (fun i ↦ (b i).val); funext i; unfold bit coord; rw [eqv.symm_apply_apply]; simp

private lemma sur : Function.Surjective (e0.prod e1) := by
  have H :
    ∀ a b c d : ZMod 2, ∃ v : Fin 4 → ZMod 2, (pure v v0, pure v v1) = (⟨a, b⟩, ⟨c, d⟩) := by
    decide +kernel
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; obtain ⟨v, V⟩ := H a b c d; obtain ⟨x, X⟩ := lifts v;
  exact
    ⟨x, by
      change (ev v0 (coord x), ev v1 (coord x)) = (⟨a, b⟩, ⟨c, d⟩);
      rw [link, link, X, V]⟩

private lemma ez0 (x : F) : e0 x = pure (bit x) v0 :=
  link _ _

private lemma ez1 (x : F) : e1 x = pure (bit x) v1 :=
  link _ _

private lemma char0 (x : F) : x ∈ Algebra.adjoin ℤ { y } ↔ (e0 x).im = 0 := by
  rw [ordChar, ez0];
  have H : ∀ v : Fin 4 → ZMod 2, (pure v v0).im = 0 ↔ v 1 - v 3 = 0 := by decide +kernel
  rw [H]; change _ ↔ ((coord x 1 : ZMod 2) - (coord x 3 : ZMod 2)) = 0;
  rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl

private lemma cChar (x : F) : (∀ w : F, x * w ∈ Algebra.adjoin ℤ { y }) ↔ e0 x = 0 := by
  constructor
  · intro h; obtain ⟨b, B⟩ := sur (u, 0); have W : e0 b = u := congrArg Prod.fst B;
    have T := (char0 _).mp (h b); have U := (char0 _).mp (h 1); rw [mul_one] at U;
    rw [map_mul, W] at T; apply QuadraticAlgebra.ext;
    · change (e0 x).re = 0; simpa [QuadraticAlgebra.im_mul, U, u] using T
    exact U
  · intro h w; apply (char0 _).mpr; rw [map_mul, h, zero_mul]; rfl

private lemma both (x : F) : e0 x = 0 ∧ e1 x = 0 ↔ (2 : F) ∣ x := by
  have H : ∀ v : Fin 4 → ZMod 2, pure v v0 = 0 ∧ pure v v1 = 0 ↔ ∀ i, v i = 0 := by
    decide +kernel
  rw [ez0, ez1, H]; constructor
  · intro h;
    have D (i : Fin 4) : 2 ∣ coord x i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (h i);
    choose a A using D; use eqv a;
    rw [show (2 : F) * eqv a = (2 : ℤ) • eqv a by simp [zsmul_eq_mul]]; apply coord.injective;
    rw [map_smul]; funext i; change _ = 2 * (eqv.symm (eqv a)) i; rw [eqv.symm_apply_apply];
    exact A i
  · rintro ⟨w, rfl⟩ i; rw [show (2 : F) * w = (2 : ℤ) • w by simp [zsmul_eq_mul]];
    change (((coord ((2 : ℤ) • w) i) : ℤ) : ZMod 2) = 0; rw [map_smul];
    simp [show (2 : ZMod 2) = 0 by decide]

private lemma conductorEq : RingHom.ker e0 = Ideal.span ({2, y - 1} : Set F) := by
  have E : e0 (y - 1) = 0 ∧ e1 (y - 1) = u - 1 := by
    change ev v0 (coord (y - 1)) = 0 ∧ ev v1 (coord (y - 1)) = u - 1; rw [map_sub, byC, cone];
    decide +kernel
  apply le_antisymm
  · intro x H; change e0 x = 0 at H; obtain ⟨a, A⟩ := sur (0, e1 x / (u - 1));
    have B : e1 a = e1 x / (u - 1) := congrArg Prod.snd A;
    have K : e0 (x - a * (y - 1)) = 0 ∧ e1 (x - a * (y - 1)) = 0 := by
      rw [map_sub, map_sub, map_mul, map_mul, H, E.1, E.2, B,
        div_mul_cancel₀ _ (by decide : u - 1 ≠ 0)];
      simp
    obtain ⟨b, B⟩ := (both _).mp K; apply Ideal.mem_span_pair.mpr; refine ⟨b, a, ?_⟩;
    linear_combination -B
  · apply Ideal.span_le.mpr; rintro z (rfl | rfl); · change e0 2 = 0; rw [map_ofNat]; decide
    exact E.1

private lemma e0sur : Function.Surjective e0 := fun a ↦ by
  obtain ⟨b, B⟩ := sur (a, 0);
  exact ⟨b, congrArg Prod.fst B⟩

private lemma e1sur : Function.Surjective e1 := fun a ↦ by
  obtain ⟨b, B⟩ := sur (0, a);
  exact ⟨b, congrArg Prod.snd B⟩

private lemma index : (Algebra.adjoin ℤ { y }).toSubring.toAddSubgroup.index = 2 := by
  let f : F →+ ZMod 2 :=
    { toFun := fun x ↦ (e0 x).im, map_zero' := by simp, map_add' := by intro a b; simp };
  have E :
    (Algebra.adjoin ℤ { y }).toSubring.toAddSubgroup = (⊥ : AddSubgroup (ZMod 2)).comap f :=
    by ext x; exact char0 x
  have S : Function.Surjective f := fun v ↦ by
    obtain ⟨x, X⟩ := e0sur ⟨0, v⟩; use x;
    change (e0 x).im = v; rw [X]
  rw [E, AddSubgroup.index_comap_of_surjective _ S, AddSubgroup.index_bot, Nat.card_zmod]

private def poly : ℤ[X] :=
  X ^ 4 + X ^ 3 - 6 * X ^ 2 - X + 1

private lemma pmin : minpoly ℤ y = poly := by
  apply minpoly.eq_of_linearIndependent ℤ y (n := 4)
  · unfold poly; monicity <;> decide
  · simp only [poly, map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, aeval_X];
    linear_combination yrel
  · unfold poly; compute_degree <;> decide
  · apply Fintype.linearIndependent_iff.mpr; intro a H i; change pack a = 0 at H;
    have E := congrArg coord H; rw [packC, map_zero] at E;
    have J : U.det ≠ 0 := by
      rw [Matrix.det_succ_row_zero];
      norm_num [U, Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
    have A := Matrix.mulVec_injective_of_det_ne_zero J (E.trans (Matrix.mulVec_zero U).symm);
    exact congrFun A i

set_option maxHeartbeats 500000 in
-- The explicit cyclotomic coordinate calculation uses a finite matrix and polynomial reductions.
private lemma trB (k : Fin 4) : Algebra.trace ℤ F (bas k) = -1 := by
  rw [Algebra.trace_eq_matrix_trace bas, Matrix.trace];
  change (∑ j, (Algebra.leftMulMatrix bas) (bas k) j j) = _;
  simp_rw [Algebra.leftMulMatrix_eq_repr_mul]; change (∑ j, coord (bas k * bas j) j) = _;
  simp_rw [cm, reprB];
  exact
    (by decide +kernel :
        ∀ k : Fin 4,
          (∑ j : Fin 4,
              ∑ a : Fin 4,
                ∑ b : Fin 4,
                  (Pi.single (M := fun _ : Fin 4 ↦ ℤ) k 1) a *
                      (Pi.single (M := fun _ : Fin 4 ↦ ℤ) j 1) b *
                    table a b j) =
            -1)
      k

private def G : Matrix (Fin 4) (Fin 4) ℤ :=
  !![13, -4, -4, -4; -4, 13, -4, -4; -4, -4, 13, -4; -4, -4, -4, 13]

private lemma traceG : Algebra.traceMatrix ℤ bas = G := by
  ext i j;
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, multB, map_sum];
  simp only [map_smul, trB, smul_eq_mul]; fin_cases i <;> fin_cases j <;> decide +kernel

private lemma disc0 : Algebra.discr ℤ bas = 4913 := by
  rw [Algebra.discr_def, traceG, Matrix.det_succ_row_zero];
  norm_num [G, Matrix.det_fin_three, Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove]

private lemma disc1 : Algebra.discr ℤ (fun j : Fin 4 ↦ y ^ j.val) = 19652 := by
  have H :
    (fun j : Fin 4 ↦ y ^ j.val) = ((U.transpose.map (algebraMap ℤ F)) *ᵥ (bas : Fin 4 → F)) :=
    by
    funext i; rw [← dec (y ^ i.val)];
    have C : (coord (y ^ i.val)) = U.col i :=
      (ccols i.castSucc).trans
        ((by decide +kernel :
            ∀ i : Fin 4,
              ![![-1, -1, -1, -1], ![1, 0, 0, 0], ![-4, -2, -3, -4], ![9, 1, 3, 3],
                    ![-31, -12, -20, -26]]
                  i.castSucc =
                U.col i)
          i);
    rw [C]; simp [Matrix.mulVec, Matrix.col, dotProduct, zsmul_eq_mul]
  rw [H, Algebra.discr_of_matrix_mulVec, Matrix.det_transpose, disc0,
    Matrix.det_succ_row_zero];
  norm_num [U, Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]

private lemma norms (f : F →+* Q) (H : Function.Surjective f) :
    Nat.card (F ⧸ RingHom.ker f) = 4 := by
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective H).toEquiv,
    Nat.card_congr (QuadraticAlgebra.equivProd _ _), Nat.card_prod, Nat.card_zmod]

private lemma resImg (a b : Q) :
    (∃ x ∈ Algebra.adjoin ℤ { y }, e0 x = a ∧ e1 x = b) ↔ a.im = 0 := by
  constructor
  · rintro ⟨x, H, rfl, rfl⟩; exact (char0 x).mp H
  · intro h; obtain ⟨x, X⟩ := sur (a, b); have A : e0 x = a := congrArg Prod.fst X;
    exact ⟨x, (char0 x).mpr (A ▸ h), A, congrArg Prod.snd X⟩

private lemma periods (i : Fin 4) :
    (bas i).val = ∑ j : Fin 4, z ^ (3 ^ (i.val + 4 * j.val) % 17) := by
  rw [basisV, encF]; fin_cases i
  · norm_num [M, Fin.sum_univ_succ, Matrix.col]; linear_combination -rel
  · norm_num [M, Fin.sum_univ_succ, Matrix.col] ; ring
  · norm_num [M, Fin.sum_univ_succ, Matrix.col] ; ring
  · norm_num [M, Fin.sum_univ_succ, Matrix.col] ; ring

private lemma onbasis (a : Fin 4 → Q) (A B) (j : Fin 4) : maps a A B (bas j) = a j := by
  change ev a (coord (bas j)) = _; rw [reprB]; simp [ev, Pi.single_apply, ite_mul]

end
end QuarticPeriodsSeventeen
open QuarticPeriodsSeventeen NumberField Polynomial Matrix

/-- **The dyadic conductor of the quartic period order at seventeen.**

In the seventeenth cyclotomic field take the fixed ring of integers for the automorphism
sending a primitive root to its thirteenth power. The four sums over the cosets of the
subgroup generated by thirteen are an integral basis. Its trace matrix is $17I-4J$.
The first period generates an order of index two: the second and fourth coordinates
must have the same parity. Its discriminant is 19652, against 4913 for the full ring.
Two maps onto the field of four elements give distinct primes of norm four over two.
Together they map the full ring onto the product and the power order onto the product
of the prime field in the first coordinate and the full residue field in the second.
The conductor is the first kernel, generated by two and the first period minus one.

Source: Paul Pollack, [Not Always Buried Deep](https://www.pollack-math.net/NABDofficial.pdf#page=66),
Chapter 2, Lemmas 2.9–2.12 and 2.19, develops Gaussian periods. A calculation with
the periods of order seventeen is posed as an exercise in Exercise 6(a), p. 78.
The order and conductor are derived here. -/
public theorem dyadic_conductor_of_the_quartic_period_order_at_seventeen :
    let O := 𝓞 (CyclotomicField 17 ℚ);
    let Q := QuadraticAlgebra (ZMod 2) 1 1;
    let u : Q := QuadraticAlgebra.omega
    ∃ z : O,
      IsPrimitiveRoot z 17 ∧
        ∃ a : O →ₐ[ℤ] O,
          a z = z ^ 13 ∧
            let F := a.equalizer (AlgHom.id ℤ O)
            ∃ b : Module.Basis (Fin 4) ℤ F,
              (∀ i, (b i).val = ∑ j : Fin 4, z ^ (3 ^ (i.val + 4 * j.val) % 17)) ∧
                let y := b 0;
                let L := Algebra.adjoin ℤ { y }
                minpoly ℤ y = X ^ 4 + X ^ 3 - 6 * X ^ 2 - X + 1 ∧
                  Algebra.traceMatrix ℤ b =
                      !![13, -4, -4, -4; -4, 13, -4, -4; -4, -4, 13, -4; -4, -4, -4, 13] ∧
                    Algebra.discr ℤ b = 4913 ∧
                      Algebra.discr ℤ (fun j : Fin 4 ↦ y ^ j.val) = 19652 ∧
                        L.toSubring.toAddSubgroup.index = 2 ∧
                          (∀ x : F, x ∈ L ↔ 2 ∣ b.repr x 1 - b.repr x 3) ∧
                            ∃ e f : F →+* Q,
                              (∀ i,
                                  e (b i) = ![1, u, 1, u + 1] i ∧
                                    f (b i) = ![u, 1, u + 1, 1] i) ∧
                                Function.Surjective (e.prod f) ∧
                                  (∀ c d : Q, (∃ x ∈ L, e x = c ∧ f x = d) ↔ c.im = 0) ∧
                                    (∀ x : F, (∀ w : F, x * w ∈ L) ↔ x ∈ RingHom.ker e) ∧
                                      RingHom.ker e = Ideal.span ({2, y - 1} : Set F) ∧
                                        (RingHom.ker e).IsMaximal ∧
                                          (RingHom.ker f).IsMaximal ∧
                                            RingHom.ker e ≠ RingHom.ker f ∧
                                              Nat.card (F ⧸ RingHom.ker e) = 4 ∧
                                                Nat.card (F ⧸ RingHom.ker f) = 4 ∧
                                                  (∀ x : F, e x = 0 ∧ f x = 0 ↔ (2 : F) ∣ x) ∧
                                                    ((minpoly ℤ y).map
                                                        (Int.castRingHom (ZMod 2))) =
                                                      (X + 1) ^ 2 * (X ^ 2 + X + 1) := by
  intro O Q u; let fieldCycloPublic := QuarticPeriodsSeventeen.fieldCyclo;
  let qirrePublic := QuarticPeriodsSeventeen.qirre;
  refine
    ⟨z, (IsCyclotomicExtension.zeta_spec 17 ℚ K).toInteger_isPrimitiveRoot, act, ac, bas,
      periods, pmin, traceG, disc0, disc1, index, ordChar, e0, e1, fun i ↦
      ⟨onbasis .., onbasis ..⟩, sur, resImg, cChar, conductorEq,
      RingHom.ker_isMaximal_of_surjective e0 e0sur,
      RingHom.ker_isMaximal_of_surjective e1 e1sur, ?_, norms e0 e0sur, norms e1 e1sur, both,
      ?_⟩
  · obtain ⟨w, W⟩ := sur (0, 1); have A : e0 w = 0 := congrArg Prod.fst W;
    have B : e1 w = 1 := congrArg Prod.snd W; intro E; have H : w ∈ RingHom.ker e0 := A;
    rw [E] at H; change e1 w = 0 at H; rw [B] at H; exact one_ne_zero H
  · change Polynomial.map _ (minpoly ℤ QuarticPeriodsSeventeen.y) = _; rw [pmin]; unfold poly;
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one];
    have H : (2 : (ZMod 2)[X]) = 0 := by
      simpa only [Polynomial.C_ofNat, map_zero] using
        congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) (by decide : (2 : ZMod 2) = 0)
    linear_combination (-X ^ 3 - 5 * X ^ 2 - 2 * X) * H

end MetaMathlibExt
