/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import MathlibExt.Dynamics.Preperiodic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import MathlibExt.LinearAlgebra.Matrix.IntegerEigenvalueGap
import MathlibExt.LinearAlgebra.Matrix.RankMinors

/-!
# Orbits of integer matrices

A square integer matrix `A` acts on integer vectors. If the orbit of a vector `v` is finite, then
its preperiod and its period are bounded in terms of the size of `A`. If the orbit is infinite and
its first vectors lie in a ball, then the times at which it visits the ball are at most an explicit
number. Whether a vector lies on the orbit of `v` can be decided by a search with an explicit bound.

## Main results

* `Matrix.isPreperiodicPt_mulVec_iff`: the vectors with a finite orbit.
* `Matrix.le_of_abs_pow_mulVec_le`: the bound for the visits of an infinite orbit to a ball.
* `Matrix.mem_forwardOrbit_mulVec_iff_exists_le`: the bound for the search.
-/

open Polynomial
open scoped Nat

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Annihilator

variable (A : Matrix ι ι ℤ) (v : ι → ℤ)

private theorem commute_aeval_pow (q : ℤ[X]) (j : ℕ) : aeval A q * A ^ j = A ^ j * aeval A q := by
  rw [← aeval_X_pow (R := ℤ) A, ← map_mul, mul_comm, map_mul]

-- The polynomials in `A` that kill `v` are those that kill some integer matrix, which is at most
-- as large as `A`.
private theorem exists_matrix_aeval_eq_zero_iff :
    ∃ r ≤ Fintype.card ι, ∃ C : Matrix (Fin r) (Fin r) ℤ,
      ∀ q : ℤ[X], aeval C q = 0 ↔ aeval A q *ᵥ v = 0 := by
  let M : Submodule ℤ (ι → ℤ) := Submodule.span ℤ (Set.range fun j : ℕ => A ^ j *ᵥ v)
  have hM : ∀ x ∈ M, A.mulVecLin x ∈ M := by
    have h : M ≤ M.comap A.mulVecLin := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j + 1, by simp [pow_succ', mulVec_mulVec]⟩
    exact fun x hx => h hx
  let T : M →ₗ[ℤ] M := A.mulVecLin.restrict hM
  have hT : ∀ (q : ℤ[X]) (x : M), ((aeval T q x : M) : ι → ℤ) = aeval A q *ᵥ (x : ι → ℤ) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => intro x; simp
    | add p q hp hq => intro x; simp [hp, hq, add_mulVec]
    | monomial j a h =>
      intro x
      have h1 := h (T x)
      have e1 : (C a * X ^ (j + 1) : ℤ[X]) = C a * X ^ j * X := by rw [pow_succ, mul_assoc]
      rw [e1, map_mul (aeval T) _ X, map_mul (aeval A) _ X, aeval_X, aeval_X, ← mulVec_mulVec]
      exact h1
  have hq : ∀ q : ℤ[X], aeval T q = 0 ↔ aeval A q *ᵥ v = 0 := by
    refine fun q => ⟨fun h => ?_, fun h => LinearMap.ext fun x => Subtype.ext ?_⟩
    · have h1 := hT q ⟨v, Submodule.subset_span ⟨0, by simp⟩⟩
      rw [h] at h1
      exact h1.symm
    · have h1 : M ≤ LinearMap.ker (aeval A q).mulVecLin := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        change aeval A q *ᵥ (A ^ j *ᵥ v) = 0
        rw [mulVec_mulVec, commute_aeval_pow, ← mulVec_mulVec, h, mulVec_zero]
      rw [hT]
      exact h1 x.2
  let b := Module.finBasis ℤ M
  refine ⟨Module.finrank ℤ M, ?_, LinearMap.toMatrixAlgEquiv b T, fun q => ?_⟩
  · simpa using Submodule.finrank_le M
  · rw [← hq, aeval_algHom_apply]
    exact map_eq_zero_iff _ (LinearMap.toMatrixAlgEquiv b).injective

-- Either a large number is a root of all polynomials `q` such that `q(A)` kills `v`, or a power of
-- `A ^ (2 * N)! - 1` kills `A ^ N *ᵥ v`.
private theorem exists_root_or_mulVec_eq_zero {N : ℕ} (hN : Fintype.card ι ≤ N) :
    (∃ μ : ℂ, 2 ≤ ‖μ‖ ^ (4 * N) ∧ ∀ q : ℤ[X], aeval A q *ᵥ v = 0 → aeval μ q = 0) ∨
      (A ^ (2 * N)! - 1) ^ N *ᵥ (A ^ N *ᵥ v) = 0 := by
  obtain ⟨r, hr, C, hC⟩ := exists_matrix_aeval_eq_zero_iff A v
  have hrN := hr.trans hN
  have h := C.exists_two_le_norm_pow_or_mul_pow_sub_one_pow_eq_zero
  rw [Fintype.card_fin] at h
  refine h.imp ?_ fun h => ?_
  · rintro ⟨μ, hμ, hμ2⟩
    have hμ1 : 1 ≤ ‖μ‖ := by
      by_contra h1
      linarith [pow_le_one₀ (n := 4 * r) (norm_nonneg μ) (not_le.mp h1).le]
    refine ⟨μ, hμ2.trans (pow_le_pow_right₀ hμ1 (Nat.mul_le_mul_left 4 hrN)), fun q hq => ?_⟩
    have h1 : aeval (C.map (Int.castRingHom ℂ)) (q.map (Int.castRingHom ℂ)) = 0 := by
      have h2 := map_aeval_eq_aeval_map (RingHom.ext_int
        ((algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ)).comp (Int.castRingHom ℂ))
        ((Int.castRingHom ℂ).mapMatrix.comp (algebraMap ℤ (Matrix (Fin r) (Fin r) ℤ)))) q C
      rw [(hC q).mpr hq, map_zero] at h2
      exact h2.symm
    have h2 := spectrum.subset_polynomial_aeval _ (q.map (Int.castRingHom ℂ)) ⟨μ, hμ, rfl⟩
    have : Nontrivial (Matrix (Fin r) (Fin r) ℂ) := by
      by_contra h3
      rw [not_nontrivial_iff_subsingleton] at h3
      rw [spectrum.of_subsingleton] at hμ
      exact hμ
    rw [h1, spectrum.zero_eq] at h2
    rw [aeval_def, ← eval_map]
    exact h2
  · have h1 : aeval C ((X * (X ^ (2 * r)! - 1)) ^ r : ℤ[X]) = 0 := by simpa using h
    have h2 : (X * (X ^ (2 * r)! - 1) : ℤ[X]) ^ r ∣ (X ^ (2 * N)! - 1) ^ N * X ^ N := by
      rw [mul_pow, mul_comm]
      refine mul_dvd_mul ((pow_dvd_pow _ hrN).trans (pow_dvd_pow_of_dvd ?_ N)) (pow_dvd_pow X hrN)
      obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial (Nat.mul_le_mul_left 2 hrN)
      rw [hm]
      exact pow_one_sub_dvd_pow_mul_sub_one X _ m
    obtain ⟨q, hq⟩ := h2
    have h3 : aeval C ((X ^ (2 * N)! - 1) ^ N * X ^ N : ℤ[X]) = 0 := by
      rw [hq, map_mul, h1, zero_mul]
    simpa [mulVec_mulVec] using (hC _).mp h3

end Annihilator

section LargeRoot

variable (A : Matrix ι ι ℤ) (v : ι → ℤ)

-- Every vector of the orbit is an integer combination of the first `N` ones.
private theorem exists_mulVec_eq [Nonempty ι] {N : ℕ} (hN : Fintype.card ι ≤ N) (k : ℕ) :
    ∃ c : Fin N → ℤ, (of fun i (j : Fin N) => (A ^ (j : ℕ) *ᵥ v) i) *ᵥ c = A ^ k *ᵥ v := by
  have hA : A.charpoly ≠ 1 := fun h => Fintype.card_ne_zero (α := ι) <| by
    rw [← charpoly_natDegree_eq_dim A, h, natDegree_one]
  have h := natDegree_modByMonic_lt (X ^ k) A.charpoly_monic hA
  rw [charpoly_natDegree_eq_dim] at h
  refine ⟨fun j => (X ^ k %ₘ A.charpoly).coeff j, ?_⟩
  rw [pow_eq_aeval_mod_charpoly A k, aeval_eq_sum_range' (h.trans_le hN), sum_mulVec,
    ← Fin.sum_univ_eq_sum_range fun j => ((X ^ k %ₘ A.charpoly).coeff j • A ^ j) *ᵥ v]
  ext i
  rw [Finset.sum_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm, of_apply]

-- Cramer's rule: a vector of the orbit satisfies a relation with bounded coefficients with some of
-- the first ones.
private theorem exists_relation [Nonempty ι] {N B : ℕ} (hN : Fintype.card ι ≤ N)
    (hB : ∀ j < N, ∀ i, |(A ^ j *ᵥ v) i| ≤ B) {k : ℕ} (hk : ∀ i, |(A ^ k *ᵥ v) i| ≤ B) :
    ∃ m ≤ N, ∃ (D : ℤ) (x : Fin m → ℤ) (c : Fin m → ℕ), D ≠ 0 ∧ (∀ i, c i < N) ∧
      (∀ i, |x i| ≤ m ! * B ^ m) ∧ D • (A ^ k *ᵥ v) = ∑ i, x i • (A ^ c i *ᵥ v) := by
  obtain ⟨c₀, hc₀⟩ := exists_mulVec_eq A v hN k
  set G : Matrix ι (Fin N) ℤ := of fun i j => (A ^ (j : ℕ) *ᵥ v) i with hG
  set y := A ^ k *ᵥ v with hy
  let f := Int.castRingHom ℚ
  obtain ⟨m, hm⟩ : ∃ m, (G.map f).rank = m := ⟨_, rfl⟩
  obtain ⟨ρ, γ, hdet⟩ := hm ▸ (isGreatest_rank_minors (G.map f)).1
  set S := G.submatrix ρ γ with hS
  have hSdet : (S.map f).det ≠ 0 := hdet
  -- The chosen columns span the column space, so `y` is a rational combination of them.
  have hrange : LinearMap.range ((G.map f).submatrix id γ).mulVecLin =
      LinearMap.range (G.map f).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rw [range_mulVecLin, range_mulVecLin]
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨γ j, rfl⟩
    · exact hm.trans_le (le_rank_of_det_submatrix_ne_zero ((G.map f).submatrix id γ) ρ id hSdet)
  obtain ⟨e, he⟩ : f ∘ y ∈ LinearMap.range ((G.map f).submatrix id γ).mulVecLin := by
    rw [hrange]
    refine ⟨f ∘ c₀, ?_⟩
    rw [mulVecLin_apply, ← hc₀]
    exact funext fun i => (RingHom.map_mulVec f G c₀ i).symm
  have h1 : S.map f *ᵥ e = f ∘ y ∘ ρ := funext fun i => congrFun he (ρ i)
  have h2 : ∀ i, f (cramer S (y ∘ ρ) i) = (S.map f).det * e i := by
    intro i
    have h3 : cramer (S.map f) (f ∘ y ∘ ρ) = (S.map f).det • e := by
      rw [cramer_eq_adjugate_mulVec, ← h1, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have h4 := congrFun h3 i
    rw [cramer_apply, ← map_updateCol] at h4
    rw [cramer_apply, RingHom.map_det]
    exact h4
  refine ⟨m, by simpa using Fintype.card_le_of_embedding γ, S.det, cramer S (y ∘ ρ),
    fun i => γ i, ?_, fun i => (γ i).2, fun i => ?_, ?_⟩
  · intro h0
    apply hSdet
    have h3 := RingHom.map_det f S
    rw [h0, map_zero] at h3
    exact h3.symm
  · rw [cramer_apply]
    have h3 := det_le (A := S.updateCol i (y ∘ ρ)) (abv := AbsoluteValue.abs) (x := (B : ℤ)) (by
      intro a b
      change |S.updateCol i (y ∘ ρ) a b| ≤ B
      rw [updateCol_apply]
      split_ifs
      · exact hk _
      · exact hB _ (γ b).2 _)
    rwa [Fintype.card_fin, nsmul_eq_mul] at h3
  · ext a
    apply Int.cast_injective (α := ℚ)
    have h3 := congrFun he a
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    change f (S.det * y a) = f _
    rw [map_mul, RingHom.map_det, map_sum]
    change (S.map f).det * (f ∘ y) a = _
    rw [← h3, mulVecLin_apply, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul, h2]
    change _ * (f (G a (γ i)) * e i) = _ * f (G a (γ i))
    ring

private theorem mul_factorial_le (m : ℕ) : m * m ! ≤ 2 ^ (m * (m - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    calc (m + 1) * (m + 1)! = (m + 1) * (m + 1) * m ! := by rw [Nat.factorial_succ, mul_assoc]
      _ ≤ 2 ^ m * 2 ^ m * (m * m !) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h1) (Nat.le_mul_of_pos_left _ hm)
      _ ≤ 2 ^ m * 2 ^ m * 2 ^ (m * (m - 1)) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ ((m + 1) * (m + 1 - 1)) := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
        rw [← pow_add, ← pow_add]
        congr 1
        simp only [Nat.add_sub_cancel]
        ring

private theorem mul_factorial_mul_pow_lt {m N B : ℕ} (hm : m ≤ N) :
    m * (m ! * B ^ m) < 2 ^ (N * (N - 1 + B)) := by
  rcases m.eq_zero_or_pos with rfl | hm0
  · simp
  calc m * (m ! * B ^ m) = m * m ! * B ^ m := (mul_assoc _ _ _).symm
    _ < 2 ^ (m * (m - 1)) * (2 ^ B) ^ m :=
      Nat.mul_lt_mul_of_le_of_lt (mul_factorial_le m)
        (Nat.pow_lt_pow_left Nat.lt_two_pow_self hm0.ne') (Nat.pow_pos two_pos)
    _ = 2 ^ (m * (m - 1 + B)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ (N * (N - 1 + B)) := Nat.pow_le_pow_right two_pos
      (Nat.mul_le_mul hm (Nat.add_le_add_right (Nat.sub_le_sub_right hm 1) B))

private theorem four_mul_le (N B : ℕ) :
    4 * (N * (N - 1 + B)) ≤ (2 * N)! * (2 ^ N * B + 1) := by
  rcases N with _ | n
  · simp
  have h1 : (2 * n + 2) * (2 * n + 1) ≤ (2 * (n + 1))! := by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      ← mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have h2 : 2 ≤ 2 ^ (n + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos two_pos)
  calc 4 * ((n + 1) * (n + 1 - 1 + B)) ≤ (2 * n + 2) * (2 * n + 1) * (2 * B + 1) := by
        rw [Nat.add_sub_cancel]
        exact Nat.le.intro (k := 8 * (n + 1) * n * B + 2 * n + 2) (by ring)
    _ ≤ (2 * (n + 1))! * (2 ^ (n + 1) * B + 1) :=
      Nat.mul_le_mul h1 (Nat.add_le_add_right (Nat.mul_le_mul_right B h2) 1)

-- A large root bounds the return times.
private theorem le_of_two_le_norm_pow [Nonempty ι] {N B : ℕ} (hN : Fintype.card ι ≤ N)
    (hB : ∀ j < N, ∀ i, |(A ^ j *ᵥ v) i| ≤ B) {k : ℕ} (hk : ∀ i, |(A ^ k *ᵥ v) i| ≤ B) {μ : ℂ}
    (hμ : 2 ≤ ‖μ‖ ^ (4 * N)) (hroot : ∀ q : ℤ[X], aeval A q *ᵥ v = 0 → aeval μ q = 0) :
    k ≤ N + 4 * N * (N * (N - 1 + B)) := by
  obtain ⟨m, hm, D, x, c, hD, hc, hx, hrel⟩ := exists_relation A v hN hB hk
  have hμ1 : 1 ≤ ‖μ‖ := by
    by_contra h1
    linarith [pow_le_one₀ (n := 4 * N) (norm_nonneg μ) (not_le.mp h1).le]
  have h1 : (D : ℂ) * μ ^ k = ∑ i, (x i : ℂ) * μ ^ c i := by
    have h2 := hroot (C D * X ^ k - ∑ i, C (x i) * X ^ c i) (by
      simp only [map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sub_mulVec, sum_mulVec,
        smul_mulVec, hrel, sub_self])
    simpa [sub_eq_zero] using h2
  have h2 : ‖μ‖ ^ k ≤ (m * (m ! * B ^ m) : ℕ) * ‖μ‖ ^ N := by
    have hD1 : (1 : ℝ) ≤ ‖(D : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hD
    calc ‖μ‖ ^ k ≤ ‖(D : ℂ)‖ * ‖μ‖ ^ k := le_mul_of_one_le_left (by positivity) hD1
      _ = ‖∑ i, (x i : ℂ) * μ ^ c i‖ := by rw [← norm_pow, ← norm_mul, h1]
      _ ≤ ∑ i, ‖(x i : ℂ) * μ ^ c i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, (m ! * B ^ m : ℝ) * ‖μ‖ ^ N := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, norm_pow, Complex.norm_intCast]
        exact mul_le_mul (by exact_mod_cast hx i) (pow_le_pow_right₀ hμ1 (hc i).le)
          (by positivity) (by positivity)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  by_contra hcon
  have h3 : ‖μ‖ ^ N * 2 ^ (N * (N - 1 + B)) ≤ ‖μ‖ ^ k := by
    calc ‖μ‖ ^ N * 2 ^ (N * (N - 1 + B))
        ≤ ‖μ‖ ^ N * (‖μ‖ ^ (4 * N)) ^ (N * (N - 1 + B)) := by gcongr
      _ = ‖μ‖ ^ (N + 4 * N * (N * (N - 1 + B))) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ hμ1 (not_le.mp hcon).le
  have h4 : ((m * (m ! * B ^ m) : ℕ) : ℝ) < 2 ^ (N * (N - 1 + B)) := by
    exact_mod_cast mul_factorial_mul_pow_lt hm
  have h5 : (0 : ℝ) < ‖μ‖ ^ N := by positivity
  nlinarith

end LargeRoot

section Unipotent

-- An integer combination of the binomial coefficients `l.choose i`, for `i ≤ d`, whose last
-- coefficient is not zero is large if `l` is.
private theorem lt_of_abs_sum_choose_le {d l B : ℕ} (hd : 0 < d) {c : ℕ → ℤ}
    (hc : ∀ i < d, |c i| ≤ 2 ^ i * B) (hcd : c d ≠ 0)
    (h : |∑ i ∈ Finset.range (d + 1), (l.choose i : ℤ) * c i| ≤ B) : l < d * (2 ^ d * B + 1) := by
  by_contra! hl
  have hdl : d ≤ l := le_trans (Nat.le_mul_of_pos_right d (Nat.succ_pos _)) hl
  -- the lower terms are at most `2 ^ d * B * l.choose (d - 1)`
  have h1 : ∀ e ≤ d, ∑ i ∈ Finset.range e, (l.choose i : ℤ) * |c i| + B ≤
      2 ^ e * B * l.choose (d - 1) := by
    intro e he
    rcases B.eq_zero_or_pos with rfl | hB
    · refine le_of_eq ?_
      rw [Finset.sum_eq_zero fun i hi => ?_]
      · simp
      · have := hc i ((Finset.mem_range.mp hi).trans_le he)
        rw [Nat.cast_zero, mul_zero, abs_nonpos_iff] at this
        rw [this, abs_zero, mul_zero]
    have hmono : ∀ i < d, l.choose i ≤ l.choose (d - 1) := by
      intro i hi
      have h2 : 2 * d ≤ l := by
        have h3 : 1 ≤ 2 ^ d * B := Nat.mul_pos (Nat.pow_pos two_pos) hB
        calc 2 * d = d * (1 + 1) := by ring
          _ ≤ d * (2 ^ d * B + 1) := Nat.mul_le_mul_left d (Nat.add_le_add_right h3 1)
          _ ≤ l := hl
      have h3 : i ≤ d - 1 := by omega
      induction h3 using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ j hj ih =>
        exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans (ih (by omega))
    induction e with
    | zero =>
      rw [Finset.sum_range_zero, zero_add, pow_zero, one_mul]
      exact_mod_cast Nat.le_mul_of_pos_right B (Nat.choose_pos (by omega))
    | succ e ih =>
      have h2 : (l.choose e : ℤ) * |c e| ≤ l.choose (d - 1) * (2 ^ e * B) :=
        mul_le_mul (by exact_mod_cast hmono e he) (hc e he) (abs_nonneg _) (by positivity)
      have h3 := ih (by omega)
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have h2 : (l.choose d : ℤ) ≤ 2 ^ d * B * l.choose (d - 1) := by
    refine le_trans ?_ (h1 d le_rfl)
    rw [Finset.sum_range_succ] at h
    calc (l.choose d : ℤ) ≤ |(l.choose d : ℤ) * c d| := by
          rw [abs_mul, Nat.abs_cast]
          exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hcd)
      _ = |∑ i ∈ Finset.range d, (l.choose i : ℤ) * c i + (l.choose d : ℤ) * c d -
            ∑ i ∈ Finset.range d, (l.choose i : ℤ) * c i| := by rw [add_sub_cancel_left]
      _ ≤ B + ∑ i ∈ Finset.range d, |(l.choose i : ℤ) * c i| :=
        (abs_sub _ _).trans (add_le_add h (Finset.abs_sum_le_sum_abs _ _))
      _ = _ := by
        rw [add_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, Nat.abs_cast]
  have h3 : l.choose d ≤ 2 ^ d * B * l.choose (d - 1) := by exact_mod_cast h2
  have h4 := Nat.choose_succ_right_eq l (d - 1)
  rw [Nat.sub_add_cancel hd] at h4
  have h5 : l.choose (d - 1) * (l - (d - 1)) ≤ l.choose (d - 1) * (2 ^ d * B * d) := by
    rw [← h4]
    calc l.choose d * d ≤ 2 ^ d * B * l.choose (d - 1) * d := Nat.mul_le_mul_right d h3
      _ = _ := by ring
  have h6 := Nat.le_of_mul_le_mul_left h5 (Nat.choose_pos (by omega))
  have h7 : d * (2 ^ d * B + 1) = 2 ^ d * B * d + d := by ring
  omega

-- The vectors `(P - 1) ^ m *ᵥ y` grow at most like `2 ^ m`.
private theorem abs_sub_one_pow_mulVec_le {P : Matrix ι ι ℤ} {B : ℕ} (m : ℕ) (y : ι → ℤ)
    (h : ∀ p ≤ m, ∀ i, |(P ^ p *ᵥ y) i| ≤ B) (i : ι) : |((P - 1) ^ m *ᵥ y) i| ≤ 2 ^ m * B := by
  induction m generalizing y with
  | zero => simpa using h 0 le_rfl i
  | succ m ih =>
    have h1 : (P - 1) ^ (m + 1) *ᵥ y = (P - 1) ^ m *ᵥ (P *ᵥ y) - (P - 1) ^ m *ᵥ y := by
      rw [pow_succ, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub]
    have h2 := ih (P *ᵥ y) (fun p hp i => by
      rw [mulVec_mulVec, ← pow_succ]
      exact h (p + 1) (by omega) i)
    have h3 := ih y fun p hp i => h p (by omega) i
    rw [h1, Pi.sub_apply, pow_succ]
    calc _ ≤ _ := abs_sub _ _
      _ ≤ 2 ^ m * (B : ℤ) + 2 ^ m * B := add_le_add h2 h3
      _ = 2 ^ m * 2 * B := by ring

-- If a power of `P - 1` kills `x` and `P` does not fix `x`, then the orbit of `x` under `P` visits
-- a ball only at the beginning.
private theorem lt_of_abs_pow_mulVec_le {P : Matrix ι ι ℤ} {x : ι → ℤ} {N B l : ℕ}
    (hx : (P - 1) ^ N *ᵥ x = 0) (hx1 : P *ᵥ x ≠ x)
    (hB : ∀ p, p + 1 < N → ∀ i, |(P ^ p *ᵥ x) i| ≤ B) (hl : ∀ i, |(P ^ l *ᵥ x) i| ≤ B) :
    l < N * (2 ^ N * B + 1) := by
  classical
  have hex : ∃ s, (P - 1) ^ s *ᵥ x = 0 := ⟨N, hx⟩
  obtain ⟨d, hd⟩ : ∃ d, Nat.find hex = d + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => hx1 ?_
    have h1 := Nat.find_spec hex
    rw [h, pow_zero, one_mulVec] at h1
    rw [h1, mulVec_zero]
  have hdN : d + 1 ≤ N := hd ▸ Nat.find_min' hex hx
  have hd1 : (P - 1) ^ (d + 1) *ᵥ x = 0 := hd ▸ Nat.find_spec hex
  have hd0 : (P - 1) ^ d *ᵥ x ≠ 0 := Nat.find_min hex (by omega)
  have hdpos : 0 < d := by
    refine Nat.pos_of_ne_zero fun h => hx1 ?_
    rw [h, zero_add, pow_one, sub_mulVec, one_mulVec, sub_eq_zero] at hd1
    exact hd1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd0
  have hsum : (P ^ l *ᵥ x) i =
      ∑ m ∈ Finset.range (d + 1), (l.choose m : ℤ) * ((P - 1) ^ m *ᵥ x) i := by
    have h1 : P ^ l = ∑ m ∈ Finset.range (l + 1), (l.choose m : ℤ) • (P - 1) ^ m := by
      conv_lhs => rw [← sub_add_cancel P 1, (Commute.one_right (P - 1)).add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [one_pow, mul_one, zsmul_eq_mul, Int.cast_natCast, (Nat.cast_commute _ _).eq]
    have h2 : (P ^ l *ᵥ x) i =
        ∑ m ∈ Finset.range (l + 1), (l.choose m : ℤ) * ((P - 1) ^ m *ᵥ x) i := by
      rw [h1, sum_mulVec, Finset.sum_apply]
      exact Finset.sum_congr rfl fun m _ => by rw [smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [h2]
    trans ∑ m ∈ Finset.range (l + d + 1), (l.choose m : ℤ) * ((P - 1) ^ m *ᵥ x) i
    · refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun m _ hm => ?_
      rw [Nat.choose_eq_zero_of_lt (by simpa using hm), Nat.cast_zero, zero_mul]
    · refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun m _ hm => ?_).symm
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show d + 1 ≤ m by simpa using hm)
      rw [pow_add, ← mulVec_mulVec, hd1, mulVec_zero, Pi.zero_apply, mul_zero]
  have h1 := lt_of_abs_sum_choose_le hdpos (c := fun m => ((P - 1) ^ m *ᵥ x) i)
    (fun m hm => abs_sub_one_pow_mulVec_le m x (fun p hp => hB p (by omega)) i) hi
    (hsum ▸ hl i)
  exact h1.trans_le (Nat.mul_le_mul (by omega) (Nat.add_le_add_right
    (Nat.mul_le_mul_right B (Nat.pow_le_pow_right two_pos (by omega))) 1))

-- A vector that is killed by a power of `A ^ Q - 1` and is not fixed by `A ^ Q` keeps this property
-- along its orbit.
private theorem pow_mulVec_ne {A : Matrix ι ι ℤ} {w : ι → ℤ} {N Q t : ℕ}
    (hw : (A ^ Q - 1) ^ N *ᵥ w = 0) (hw1 : A ^ Q *ᵥ w ≠ w) (ht : t ≤ Q) :
    A ^ Q *ᵥ (A ^ t *ᵥ w) ≠ A ^ t *ᵥ w := by
  intro h
  apply hw1
  set y := (A ^ Q - 1) *ᵥ w with hy
  have h1 : A ^ t *ᵥ y = 0 := by
    rw [hy, sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec, ← pow_add, add_comm, pow_add,
      ← mulVec_mulVec, h, sub_self]
  have h2 : A ^ Q *ᵥ y = 0 := by
    rw [← Nat.sub_add_cancel ht, pow_add, ← mulVec_mulVec, h1, mulVec_zero]
  have h3 : ∀ m : ℕ, (A ^ Q - 1) ^ m *ᵥ y = (-1 : ℤ) ^ m • y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, h2, one_mulVec, zero_sub,
        pow_succ, mul_neg_one, neg_smul, smul_neg]
  have h4 : (A ^ Q - 1) ^ N *ᵥ y = 0 := by
    rw [hy, mulVec_mulVec, ← pow_succ, pow_succ', ← mulVec_mulVec, hw, mulVec_zero]
  rw [h3] at h4
  have h5 : y = 0 := (smul_eq_zero.mp h4).resolve_left (pow_ne_zero _ (by decide))
  rwa [hy, sub_mulVec, one_mulVec, sub_eq_zero] at h5

end Unipotent

section Return

-- The bound for the visits to a ball, stated without the notion of a preperiodic point.
private theorem le_of_abs_pow_mulVec_le_of_ne {A : Matrix ι ι ℤ} {v : ι → ℤ} {N B : ℕ}
    (hN : Fintype.card ι ≤ N) (hv : A ^ (N + (2 * N)!) *ᵥ v ≠ A ^ N *ᵥ v)
    (hB : ∀ j < N * (2 * N)!, ∀ i, |(A ^ j *ᵥ v) i| ≤ B) {k : ℕ}
    (hk : ∀ i, |(A ^ k *ᵥ v) i| ≤ B) : k ≤ N * ((2 * N)! * (2 ^ N * B + 1) + 1) := by
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv (Subsingleton.elim _ _)
  have hN0 : 0 < N := Fintype.card_pos.trans_le hN
  set Q := (2 * N)!
  have hNQ : N ≤ Q := (Nat.le_mul_of_pos_left N two_pos).trans (Nat.self_le_factorial _)
  have hQ0 : 0 < Q := hN0.trans_le hNQ
  rcases exists_root_or_mulVec_eq_zero A v hN with ⟨μ, hμ, hroot⟩ | h0
  · calc k ≤ N + 4 * N * (N * (N - 1 + B)) := le_of_two_le_norm_pow A v hN
          (fun j hj => hB j (hj.trans_le (Nat.le_mul_of_pos_right N hQ0))) hk hμ hroot
      _ = N * (4 * (N * (N - 1 + B)) + 1) := by ring
      _ ≤ N * (Q * (2 ^ N * B + 1) + 1) :=
        Nat.mul_le_mul_left N (Nat.add_le_add_right (four_mul_le N B) 1)
  rcases Nat.lt_or_ge k N with hkN | hkN
  · exact hkN.le.trans (Nat.le_mul_of_pos_right N (Nat.succ_pos _))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkN
  have hw : ∀ p t, (A ^ Q) ^ p *ᵥ (A ^ t *ᵥ (A ^ N *ᵥ v)) = A ^ (N + (Q * p + t)) *ᵥ v := by
    intro p t
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_mul, ← pow_add, ← pow_add]
    congr 2
    ring
  have hx : (A ^ Q - 1) ^ N *ᵥ (A ^ (j % Q) *ᵥ (A ^ N *ᵥ v)) = 0 := by
    have h1 : (A ^ Q - 1) ^ N * A ^ (j % Q) = A ^ (j % Q) * (A ^ Q - 1) ^ N :=
      (((Commute.refl A).pow_left Q).sub_left (Commute.one_left A)).pow_pow N (j % Q)
    rw [mulVec_mulVec, h1, ← mulVec_mulVec, h0, mulVec_zero]
  have hx1 : A ^ Q *ᵥ (A ^ (j % Q) *ᵥ (A ^ N *ᵥ v)) ≠ A ^ (j % Q) *ᵥ (A ^ N *ᵥ v) := by
    refine pow_mulVec_ne h0 ?_ (Nat.mod_lt _ hQ0).le
    rwa [mulVec_mulVec, ← pow_add, add_comm]
  have h1 := lt_of_abs_pow_mulVec_le (l := j / Q) hx hx1
    (fun p hp i => by
      rw [hw]
      refine hB _ ?_ i
      have h2 := Nat.mod_lt j hQ0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
      nlinarith)
    (fun i => by rw [hw, Nat.div_add_mod]; exact hk i)
  calc N + j = N + (Q * (j / Q) + j % Q) := by rw [Nat.div_add_mod]
    _ ≤ N + Q * (j / Q + 1) := by
      rw [Nat.mul_succ]
      exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mod_lt _ hQ0).le _) N
    _ ≤ N + Q * (N * (2 ^ N * B + 1)) := Nat.add_le_add_left (Nat.mul_le_mul_left Q h1) N
    _ = N * (Q * (2 ^ N * B + 1) + 1) := by ring

private theorem iterate_mulVec (A : Matrix ι ι ℤ) (v : ι → ℤ) (k : ℕ) :
    A.mulVec^[k] v = A ^ k *ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', mulVec_mulVec]

/-- **Preperiodic vectors of integer matrices.** Let $N$ be a natural number, and put
$Q = (2N)!$. Let $A$ be a square matrix with integer entries whose size is at most $N$, and let $v$
be a vector with integer entries. Then $v$ is preperiodic under $A$, that is, its orbit
$\{A^k v : k \in \mathbb{N}\}$ is finite, if and only if $A^{N+Q} v = A^N v$. -/
public theorem isPreperiodicPt_mulVec_iff (A : Matrix ι ι ℤ) (v : ι → ℤ) {N : ℕ}
    (hN : Fintype.card ι ≤ N) : Function.IsPreperiodicPt A.mulVec v ↔
      A ^ (N + (2 * N)!) *ᵥ v = A ^ N *ᵥ v := by
  refine ⟨fun h => ?_, fun h => Function.isPreperiodicPt_iff_exists_eq_iterate.mpr
    ⟨N, N + (2 * N)!, Nat.lt_add_of_pos_right (Nat.factorial_pos _), ?_⟩⟩
  · by_contra hv
    obtain ⟨B, hB⟩ := (Set.Finite.image (fun x : ι → ℤ => ∑ i, (x i).natAbs) h).bddAbove
    have h1 : ∀ k i, |(A ^ k *ᵥ v) i| ≤ B := by
      intro k i
      have h2 := hB ⟨_, ⟨k, rfl⟩, rfl⟩
      rw [Int.abs_eq_natAbs, ← iterate_mulVec]
      exact_mod_cast (Finset.single_le_sum (f := fun i => (A.mulVec^[k] v i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h2
    exact absurd (le_of_abs_pow_mulVec_le_of_ne hN hv (fun j _ => h1 j) (h1 _))
      (Nat.not_succ_le_self _)
  · rw [iterate_mulVec, iterate_mulVec, h]

/-- **Visits of an infinite orbit of an integer matrix to a ball.** Let $N$ and $B$ be natural
numbers, and put $Q = (2N)!$. Let $A$ be a square matrix with integer entries whose size is at most
$N$; it may be singular. Let $v$ be a vector with integer entries whose orbit
$\{A^k v : k \in \mathbb{N}\}$ is infinite, and suppose that, for every $j < NQ$, all entries of
$A^j v$ have absolute value at most $B$. If $k$ is a natural number such that all entries of
$A^k v$ have absolute value at most $B$, then $k \le N (Q (2^N B + 1) + 1)$. -/
public theorem le_of_abs_pow_mulVec_le {A : Matrix ι ι ℤ} {v : ι → ℤ} {N B : ℕ}
    (hN : Fintype.card ι ≤ N) (hv : ¬ Function.IsPreperiodicPt A.mulVec v)
    (hB : ∀ j < N * (2 * N)!, ∀ i, |(A ^ j *ᵥ v) i| ≤ B) {k : ℕ}
    (hk : ∀ i, |(A ^ k *ᵥ v) i| ≤ B) : k ≤ N * ((2 * N)! * (2 ^ N * B + 1) + 1) :=
  le_of_abs_pow_mulVec_le_of_ne hN (mt (isPreperiodicPt_mulVec_iff A v hN).mpr hv) hB hk

end Return

section OrbitProblem

private theorem abs_pow_mulVec_le {A : Matrix ι ι ℤ} {v : ι → ℤ} {N a b : ℕ}
    (hN : Fintype.card ι ≤ N) (hA : ∀ i j, |A i j| ≤ a) (hv : ∀ i, |v i| ≤ b) (j : ℕ) (i : ι) :
    |(A ^ j *ᵥ v) i| ≤ (N * a + 1) ^ j * b := by
  induction j generalizing i with
  | zero => simpa using hv i
  | succ j ih =>
    have h1 : (0 : ℤ) ≤ (N * a + 1) ^ j * b := by positivity
    rw [pow_succ', ← mulVec_mulVec]
    calc |(A *ᵥ (A ^ j *ᵥ v)) i| ≤ ∑ l, |A i l * (A ^ j *ᵥ v) l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : ι, (a : ℤ) * ((N * a + 1) ^ j * b) := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i l) (ih l) (abs_nonneg _) (by positivity)
      _ = Fintype.card ι * (a * ((N * a + 1) ^ j * b)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ N * (a * ((N * a + 1) ^ j * b)) := by gcongr
      _ ≤ (N * a + 1) ^ (j + 1) * b := by
        rw [pow_succ]
        linarith

-- An eventually periodic orbit consists of its first vectors.
private theorem exists_lt_pow_mulVec_eq {A : Matrix ι ι ℤ} {v : ι → ℤ} {N Q : ℕ} (hQ : 0 < Q)
    (h : A ^ (N + Q) *ᵥ v = A ^ N *ᵥ v) (k : ℕ) : ∃ j < N + Q, A ^ j *ᵥ v = A ^ k *ᵥ v := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k (N + Q) with hk | hk
    · exact ⟨k, hk, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨j, hj, hjk⟩ := ih (m + N) (by omega)
    refine ⟨j, hj, hjk.trans ?_⟩
    rw [pow_add, ← mulVec_mulVec, ← h, mulVec_mulVec, ← pow_add]

/-- **A search bound for the orbit problem of integer matrices.** Let $N$, $a$ and $b$ be natural
numbers. Let $A$ be a square matrix with integer entries whose size is at most $N$ and whose entries
have absolute value at most $a$, and let $v$ and $w$ be vectors with integer entries of absolute
value at most $b$. Put $Q = (2N)!$ and $B = (Na + 1)^{NQ} b$. Then $w$ lies on the orbit
$\{A^k v : k \in \mathbb{N}\}$ of $v$ if and only if $A^k v = w$ for some natural number
$k \le N (Q (2^N B + 1) + 1)$.

Source: R. Kannan and R. J. Lipton, *Polynomial-time algorithm for the orbit problem*, Journal of
the ACM 33 (1986), 808–821, for the orbit problem and its decidability. Formalized here, with an
explicit bound for $k$. -/
public theorem mem_forwardOrbit_mulVec_iff_exists_le (A : Matrix ι ι ℤ) (v w : ι → ℤ) {N a b : ℕ}
    (hN : Fintype.card ι ≤ N) (hA : ∀ i j, |A i j| ≤ a) (hv : ∀ i, |v i| ≤ b)
    (hw : ∀ i, |w i| ≤ b) : w ∈ Function.forwardOrbit A.mulVec v ↔
      ∃ k ≤ N * ((2 * N)! * (2 ^ N * ((N * a + 1) ^ (N * (2 * N)!) * b) + 1) + 1),
        A ^ k *ᵥ v = w := by
  simp only [Function.mem_forwardOrbit, iterate_mulVec]
  refine ⟨?_, fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩
  rintro ⟨k, rfl⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, Nat.zero_le _, Subsingleton.elim _ _⟩
  have hN0 : 0 < N := Fintype.card_pos.trans_le hN
  by_cases hper : A ^ (N + (2 * N)!) *ᵥ v = A ^ N *ᵥ v
  · obtain ⟨j, hj, hjk⟩ := exists_lt_pow_mulVec_eq (Nat.factorial_pos _) hper k
    refine ⟨j, hj.le.trans ?_, hjk⟩
    generalize 2 ^ N * ((N * a + 1) ^ (N * (2 * N)!) * b) = K
    nlinarith [Nat.le_mul_of_pos_left (2 * N)! hN0, Nat.zero_le (N * (2 * N)! * K)]
  · refine ⟨k, le_of_abs_pow_mulVec_le_of_ne hN hper (fun j hj i => ?_) (fun i => ?_), rfl⟩
    · refine (abs_pow_mulVec_le hN hA hv j i).trans ?_
      exact_mod_cast Nat.mul_le_mul_right b (Nat.pow_le_pow_right (Nat.succ_pos _) hj.le)
    · refine (hw i).trans ?_
      exact_mod_cast Nat.le_mul_of_pos_left b (Nat.pow_pos (Nat.succ_pos _))

end OrbitProblem

end Matrix
