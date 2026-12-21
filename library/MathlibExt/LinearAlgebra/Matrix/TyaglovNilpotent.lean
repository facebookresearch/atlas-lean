/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! # An explicit nilpotent matrix with Tyaglov's signs in every order -/

@[expose] public section

namespace MathlibExt.LinearAlgebra.TyaglovSignPatternSpectrallyArbitraryAIMAnalysisProblem140Wanted

/-- Tyaglov's tridiagonal sign pattern `S_n` (AimPL, Stability and hyperbolicity, Problem 2.4), as
a matrix of signs indexed by `Fin n`: `+` on the superdiagonal and in the first diagonal position,
`-` on the subdiagonal and in the last diagonal position, `0` elsewhere. For `n ≥ 2` the two
diagonal corners `0` and `n - 1` are distinct. -/
def tyaglovPattern (n : ℕ) (i j : Fin n) : SignType :=
  if (j : ℕ) = i + 1 then 1
  else if (i : ℕ) = j + 1 then -1
  else if i = j ∧ (i : ℕ) = 0 then 1
  else if i = j ∧ (i : ℕ) + 1 = n then -1
  else 0

end MathlibExt.LinearAlgebra.TyaglovSignPatternSpectrallyArbitraryAIMAnalysisProblem140Wanted

namespace Matrix

open MathlibExt.LinearAlgebra.TyaglovSignPatternSpectrallyArbitraryAIMAnalysisProblem140Wanted
open Polynomial Polynomial.Chebyshev Real

variable {n : ℕ}

private noncomputable def angle (i : Fin n) : ℝ := (2 * (i : ℝ) + 1) * π / (2 * n)
private noncomputable def step (n : ℕ) : ℝ := π / n

private lemma angle_bounds (i : Fin n) : 0 < angle i ∧ angle i < π := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (i.pos)
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  unfold angle
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_pos pi_pos (show 0 < 2 * (n : ℝ) - (2 * i + 1) by linarith)]

private def prevIdx (i : Fin n) : Fin n := ⟨i.val - 1, by omega⟩
private def nextIdx (i : Fin n) : Fin n := if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i

private noncomputable def diffMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => ((if j = prevIdx i then 1 else 0) - (if j = nextIdx i then 1 else 0)) /
    (2 * sin (angle i))

private lemma diff_apply (v : Fin n → ℝ) (i : Fin n) :
    (diffMatrix n *ᵥ v) i = (v (prevIdx i) - v (nextIdx i)) / (2 * sin (angle i)) := by
  classical
  simp only [diffMatrix, mulVec, dotProduct, of_apply, sub_mul, div_eq_mul_inv,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  simp [mul_comm]

-- The repeated boundary values are precisely the reflected cosine samples at the two endpoints.
private lemma cos_prev (k : ℕ) (i : Fin n) :
    cos (k * angle (prevIdx i)) = cos (k * (angle i - step n)) := by
  by_cases h : i.val = 0
  · have hp : prevIdx i = i := Fin.ext (by simp [prevIdx, h])
    rw [hp]
    have e : angle i - step n = -angle i := by dsimp [angle, step]; rw [h]; ring
    rw [e, mul_neg, cos_neg]
  · congr 1; congr 1
    dsimp [angle, step, prevIdx]
    rw [Nat.cast_sub (by omega : 1 ≤ i.val)]
    ring

private lemma cos_next (k : ℕ) (i : Fin n) :
    cos (k * angle (nextIdx i)) = cos (k * (angle i + step n)) := by
  by_cases h : i.val + 1 < n
  · congr 1; congr 1
    simp [angle, step, nextIdx, h]; ring
  · rw [show nextIdx i = i by simp [nextIdx, h]]
    have hi : (i : ℝ) + 1 = n := by exact_mod_cast (show i.val + 1 = n by omega)
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
    have e : (k : ℝ) * (angle i + step n) = k * (2 * π) - k * angle i := by
      dsimp [angle, step]; field_simp; rw [← hi]; ring
    rw [e, cos_nat_mul_two_pi_sub]

private noncomputable def sample (n : ℕ) : ℝ[X] →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun i => Polynomial.leval (cos (angle i))

private lemma sample_T (k : ℕ) (i : Fin n) : sample n (T ℝ k) i = cos (k * angle i) := by
  simp [sample]

private lemma diff_T_succ (k : ℕ) : diffMatrix n *ᵥ sample n (T ℝ (k + 1 : ℕ)) =
    sin ((k + 1 : ℝ) * step n) • sample n (U ℝ k) := by
  funext i
  rw [diff_apply, sample_T, sample_T, cos_prev, cos_next]
  change _ = sin _ * (U ℝ (k : ℤ)).eval (cos (angle i))
  push_cast
  rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  apply (div_eq_iff (mul_ne_zero two_ne_zero (sin_pos_of_pos_of_lt_pi
    (angle_bounds i).1 (angle_bounds i).2).ne')).mpr
  have h := U_real_cos (angle i) (k : ℤ)
  push_cast at h
  linear_combination -2 * sin (((k : ℝ) + 1) * step n) * h

private lemma nodes_injective (n : ℕ) : Function.Injective (fun i : Fin n => cos (angle i)) := by
  intro i j hij
  have e := strictAntiOn_cos.injOn ⟨(angle_bounds i).1.le, (angle_bounds i).2.le⟩
    ⟨(angle_bounds j).1.le, (angle_bounds j).2.le⟩ hij
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  unfold angle at e
  apply Fin.ext
  have h := (div_left_inj₀ (mul_ne_zero two_ne_zero hn)).mp e
  have h' := mul_right_cancel₀ pi_ne_zero h
  exact_mod_cast (by linarith : (i : ℝ) = j)

private lemma diff_pow_zero (n : ℕ) : diffMatrix n ^ n = 0 := by
  let L := toLin' (diffMatrix n)
  have hconst : L (sample n (T ℝ (0 : ℤ))) = 0 := by
    ext i; change (diffMatrix n *ᵥ _) i = 0
    rw [diff_apply]; simp [sample]
  -- All vectors sampled from degree < k are killed by the k-th power, since each step
  -- decreases degree. The Chebyshev basis reduces the induction to a single polynomial.
  have hkill (k : ℕ) : degreeLT ℝ k ≤ (LinearMap.ker (L ^ k)).comap (sample n) := by
    induction k with
    | zero =>
      intro p hp
      have e : p = 0 := by
        by_contra h
        rw [mem_degreeLT, degree_eq_natDegree h] at hp
        exact_mod_cast (Nat.not_lt_zero _ (by exact_mod_cast hp))
      rw [e]; exact Submodule.zero_mem _
    | succ k ih =>
      rw [← (chebyshevTSequence ℝ).span_degreeLT (fun j _ =>
        isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr ((chebyshevTSequence ℝ).ne_zero j))),
        Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      change (L ^ (k + 1)) (sample n (T ℝ j)) = 0
      rw [pow_succ, mul_apply_eq_comp]
      cases j with
      | zero => simp only [Nat.cast_zero, hconst, map_zero]
      | succ j =>
        have hj' : j < k := by change j + 1 < k + 1 at hj; omega
        have hy := ih (show U ℝ (j : ℤ) ∈ degreeLT ℝ k by
          rw [mem_degreeLT, degree_U_natCast]; exact_mod_cast hj')
        change (L ^ k) (sample n (U ℝ j)) = 0 at hy
        rw [show L (sample n (T ℝ (j + 1 : ℕ))) = _ from diff_T_succ j, map_smul, hy, smul_zero]
  apply (toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℝ ≃ₐ[ℝ] _).injective
  rw [map_pow, map_zero]
  apply LinearMap.ext
  intro v
  let P := Lagrange.interpolate Finset.univ (fun i : Fin n => cos (angle i)) v
  have hp : P ∈ degreeLT ℝ n := by
    rw [mem_degreeLT]
    simpa [P] using Lagrange.degree_interpolate_lt v (nodes_injective n).injOn (s := Finset.univ)
  have he : sample n P = v := funext fun j =>
    Lagrange.eval_interpolate_at_node v (nodes_injective n).injOn (Finset.mem_univ j)
  have hv := hkill n hp
  change (L ^ n) (sample n P) = 0 at hv
  rw [he] at hv
  exact hv

-- The transpose of the reflected difference matrix has the prescribed corner signs.
private lemma sign_entries (hn : 2 ≤ n) (i j : Fin n) :
    (if i = prevIdx j then (1 : ℝ) else 0) - (if i = nextIdx j then 1 else 0) =
      (tyaglovPattern n i j : ℝ) := by
  classical
  by_cases h : j.val + 1 < n <;>
    simp [tyaglovPattern, prevIdx, nextIdx, h, Fin.ext_iff] <;>
    split_ifs <;> norm_num <;> omega

-- From the first row one can reach at most k columns to the right in k steps.
-- At the frontier there is exactly one path, using only positive superdiagonal entries.
private lemma penultimate_pow_ne_zero (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hsign : ∀ i j, SignType.sign (A i j) = tyaglovPattern n i j) : A ^ (n - 1) ≠ 0 := by
  let z : Fin n := ⟨0, by omega⟩
  have band (i j : Fin n) (h : i.val + 1 < j.val) : A i j = 0 := by
    apply sign_eq_zero_iff.mp
    rw [hsign]
    simp [tyaglovPattern, Fin.ext_iff, show j.val ≠ i.val + 1 by omega,
      show i.val ≠ j.val + 1 by omega, show i.val ≠ j.val by omega]
  have edge (i j : Fin n) (h : j.val = i.val + 1) : 0 < A i j := by
    apply sign_eq_one_iff.mp
    simp [hsign, tyaglovPattern, h]
  have front (k : ℕ) : (∀ j : Fin n, k < j.val → (A ^ k) z j = 0) ∧
      ∀ j : Fin n, j.val = k → 0 < (A ^ k) z j := by
    induction k with
    | zero =>
      constructor <;> intro j hj
      · have hz : z ≠ j := by intro e; exact hj.ne (congrArg Fin.val e)
        simp [hz]
      · have hz : z = j := Fin.ext hj.symm
        simp [hz]
    | succ k ih =>
      constructor <;> intro j hj <;> rw [pow_succ, Matrix.mul_apply]
      · apply Finset.sum_eq_zero
        intro l _
        by_cases hl : k < l.val
        · simp [ih.1 l hl]
        · simp [band l j (by omega)]
      · let m : Fin n := ⟨k, by omega⟩
        rw [Finset.sum_eq_single m]
        · exact mul_pos (ih.2 m rfl) (edge m j hj)
        · intro l _ hl
          by_cases hk : k < l.val
          · simp [ih.1 l hk]
          · have hne : l.val ≠ k := fun e => hl (Fin.ext e)
            simp [band l j (by omega)]
        · simp
  let last : Fin n := ⟨n - 1, by omega⟩
  have h := (front (n - 1)).2 last rfl
  intro hz
  simp [hz] at h

/-- **An explicit nilpotent realization of Tyaglov's tridiagonal sign pattern in every order.**
For $n\ge2$, let $S$ have positive superdiagonal and upper-left entry, negative subdiagonal
and lower-right entry, and zeros elsewhere. Divide column $j$ of $S$ (using $0$-based indices
and entries $0,\pm1$) by $2\sin((2j+1)\pi/(2n))$. The resulting real matrix has precisely the
signs of $S$ and nilpotency index exactly $n$: its $n$th power vanishes but its $(n-1)$st does not.

Source: K. R. Driessel, *A relation between some special centro-skew, near-Toeplitz,
tridiagonal matrices and circulant matrices*,
[arXiv:1102.1953v2](https://arxiv.org/pdf/1102.1953v2), Introduction, Proposition 1, p. 2,
for nilpotence of the row-scaled matrix, attributed there to Behn and coauthors. The negative
transpose gives Tyaglov's corner convention; the exact nilpotency index is derived here. -/
public theorem tyaglov_nilpotent_realization (n : ℕ) (hn : 2 ≤ n) :
    let A : Matrix (Fin n) (Fin n) ℝ := of fun i j =>
      (tyaglovPattern n i j : ℝ) / (2 * sin ((2 * (j : ℝ) + 1) * π / (2 * n)))
    (∀ i j, SignType.sign (A i j) = tyaglovPattern n i j) ∧ A ^ n = 0 ∧ A ^ (n - 1) ≠ 0 := by
  intro A
  have hA : A = (diffMatrix n)ᵀ := by
    ext i j
    change (tyaglovPattern n i j : ℝ) / _ = _ / _
    rw [sign_entries hn]; rfl
  have hs (i j : Fin n) : SignType.sign (A i j) = tyaglovPattern n i j := by
    have hp := sin_pos_of_pos_of_lt_pi (angle_bounds j).1 (angle_bounds j).2
    change SignType.sign ((tyaglovPattern n i j : ℝ) / (2 * sin (angle j))) = _
    rw [div_eq_mul_inv, sign_mul, sign_pos (inv_pos.mpr (mul_pos (by norm_num) hp)), mul_one]
    cases tyaglovPattern n i j <;> norm_num [SignType.cast]
  refine ⟨hs, ?_, penultimate_pow_ne_zero hn A hs⟩
  rw [hA, ← transpose_pow, diff_pow_zero, transpose_zero]

end Matrix
