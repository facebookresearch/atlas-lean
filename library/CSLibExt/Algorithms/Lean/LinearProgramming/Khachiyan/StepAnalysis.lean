/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.LinearProgramming.Khachiyan.Algorithm
public import MathlibExt.Analysis.Convex.LinearFeasibility.ApproximateEllipsoid

/-!
# Khachiyan's ellipsoid method: error of one rounded step

The method stores a centre $u$ and a matrix $Q$ as integers; they stand for the real centre
$a = 2^{-p} u$ and the real matrix $A = 2^{-p} Q$ (`toVec`, `toMat`). This file compares one
rounded central cut (`cutStep`) with the exact central-cut step of
`MathlibExt.Analysis.Convex.EllipsoidMethod`, which replaces $a$ by $a - \frac{1}{d+1} b$ and $A$
by $\frac{d^2}{d^2-1}\bigl(A - \frac{2}{d+1} b b^{\mathsf T}\bigr)$ with
$b = A c / \sqrt{c^{\mathsf T} A c}$. Suppose that $A$ is positive definite with
$v^{\mathsf T} A v \ge \rho_0^2 |v|^2$ for all $v$ and entries of absolute value at most
$M \ge 1$, and that the cut vector $c$ is a nonzero integer vector. Then each entry of the rounded
centre is within $2^{-p} + \delta_b$ of the exact one and each entry of the rounded matrix within
$2^{-p} + \delta_b (2M + 1)$, where $\delta_b = 2^{-p}(1 + 2M/\rho_0)$ (`cutStep_close`).

## References

* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*
  (§3.2, (3.2.6)–(3.2.7), p. 88)][grotschel1988geometric]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LinearProgramming.Khachiyan

open Matrix MathlibExt.Analysis.Convex.EllipsoidMethod MathlibExt.Analysis.Convex.LinearFeasibility

/-! ### List lemmas -/

-- The `i`-th entry (default `x`) of `(List.range d).map f` is `f i` for `i < d` and `x` otherwise.
private theorem getD_map_range {α : Type*} (d i : ℕ) (f : ℕ → α) (x : α) :
    ((List.range d).map f).getD i x = if i < d then f i else x := by
  by_cases h : i < d <;> simp [List.getD_eq_getElem?_getD, h]

-- The sum of `(List.range d).map f` is the sum of `f i` over `i < d`.
private theorem sum_map_range {β : Type*} [AddCommMonoid β] (d : ℕ) (f : ℕ → β) :
    ((List.range d).map f).sum = ∑ i : Fin d, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction d with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- **The truncated dot product as a sum.** For finite sequences $u$ and $v$ of integers, the
truncated dot product of length $d$ is $\sum_{j<d} u_j v_j$, where entries beyond the end of a
sequence count as $0$. -/
theorem dotD_eq (d : ℕ) (u v : List ℤ) :
    dotD d u v = ∑ j : Fin d, u.getD j 0 * v.getD j 0 := by
  rw [dotD, sum_map_range]

/-! ### Real views of the state -/

/-- **Real vector of a stored centre.** For a finite sequence $u$ of integers, the vector of
$\mathbb{R}^d$ with entries $u_i 2^{-p}$ for $i < d$, where missing entries count as $0$. -/
noncomputable def toVec (d p : ℕ) (u : List ℤ) : Fin d → ℝ :=
  fun i => (u.getD i 0 : ℝ) / 2 ^ p

/-- **Real matrix of a stored matrix.** For a finite sequence $Q$ of rows of integers, the
$d \times d$ real matrix with entries $Q_{ij} 2^{-p}$ for $i, j < d$, where missing entries count as
$0$. -/
noncomputable def toMat (d p : ℕ) (Q : List (List ℤ)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ((Q.getD i []).getD j 0 : ℝ) / 2 ^ p

/-- **Real vector of an integer sequence.** For a finite sequence $c$ of integers, the vector of
$\mathbb{R}^d$ with entries $c_i$ for $i < d$, where missing entries count as $0$. -/
noncomputable def intVec (d : ℕ) (c : List ℤ) : Fin d → ℝ :=
  fun i => (c.getD i 0 : ℝ)

private theorem cast_mulVecD (d p : ℕ) (Q : List (List ℤ)) (c : List ℤ) (i : Fin d) :
    (((mulVecD d Q c).getD i 0 : ℤ) : ℝ) = 2 ^ p * (toMat d p Q *ᵥ intVec d c) i := by
  simp only [mulVecD, getD_map_range, i.isLt, ↓reduceIte, dotD_eq]
  simp only [Int.cast_sum, Int.cast_mul, mulVec, dotProduct, toMat, intVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private theorem cast_dotD_mulVecD (d p : ℕ) (Q : List (List ℤ)) (c : List ℤ) :
    ((dotD d c (mulVecD d Q c) : ℤ) : ℝ) =
      2 ^ p * (intVec d c ⬝ᵥ (toMat d p Q *ᵥ intVec d c)) := by
  rw [dotD_eq]
  simp only [Int.cast_sum, Int.cast_mul, dotProduct, Finset.mul_sum, intVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cast_mulVecD d p]
  ring

/-! ### Floors -/

private theorem cast_ediv_le {x y : ℤ} (hy : 0 < y) : ((x / y : ℤ) : ℝ) ≤ (x : ℝ) / y := by
  rw [le_div_iff₀ (by exact_mod_cast hy)]
  exact_mod_cast Int.ediv_mul_le x hy.ne'

private theorem lt_cast_ediv_add_one {x y : ℤ} (hy : 0 < y) :
    (x : ℝ) / y < ((x / y : ℤ) : ℝ) + 1 := by
  rw [div_lt_iff₀ (by exact_mod_cast hy)]
  exact_mod_cast Int.lt_ediv_add_one_mul_self x hy

private theorem abs_cast_ediv_sub_le {x y : ℤ} (hy : 0 < y) :
    |((x / y : ℤ) : ℝ) - (x : ℝ) / y| ≤ 1 := by
  have h1 := cast_ediv_le (x := x) hy
  have h2 := lt_cast_ediv_add_one (x := x) hy
  rw [abs_le]; constructor <;> linarith

/-! ### The rounded root -/

-- With `G = cᵀ A c` for the real views, if `2^p √G ≥ 1` then `cutRoot` is the integer part of
-- `2^p √G`.
private theorem cutRoot_spec (d p : ℕ) (Q : List (List ℤ)) (c : List ℤ)
    (hG : 1 ≤ 2 ^ p * √(intVec d c ⬝ᵥ (toMat d p Q *ᵥ intVec d c))) :
    1 ≤ cutRoot d p c (mulVecD d Q c) ∧
      (cutRoot d p c (mulVecD d Q c) : ℝ) ≤ 2 ^ p * √(intVec d c ⬝ᵥ (toMat d p Q *ᵥ intVec d c)) ∧
      2 ^ p * √(intVec d c ⬝ᵥ (toMat d p Q *ᵥ intVec d c)) <
        (cutRoot d p c (mulVecD d Q c) : ℝ) + 1 := by
  set G := intVec d c ⬝ᵥ (toMat d p Q *ᵥ intVec d c) with hGdef
  set g := dotD d c (mulVecD d Q c) with hgdef
  have hgG : (g : ℝ) = 2 ^ p * G := cast_dotD_mulVecD d p Q c
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  have hGpos : 0 < G := by
    by_contra h
    push Not at h
    rw [Real.sqrt_eq_zero'.mpr h, mul_zero] at hG
    linarith
  have hg : 0 < g := by
    have : (0 : ℝ) < g := by rw [hgG]; positivity
    exact_mod_cast this
  set N := g.toNat * 2 ^ p with hN
  have hNr : (N : ℝ) = (2 ^ p * √G) ^ 2 := by
    rw [hN, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, Real.sq_sqrt hGpos.le]
    have : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hg.le
    rw [this, hgG]; ring
  set s := Nat.sqrt N with hs
  have hs1 : ((s : ℝ)) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
  have hs2 : (N : ℝ) < ((s : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' N
  set X := 2 ^ p * √G with hX
  have hX0 : 0 ≤ X := by positivity
  rw [hNr] at hs1 hs2
  have hsX : (s : ℝ) ≤ X := by
    exact (pow_le_pow_iff_left₀ (by positivity) hX0 two_ne_zero).mp hs1
  have hXs : X < (s : ℝ) + 1 := by
    exact (pow_lt_pow_iff_left₀ hX0 (by positivity) two_ne_zero).mp hs2
  have hs1' : 1 ≤ s := by
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  have hroot : cutRoot d p c (mulVecD d Q c) = (s : ℤ) := by
    rw [cutRoot, ← hgdef, ← hN, ← hs, max_eq_right hs1']
  rw [hroot]
  refine ⟨by exact_mod_cast hs1', by exact_mod_cast hsX, by exact_mod_cast hXs⟩

/-! ### Real error estimates -/

-- Error of a rounded quotient: if `ĥ ≤ γ < ĥ + ε₀` and `β̂` is within `ε₀` below `x / ĥ`, then
-- `β̂` is within `ε₀ (1 + 2M/ρ₀)` of `x / γ`, provided `|x| ≤ M γ` and `2 ε₀ ≤ ρ₀ ≤ γ`.
private theorem dir_err {x γ hh βh M ε0 ρ0 : ℝ} (hρ0 : 0 < ρ0) (hγ : ρ0 ≤ γ) (hε : 0 < ε0)
    (h2ε : 2 * ε0 ≤ ρ0) (hM : 0 ≤ M) (hx : |x| ≤ M * γ) (hh1 : hh ≤ γ) (hh2 : γ < hh + ε0)
    (hβ1 : βh ≤ x / hh) (hβ2 : x / hh < βh + ε0) :
    |βh - x / γ| ≤ ε0 * (1 + 2 * M / ρ0) := by
  have hhpos : ρ0 / 2 < hh := by linarith
  have hh0 : 0 < hh := by linarith
  have hγ0 : 0 < γ := by linarith
  have e1 : |βh - x / hh| ≤ ε0 := by rw [abs_le]; constructor <;> linarith
  have e2 : |x / hh - x / γ| ≤ 2 * M * ε0 / ρ0 := by
    have e : x / hh - x / γ = x * (γ - hh) / (hh * γ) := by field_simp
    rw [e, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.2 hh1), abs_of_pos (mul_pos hh0 hγ0),
      div_le_div_iff₀ (mul_pos hh0 hγ0) hρ0]
    have h1 : |x| * (γ - hh) ≤ M * γ * ε0 :=
      mul_le_mul hx (by linarith) (by linarith) (by positivity)
    have h2 : M * γ * ε0 * ρ0 ≤ 2 * M * ε0 * (hh * γ) := by
      have : 0 ≤ M * γ * ε0 := by positivity
      nlinarith
    nlinarith
  calc |βh - x / γ| = |(βh - x / hh) + (x / hh - x / γ)| := by ring_nf
    _ ≤ |βh - x / hh| + |x / hh - x / γ| := abs_add_le _ _
    _ ≤ ε0 + 2 * M * ε0 / ρ0 := add_le_add e1 e2
    _ = ε0 * (1 + 2 * M / ρ0) := by ring

private theorem one_le_dotProduct_intVec {d : ℕ} {c : List ℤ} (hc : intVec d c ≠ 0) :
    1 ≤ intVec d c ⬝ᵥ intVec d c := by
  obtain ⟨i, hi⟩ : ∃ i, intVec d c i ≠ 0 := Function.ne_iff.mp hc
  have hi' : c.getD i 0 ≠ 0 := by intro h; apply hi; simp only [intVec, h, Int.cast_zero]
  have h1 : (1 : ℝ) ≤ intVec d c i * intVec d c i := by
    have : (1 : ℤ) ≤ c.getD i 0 * c.getD i 0 := by
      rcases lt_or_gt_of_ne hi' with h | h <;> nlinarith
    simp only [intVec]; exact_mod_cast this
  calc (1 : ℝ) ≤ intVec d c i * intVec d c i := h1
    _ ≤ ∑ j, intVec d c j * intVec d c j :=
      Finset.single_le_sum (f := fun j => intVec d c j * intVec d c j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

/-! ### Error of one rounded step -/

private theorem toVec_nextCenterD (d p : ℕ) (u bv : List ℤ) (i : Fin d) :
    toVec d p (nextCenterD d u bv) i =
      ((u.getD i 0 - bv.getD i 0 / ((d : ℤ) + 1) : ℤ) : ℝ) / 2 ^ p := by
  simp only [toVec, nextCenterD, getD_map_range, i.isLt, ↓reduceIte]

private theorem toMat_nextMatrixD (d p : ℕ) (Q : List (List ℤ)) (bv : List ℤ) (i j : Fin d) :
    toMat d p (nextMatrixD d p Q bv) i j =
      (((d : ℤ) ^ 2 * (((d : ℤ) + 1) * pow2 p * (Q.getD i []).getD j 0 -
          2 * bv.getD i 0 * bv.getD j 0) / (((d : ℤ) ^ 2 - 1) * ((d : ℤ) + 1) * pow2 p) : ℤ) : ℝ) /
        2 ^ p := by
  simp only [toMat, nextMatrixD, getD_map_range, i.isLt, j.isLt, ↓reduceIte]

/-- **The power of two as a real number.** The integer $2^p$, read as a real number, is the real
number $2^p$. -/
theorem cast_pow2 (p : ℕ) : ((pow2 p : ℤ) : ℝ) = 2 ^ p := by
  simp [pow2]

-- The cut-direction factor `d² / (d² - 1) · 2 / (d + 1)` is at most `1` for `d ≥ 2`.
private theorem cutFactor_le_one {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) * (2 / ((d : ℝ) + 1)) ≤ 1 := by
  have hx : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  rw [div_mul_div_comm, div_le_one (by positivity)]
  nlinarith

/-- **Error of one rounded central cut.** Let $d \ge 2$ and $\rho_0 > 0$. Let $Q$ be a stored matrix
whose real matrix $A = 2^{-p} Q$ is positive definite, has entries of absolute value at most
$M \ge 1$, and satisfies $v^{\mathsf T} A v \ge \rho_0^2 |v|^2$ for every $v \in \mathbb{R}^d$. Let
$u$ be a stored centre with real centre $a = 2^{-p} u$, and let $c$ be an integer vector with
$c \ne 0$. Suppose that $2 \cdot 2^{-p} \le \rho_0$ and that
$\delta_b = 2^{-p}(1 + 2M/\rho_0) \le 1$. Then each entry of the real centre of the rounded central
cut with $c$ differs from the corresponding entry of the exact centre
$a - \frac{1}{d+1} \frac{A c}{\sqrt{c^{\mathsf T} A c}}$ by at most $2^{-p} + \delta_b$. Each entry
of its real matrix differs from the corresponding entry of the exact matrix
$\frac{d^2}{d^2-1}\bigl(A - \frac{2}{d+1} \frac{A c c^{\mathsf T} A}{c^{\mathsf T} A c}\bigr)$ by at
most $2^{-p} + \delta_b (2M + 1)$. -/
theorem cutStep_close {d p : ℕ} (hd : 2 ≤ d) (u c : List ℤ) (Q : List (List ℤ)) {M ρ0 : ℝ}
    (hA : (toMat d p Q).PosDef) (hM1 : 1 ≤ M) (hM : ∀ i j, |toMat d p Q i j| ≤ M)
    (hρ0 : 0 < ρ0) (hquad : ∀ v, ρ0 ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (toMat d p Q *ᵥ v))
    (hc : intVec d c ≠ 0) (hp : 2 * ((2 : ℝ) ^ p)⁻¹ ≤ ρ0)
    (hδ : ((2 : ℝ) ^ p)⁻¹ * (1 + 2 * M / ρ0) ≤ 1) :
    (∀ i, |toVec d p (cutStep d p u Q c).1 i -
        nextCenter (toVec d p u) (toMat d p Q) (intVec d c) i| ≤
          ((2 : ℝ) ^ p)⁻¹ + ((2 : ℝ) ^ p)⁻¹ * (1 + 2 * M / ρ0)) ∧
    (∀ i j, |toMat d p (cutStep d p u Q c).2 i j -
        nextMatrix (toMat d p Q) (intVec d c) i j| ≤
          ((2 : ℝ) ^ p)⁻¹ + ((2 : ℝ) ^ p)⁻¹ * (1 + 2 * M / ρ0) * (2 * M + 1)) := by
  set A := toMat d p Q with hAdef
  set cv := intVec d c with hcvdef
  set G := cv ⬝ᵥ (A *ᵥ cv) with hGdef
  set ε0 : ℝ := ((2 : ℝ) ^ p)⁻¹ with hε0
  set δb := ε0 * (1 + 2 * M / ρ0) with hδb
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  have hε0pos : 0 < ε0 := by positivity
  have hPε : (2 : ℝ) ^ p * ε0 = 1 := by rw [hε0]; field_simp
  have hcc := one_le_dotProduct_intVec hc
  have hG : ρ0 ^ 2 ≤ G := by
    have := hquad cv
    nlinarith [sq_nonneg ρ0]
  have hγ : ρ0 ≤ √G := Real.le_sqrt_of_sq_le hG
  have hγpos : 0 < √G := lt_of_lt_of_le hρ0 hγ
  have h2p : 1 ≤ 2 ^ p * √G := by nlinarith
  obtain ⟨hh1, hhle, hhlt⟩ := cutRoot_spec d p Q c h2p
  set h := cutRoot d p c (mulVecD d Q c) with hhdef
  set w := mulVecD d Q c with hwdef
  set bv := cutDir d p w h with hbvdef
  set hh : ℝ := (h : ℝ) / 2 ^ p with hhh
  have hh_le : hh ≤ √G := by
    rw [hhh, div_le_iff₀ hP]; linarith [hhle]
  have hh_lt : √G < hh + ε0 := by
    have : 2 ^ p * √G < 2 ^ p * (hh + ε0) := by
      rw [mul_add, hhh, mul_div_cancel₀ _ hP.ne', hPε]; exact hhlt
    exact lt_of_mul_lt_mul_left this hP.le
  have hpos : (0 : ℤ) < h := by omega
  have hcd : ∀ i, cutDirection A cv i = (A *ᵥ cv) i / √G := by
    intro i; simp [cutDirection, div_eq_inv_mul, hGdef]
  have hb_le : ∀ i, |cutDirection A cv i| ≤ M := by
    intro i
    rw [hcd, abs_div, abs_of_pos hγpos, div_le_iff₀ hγpos]
    exact abs_mulVec_le_of_posSemidef hA.posSemidef hM1 hM cv i
  have hbv : ∀ i : Fin d, |((bv.getD i 0 : ℤ) : ℝ) / 2 ^ p - cutDirection A cv i| ≤ δb := by
    intro i
    have hx := abs_mulVec_le_of_posSemidef hA.posSemidef hM1 hM cv i
    rw [hcd]
    have hbvi : bv.getD i 0 = w.getD i 0 * pow2 p / h := by
      simp only [hbvdef, cutDir, getD_map_range, i.isLt, ↓reduceIte]
    have hwi : ((w.getD i 0 : ℤ) : ℝ) = 2 ^ p * (A *ᵥ cv) i := cast_mulVecD d p Q c i
    have f1 := cast_ediv_le (x := w.getD i 0 * pow2 p) hpos
    have f2 := lt_cast_ediv_add_one (x := w.getD i 0 * pow2 p) hpos
    rw [← hbvi] at f1 f2
    have key : ((w.getD i 0 * pow2 p : ℤ) : ℝ) / (h : ℝ) = 2 ^ p * ((A *ᵥ cv) i / hh) := by
      rw [Int.cast_mul, hwi, cast_pow2, hhh]; field_simp
    rw [key] at f1 f2
    have hdiv : ((bv.getD i 0 : ℤ) : ℝ) / 2 ^ p = (bv.getD i 0 : ℝ) * ε0 := by
      rw [hε0, div_eq_mul_inv]
    rw [hdiv]
    refine dir_err hρ0 hγ hε0pos hp (by linarith) hx hh_le hh_lt ?_ ?_
    · calc (bv.getD i 0 : ℝ) * ε0 ≤ 2 ^ p * ((A *ᵥ cv) i / hh) * ε0 :=
            mul_le_mul_of_nonneg_right f1 hε0pos.le
        _ = (A *ᵥ cv) i / hh := by rw [mul_comm (2 ^ p : ℝ), mul_assoc, hPε, mul_one]
    · calc (A *ᵥ cv) i / hh = 2 ^ p * ((A *ᵥ cv) i / hh) * ε0 := by
            rw [mul_comm (2 ^ p : ℝ), mul_assoc, hPε, mul_one]
        _ < ((bv.getD i 0 : ℝ) + 1) * ε0 := mul_lt_mul_of_pos_right f2 hε0pos
        _ = (bv.getD i 0 : ℝ) * ε0 + ε0 := by ring
  have hdpos : (0 : ℤ) < (d : ℤ) + 1 := by omega
  have hdR : (((d : ℤ) + 1 : ℤ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [show (cutStep d p u Q c).1 = nextCenterD d u bv from rfl, toVec_nextCenterD]
    have hF := abs_cast_ediv_sub_le (x := bv.getD i 0) hdpos
    rw [hdR] at hF
    have hbi := hbv i
    set F : ℝ := ((bv.getD i 0 / ((d : ℤ) + 1) : ℤ) : ℝ)
    set B : ℝ := (bv.getD i 0 : ℝ)
    set b := cutDirection A cv i
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have e : ((u.getD i 0 - bv.getD i 0 / ((d : ℤ) + 1) : ℤ) : ℝ) / 2 ^ p -
        nextCenter (toVec d p u) A cv i =
          -((F - B / ((d : ℝ) + 1)) * ε0) - (B / 2 ^ p - b) / ((d : ℝ) + 1) := by
      simp only [nextCenter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toVec, Int.cast_sub]
      rw [hε0]; field_simp; ring
    rw [e]
    calc |-((F - B / ((d : ℝ) + 1)) * ε0) - (B / 2 ^ p - b) / ((d : ℝ) + 1)|
        ≤ |(F - B / ((d : ℝ) + 1)) * ε0| + |(B / 2 ^ p - b) / ((d : ℝ) + 1)| := by
          rw [sub_eq_add_neg]
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_neg]
      _ ≤ 1 * ε0 + δb / 1 := by
          rw [abs_mul, abs_of_pos hε0pos, abs_div, abs_of_pos hd1]
          gcongr
          · linarith
      _ = ε0 + δb := by ring
  · rw [show (cutStep d p u Q c).2 = nextMatrixD d p Q bv from rfl, toMat_nextMatrixD]
    have hden : (0 : ℤ) < ((d : ℤ) ^ 2 - 1) * ((d : ℤ) + 1) * pow2 p := by
      have h1 : (0 : ℤ) < (d : ℤ) ^ 2 - 1 := by nlinarith
      have h2 : (0 : ℤ) < pow2 p := by unfold pow2; positivity
      positivity
    have hF := abs_cast_ediv_sub_le (x := (d : ℤ) ^ 2 * (((d : ℤ) + 1) * pow2 p *
      (Q.getD i []).getD j 0 - 2 * bv.getD i 0 * bv.getD j 0)) hden
    set F : ℝ := (((d : ℤ) ^ 2 * (((d : ℤ) + 1) * pow2 p * (Q.getD i []).getD j 0 -
          2 * bv.getD i 0 * bv.getD j 0) / (((d : ℤ) ^ 2 - 1) * ((d : ℤ) + 1) * pow2 p) : ℤ) : ℝ)
    set Bi : ℝ := (bv.getD i 0 : ℝ) / 2 ^ p
    set Bj : ℝ := (bv.getD j 0 : ℝ) / 2 ^ p
    set bi := cutDirection A cv i
    set bj := cutDirection A cv j
    have hx : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    set κ : ℝ := (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) * (2 / ((d : ℝ) + 1))
    have hκ : κ ≤ 1 := cutFactor_le_one hd
    have hκ0 : 0 ≤ κ := by positivity
    have hAij : A i j = ((Q.getD i []).getD j 0 : ℝ) / 2 ^ p := rfl
    have e : F / 2 ^ p - nextMatrix A cv i j =
        (F - (((d : ℤ) ^ 2 * (((d : ℤ) + 1) * pow2 p * (Q.getD i []).getD j 0 -
          2 * bv.getD i 0 * bv.getD j 0) : ℤ) : ℝ) /
            ((((d : ℤ) ^ 2 - 1) * ((d : ℤ) + 1) * pow2 p : ℤ) : ℝ)) * ε0 -
          κ * (Bi * Bj - bi * bj) := by
      simp only [nextMatrix, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul, κ,
        Bi, Bj, bi, bj, hAij]
      push_cast
      rw [cast_pow2, hε0]
      field_simp
      ring
    rw [e]
    have hBi := hbv i
    have hBj := hbv j
    have hbi' := hb_le i
    have hbj' := hb_le j
    have hBj' : |Bj| ≤ M + 1 := by
      have : |Bj| ≤ |Bj - bj| + |bj| := by
        calc |Bj| = |(Bj - bj) + bj| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith
    have hprod : |Bi * Bj - bi * bj| ≤ δb * (2 * M + 1) := by
      have e2 : Bi * Bj - bi * bj = (Bi - bi) * Bj + bi * (Bj - bj) := by ring
      rw [e2]
      calc |(Bi - bi) * Bj + bi * (Bj - bj)| ≤ |(Bi - bi) * Bj| + |bi * (Bj - bj)| :=
            abs_add_le _ _
        _ = |Bi - bi| * |Bj| + |bi| * |Bj - bj| := by rw [abs_mul, abs_mul]
        _ ≤ δb * (M + 1) + M * δb := by gcongr
        _ = δb * (2 * M + 1) := by ring
    calc |(F - _) * ε0 - κ * (Bi * Bj - bi * bj)|
        ≤ |(F - (((d : ℤ) ^ 2 * (((d : ℤ) + 1) * pow2 p * (Q.getD i []).getD j 0 -
          2 * bv.getD i 0 * bv.getD j 0) : ℤ) : ℝ) /
            ((((d : ℤ) ^ 2 - 1) * ((d : ℤ) + 1) * pow2 p : ℤ) : ℝ)) * ε0| +
          |κ * (Bi * Bj - bi * bj)| := abs_sub _ _
      _ ≤ 1 * ε0 + 1 * (δb * (2 * M + 1)) := by
          rw [abs_mul, abs_of_pos hε0pos, abs_mul, abs_of_nonneg hκ0]
          gcongr
      _ = ε0 + δb * (2 * M + 1) := by ring

/-- **The rounded matrix stays symmetric.** If the real matrix of a stored matrix $Q$ is symmetric,
then so is the real matrix of the rounded central cut of $Q$, for every centre and every cut vector.
-/
theorem cutStep_isHermitian {d p : ℕ} (u c : List ℤ) {Q : List (List ℤ)}
    (hQ : (toMat d p Q).IsHermitian) : (toMat d p (cutStep d p u Q c).2).IsHermitian := by
  have hsym : ∀ i j : Fin d, (Q.getD i []).getD j 0 = (Q.getD j []).getD i 0 := by
    intro i j
    have := congrFun (congrFun hQ.eq j) i
    simp only [conjTranspose_apply, star_trivial, toMat] at this
    have hP : (0 : ℝ) < 2 ^ p := by positivity
    rw [div_left_inj₀ hP.ne'] at this
    exact_mod_cast this
  ext i j
  simp only [conjTranspose_apply, star_trivial]
  rw [show (cutStep d p u Q c).2 = nextMatrixD d p Q
      (cutDir d p (mulVecD d Q c) (cutRoot d p c (mulVecD d Q c))) from rfl,
    toMat_nextMatrixD, toMat_nextMatrixD, hsym i j]
  ring_nf

end Cslib.Algorithms.Lean.LinearProgramming.Khachiyan
