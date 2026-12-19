/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import MathlibExt.NumberTheory.TrinomialCoefficient
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The Binet formula for weighted trinomial diagonals

Put `P = w² X + wz X² + z² X³`. The weighted diagonal at `n` is the coefficient
of degree `n` in the finite geometric sum `1 + P + ⋯ + P^n`. Peeling off the
constant term gives a three-term recursion. For each original root `r`, the
quantity `A = w² - wr + r²` satisfies `(r - w) A = z` and the characteristic
polynomial of that recursion. Lagrange interpolation at the original roots
supplies the initial values; the three values of `A` need not be distinct.

For the additional weight $n/(n-k)$, differentiating a finite polynomial sum
with coefficients $1/j$ gives the finite geometric sum times `P'`. The
factorization of `1 - P` into three linear factors compares that derivative
with the power sum modulo `X^n`. This argument also covers repeated roots.

## References

* Yassine Otmani, [*The 2-Pascal Triangle and a Related Riordan Array*](https://cs.uwaterloo.ca/journals/JIS/VOL28/Otmani/otmani10.pdf),
  Journal of Integer Sequences 28 (2025), Article 25.3.5, Theorem 28, Eq. (31), p. 19.
  The proof here uses coefficient extraction and a recurrence, not the paper's explicit
  Cardano root formulas.
  For the $n/(n-k)$-weighted formula, see Corollary 36, Eq. (34), p. 22.
-/

open Polynomial Finset

namespace MetaMathlibExt

private noncomputable def step (z w : ℂ) : Polynomial ℂ :=
  C (w ^ 2) * X ^ 1 + C (w * z) * X ^ 2 + C (z ^ 2) * X ^ 3

local notation "Q" => (1 + X + X ^ 2 : Polynomial ℂ)

private theorem natDegree_quadratic : (Q).natDegree = 2 := by
  compute_degree!

private theorem scale_quadratic (w : ℂ) : (Q).scaleRoots w = C (w ^ 2) + C w * X + X ^ 2 := by
  ext k
  simp only [coeff_scaleRoots, natDegree_quadratic, coeff_add, coeff_C_mul, coeff_C, coeff_one,
    coeff_X, coeff_X_pow]
  rcases k with _ | _ | _ | k <;> simp

private theorem step_eq (z w : ℂ) : step z w = ((Q).scaleRoots w).comp (C z * X) * X := by
  rw [scale_quadratic]
  simp only [step, pow_one, add_comp, C_comp, mul_comp, X_comp, pow_comp, mul_pow, ← C_pow, C_mul]
  ring

private theorem coeff_step_pow (z w : ℂ) (m n : ℕ) (hm : m ≤ n) :
    (step z w ^ m).coeff n =
      (trinomialCoefficient m (n - m) : ℂ) * w ^ (m * 2 - (n - m)) * z ^ (n - m) := by
  have hmap : (1 + X + X ^ 2 : Polynomial ℕ).map (Nat.castRingHom ℂ) = Q := by simp
  rw [step_eq, mul_pow, coeff_mul_X_pow', ite_eq_left hm, ← pow_comp, comp_C_mul_X_coeff,
    ← pow_scaleRoots_of_isReduced, coeff_scaleRoots, Polynomial.natDegree_pow,
    natDegree_quadratic, ← hmap, ← Polynomial.map_pow, coeff_map]
  rfl

private theorem trinomial_eq_zero_of_lt (m k : ℕ) (hk : 2 * m < k) :
    trinomialCoefficient m k = 0 :=
  trinomialCoefficient_zero_of_bound m k hk

/-- For `k ≤ n`, the coefficient of `X ^ n` in `step z w ^ (n - k)` is
`trinomialCoefficient (n - k) k * w ^ (2 * n - 3 * k) * z ^ k`. -/
private theorem coeff_step_pow_sub (z w : ℂ) {n k : ℕ} (hk : k ≤ n) :
    (step z w ^ (n - k)).coeff n =
      (trinomialCoefficient (n - k) k : ℂ) * w ^ (2 * n - 3 * k) * z ^ k := by
  rw [coeff_step_pow z w _ _ (Nat.sub_le n k), Nat.sub_sub_self hk,
    show (n - k) * 2 - k = 2 * n - 3 * k by omega]

/-- If `2 * n / 3 < N` and `f k = 0` whenever `trinomialCoefficient (n - k) k = 0`, then the
sum of `f k` over `k < N` equals the sum over `k ≤ 2 * n / 3`. -/
private theorem sum_range_eq_sum_range_two_mul_div_three {n N : ℕ} (hN : 2 * n / 3 < N)
    (f : ℕ → ℂ) (hf : ∀ k, trinomialCoefficient (n - k) k = 0 → f k = 0) :
    ∑ k ∈ range N, f k = ∑ k ∈ range (2 * n / 3 + 1), f k := by
  symm
  refine sum_subset (range_mono hN) fun k _ hk ↦ hf k (trinomial_eq_zero_of_lt _ _ ?_)
  rw [mem_range] at hk
  omega

private noncomputable def geometric (z w : ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ j ∈ range (m + 1), step z w ^ j

private noncomputable def diagonal (z w : ℂ) (n : ℕ) : ℂ := (geometric z w n).coeff n

private theorem diagonal_eq_sum (z w : ℂ) (n : ℕ) :
    diagonal z w n = ∑ k ∈ range (2 * n / 3 + 1),
      (trinomialCoefficient (n - k) k : ℂ) * w ^ (2 * n - 3 * k) * z ^ k := by
  let f := fun k : ℕ ↦ (trinomialCoefficient (n - k) k : ℂ) * w ^ (2 * n - 3 * k) * z ^ k
  calc
    diagonal z w n = ∑ j ∈ range (n + 1), (step z w ^ (n - j)).coeff n := by
      rw [diagonal, geometric, finsetSum_coeff]
      simpa only [Nat.add_sub_cancel] using
        (sum_range_reflect (fun j ↦ (step z w ^ j).coeff n) (n + 1)).symm
    _ = ∑ k ∈ range (n + 1), f k := sum_congr rfl fun k hk ↦
      coeff_step_pow_sub z w (Nat.lt_succ_iff.mp (mem_range.mp hk))
    _ = ∑ k ∈ range (2 * n / 3 + 1), f k :=
      sum_range_eq_sum_range_two_mul_div_three (by omega) f (fun k hk ↦ by simp [f, hk])

private theorem coeff_geometric_eq_diagonal (z w : ℂ) {m n : ℕ} (h : n ≤ m) :
    (geometric z w m).coeff n = diagonal z w n := by
  simp only [geometric, diagonal, finsetSum_coeff]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro j _ hj
  have hnj : ¬ j ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hj
  rw [step_eq, mul_pow, coeff_mul_X_pow', ite_eq_right hnj]

private theorem geometric_succ (z w : ℂ) (m : ℕ) :
    geometric z w (m + 1) = 1 + step z w * geometric z w m := by
  unfold geometric
  rw [sum_range_succ' (fun j ↦ step z w ^ j) (m + 1), pow_zero, mul_sum, add_comm 1]
  simp only [pow_succ']

private theorem coeff_geometric_succ (z w : ℂ) (m n : ℕ) (hn : 0 < n) :
    (geometric z w (m + 1)).coeff n = w ^ 2 * (geometric z w m).coeff (n - 1) +
      (if 2 ≤ n then w * z * (geometric z w m).coeff (n - 2) else 0) +
      (if 3 ≤ n then z ^ 2 * (geometric z w m).coeff (n - 3) else 0) := by
  rw [geometric_succ, step]
  simp only [add_mul, coeff_add, coeff_one, ite_eq_right hn.ne', zero_add, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', ite_eq_left (Nat.succ_le_of_lt hn), mul_ite, mul_zero]

private theorem diagonal_rec (z w : ℂ) (n : ℕ) :
    diagonal z w (n + 3) = w ^ 2 * diagonal z w (n + 2) +
      w * z * diagonal z w (n + 1) + z ^ 2 * diagonal z w n := by
  rw [diagonal, coeff_geometric_succ _ _ _ _ (by omega)]
  simp only [show 2 ≤ n + 3 by omega, show 3 ≤ n + 3 by omega, ite_true,
    show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 3 = n by omega]
  rw [coeff_geometric_eq_diagonal z w (by omega : n + 2 ≤ n + 2),
    coeff_geometric_eq_diagonal z w (by omega : n + 1 ≤ n + 2),
    coeff_geometric_eq_diagonal z w (by omega : n ≤ n + 2)]

private theorem diagonal_zero (z w : ℂ) : diagonal z w 0 = 1 := by
  simp [diagonal, geometric]

private theorem diagonal_one (z w : ℂ) : diagonal z w 1 = w ^ 2 := by
  rw [diagonal, coeff_geometric_succ z w 0 1 (by omega)]
  rw [coeff_geometric_eq_diagonal z w (Nat.le_refl 0), diagonal_zero]
  norm_num

private theorem diagonal_two (z w : ℂ) : diagonal z w 2 = w ^ 4 + w * z := by
  rw [diagonal, coeff_geometric_succ z w 1 2 (by omega)]
  norm_num
  rw [coeff_geometric_eq_diagonal z w (Nat.le_refl 1),
    coeff_geometric_eq_diagonal z w (Nat.zero_le 1), diagonal_zero, diagonal_one]
  ring

private noncomputable def rootWeight (w r : ℂ) : ℂ := w ^ 2 - w * r + r ^ 2

private theorem root_relation {z w a b c : ℂ} (h₁ : a + b + c = 2 * w)
    (h₂ : a * b + a * c + b * c = 2 * w ^ 2) (h₃ : a * b * c = z + w ^ 3) :
    (a - w) * rootWeight w a = z := by
  unfold rootWeight
  linear_combination a ^ 2 * h₁ - a * h₂ + h₃

private theorem rootWeight_sq {z w r : ℂ} (hr : (r - w) * rootWeight w r = z) :
    rootWeight w r ^ 2 = w ^ 2 * rootWeight w r + z * r := by
  unfold rootWeight at hr ⊢
  linear_combination r * hr

private theorem rootWeight_cube {z w r : ℂ} (hr : (r - w) * rootWeight w r = z) :
    rootWeight w r ^ 3 = w ^ 2 * rootWeight w r ^ 2 + w * z * rootWeight w r + z ^ 2 := by
  linear_combination rootWeight w r * rootWeight_sq hr + z * hr

private noncomputable def rootSum (a b c : ℂ) (f : ℂ → ℂ) : ℂ :=
  f a / ((a - b) * (a - c)) + f b / ((b - a) * (b - c)) + f c / ((c - a) * (c - b))

private theorem rootSum_common {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : ℂ → ℂ) : rootSum a b c f =
      ((b - c) * f a - (a - c) * f b + (a - b) * f c) / ((a - b) * (a - c) * (b - c)) := by
  have hba : b - a = -(a - b) := by ring
  have hca : c - a = -(a - c) := by ring
  have hcb : c - b = -(b - c) := by ring
  rw [rootSum, hba, hca, hcb]
  field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hac, sub_ne_zero.mpr hbc]
  ring

private theorem rootSum_add (a b c : ℂ) (f g : ℂ → ℂ) :
    rootSum a b c (fun r ↦ f r + g r) = rootSum a b c f + rootSum a b c g := by
  simp only [rootSum, add_div]
  ring

private theorem rootSum_mul (a b c u : ℂ) (f : ℂ → ℂ) :
    rootSum a b c (fun r ↦ u * f r) = u * rootSum a b c f := by
  simp only [rootSum, div_eq_mul_inv]
  ring

private theorem rootSum_weight {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : ℂ) :
    rootSum a b c (rootWeight w) = 1 := by
  rw [rootSum_common hab hac hbc, div_eq_iff (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hbc))]
  unfold rootWeight
  ring

private theorem rootSum_id {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    rootSum a b c (fun r ↦ r) = 0 := by
  rw [rootSum_common hab hac hbc]
  ring_nf

private theorem rootSum_one {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    rootSum a b c (fun _ ↦ 1) = 0 := by
  rw [rootSum_common hab hac hbc]
  ring_nf

private theorem diagonal_eq_rootSum (z w a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (a - w) * rootWeight w a = z) (hb : (b - w) * rootWeight w b = z)
    (hc : (c - w) * rootWeight w c = z) (n : ℕ) :
    diagonal z w n = rootSum a b c (fun r ↦ rootWeight w r ^ (n + 1)) := by
  let B := fun j : ℕ ↦ rootSum a b c (fun r ↦ rootWeight w r ^ (j + 1))
  have h₀ : B 0 = 1 := by simpa [B] using rootSum_weight hab hac hbc w
  have h₁ : B 1 = w ^ 2 := by
    simp only [B, rootSum, rootWeight_sq ha, rootWeight_sq hb, rootWeight_sq hc] at ⊢
    change rootSum a b c (fun r ↦ w ^ 2 * rootWeight w r + z * r) = _
    rw [rootSum_add, rootSum_mul, rootSum_mul, rootSum_weight hab hac hbc, rootSum_id hab hac hbc]
    ring
  have h₂ : B 2 = w ^ 4 + w * z := by
    simp only [B, rootSum, rootWeight_cube ha, rootWeight_cube hb, rootWeight_cube hc]
    change rootSum a b c (fun r ↦ w ^ 2 * rootWeight w r ^ 2 + w * z * rootWeight w r + z ^ 2) = _
    have hfun : (fun r : ℂ ↦ w ^ 2 * rootWeight w r ^ 2 + w * z * rootWeight w r + z ^ 2) =
        (fun r ↦ w ^ 2 * rootWeight w r ^ 2 + w * z * rootWeight w r + z ^ 2 * 1) := by
      simp only [mul_one]
    rw [hfun]
    rw [rootSum_add, rootSum_add, rootSum_mul, rootSum_mul, rootSum_mul,
      rootSum_weight hab hac hbc, rootSum_one hab hac hbc]
    change w ^ 2 * B 1 + w * z * 1 + z ^ 2 * 0 = _
    rw [h₁]
    ring
  have hrec (j : ℕ) : B (j + 3) = w ^ 2 * B (j + 2) + w * z * B (j + 1) + z ^ 2 * B j := by
    have hpow {r : ℂ} (hr : (r - w) * rootWeight w r = z) :
        rootWeight w r ^ (j + 3 + 1) = w ^ 2 * rootWeight w r ^ (j + 2 + 1) +
          w * z * rootWeight w r ^ (j + 1 + 1) + z ^ 2 * rootWeight w r ^ (j + 1) := by
      rw [show j + 3 + 1 = j + 1 + 3 by omega, show j + 2 + 1 = j + 1 + 2 by omega,
        pow_add, pow_add, pow_add, rootWeight_cube hr, pow_one]
      ring
    simp only [B, rootSum, hpow ha, hpow hb, hpow hc]
    change rootSum a b c (fun r ↦ w ^ 2 * rootWeight w r ^ (j + 2 + 1) +
      w * z * rootWeight w r ^ (j + 1 + 1) + z ^ 2 * rootWeight w r ^ (j + 1)) = _
    rw [rootSum_add, rootSum_add, rootSum_mul, rootSum_mul, rootSum_mul]
    rfl
  change diagonal z w n = B n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · rw [diagonal_zero, h₀]
    · rw [diagonal_one, h₁]
    · rw [diagonal_two, h₂]
    · rw [diagonal_rec, hrec, ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega)]

/-- **Binet-type formula for diagonal sums of trinomial coefficients.** Write $\binom{n}{k}_2$
for the trinomial coefficient, the coefficient of $t^k$ in $(1+t+t^2)^n$. Let $z, w \in \mathbb{C}$
and let $r_1, r_2, r_3 \in \mathbb{C}$ be pairwise distinct with $r_1 + r_2 + r_3 = 2w$,
$r_1 r_2 + r_1 r_3 + r_2 r_3 = 2w^2$ and $r_1 r_2 r_3 = z + w^3$, that is, let $r_1, r_2, r_3$
be the three distinct zeros of $t^3 - 2wt^2 + 2w^2 t - (z + w^3)$. Then for every
$n \in \mathbb{N}$
$$\sum_{k=0}^{\lfloor 2n/3 \rfloor} \binom{n-k}{k}_2 w^{2n-3k} z^k =
\sum_{i=1}^{3} \frac{(w^2 - w r_i + r_i^2)^{n+1}}{\prod_{j \ne i} (r_i - r_j)}.$$

The paper names the zeros $\alpha_{z,w}, \beta_{z,w}, \bar\beta_{z,w}$ by Cardano's formulas; the
right side is symmetric, so they are given here by Vieta's relations.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 28 (`jis-2025-25.3.5-thm-28`). -/
public theorem sum_trinomialCoefficient_diagonal_binet (z w r₁ r₂ r₃ : ℂ)
    (h₁ : r₁ + r₂ + r₃ = 2 * w) (h₂ : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = 2 * w ^ 2)
    (h₃ : r₁ * r₂ * r₃ = z + w ^ 3) (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₂₃ : r₂ ≠ r₃) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n / 3 + 1),
        (trinomialCoefficient (n - k) k : ℂ) * w ^ (2 * n - 3 * k) * z ^ k =
      (w ^ 2 - w * r₁ + r₁ ^ 2) ^ (n + 1) / ((r₁ - r₂) * (r₁ - r₃)) +
        (w ^ 2 - w * r₂ + r₂ ^ 2) ^ (n + 1) / ((r₂ - r₁) * (r₂ - r₃)) +
        (w ^ 2 - w * r₃ + r₃ ^ 2) ^ (n + 1) / ((r₃ - r₁) * (r₃ - r₂)) := by
  rw [← diagonal_eq_sum]
  exact diagonal_eq_rootSum z w r₁ r₂ r₃ h₁₂ h₁₃ h₂₃
    (root_relation h₁ h₂ h₃)
    (root_relation (a := r₂) (b := r₁) (c := r₃)
      (by linear_combination h₁) (by linear_combination h₂) (by linear_combination h₃))
    (root_relation (a := r₃) (b := r₁) (c := r₂)
      (by linear_combination h₁) (by linear_combination h₂) (by linear_combination h₃)) n

-- The transformed roots are the pairwise products of the shifted roots.
private theorem weightedDiagonal_factor (z w a b c : ℂ)
    (h₁ : a + b + c = 2 * w) (h₂ : a * b + a * c + b * c = 2 * w ^ 2)
    (h₃ : a * b * c = z + w ^ 3) :
    1 - step z w = (1 - C (rootWeight w a) * X) * (1 - C (rootWeight w b) * X) *
      (1 - C (rootWeight w c) * X) := by
  let x := a - w
  let y := b - w
  let t := c - w
  have hs : x + y + t = -w := by dsimp [x, y, t]; linear_combination h₁
  have hp : x * y + x * t + y * t = w ^ 2 := by
    dsimp [x, y, t]
    linear_combination h₂ - 2 * w * h₁
  have hq : x * y * t = z := by
    dsimp [x, y, t]
    linear_combination h₃ - w * h₂ + w ^ 2 * h₁
  have ha : rootWeight w a = y * t := by
    calc
      _ = x ^ 2 + w * x + w ^ 2 := by dsimp [x, rootWeight]; ring
      _ = _ := by linear_combination x * hs - hp
  have hb : rootWeight w b = x * t := by
    calc
      _ = y ^ 2 + w * y + w ^ 2 := by dsimp [y, rootWeight]; ring
      _ = _ := by linear_combination y * hs - hp
  have hc : rootWeight w c = x * y := by
    calc
      _ = t ^ 2 + w * t + w ^ 2 := by dsimp [t, rootWeight]; ring
      _ = _ := by linear_combination t * hs - hp
  rw [ha, hb, hc]
  have hp' : y * t + x * t + x * y = w ^ 2 := by linear_combination hp
  have hs' : y * t * (x * t) + y * t * (x * y) + x * t * (x * y) = -(w * z) := by
    calc
      _ = (x + y + t) * (x * y * t) := by ring
      _ = _ := by rw [hs, hq, neg_mul]
  have ht' : y * t * (x * t) * (x * y) = z ^ 2 := by
    calc
      _ = (x * y * t) ^ 2 := by ring
      _ = _ := by rw [hq]
  calc
    _ = 1 - C (y * t + x * t + x * y) * X +
        C (y * t * (x * t) + y * t * (x * y) + x * t * (x * y)) * X ^ 2 -
        C (y * t * (x * t) * (x * y)) * X ^ 3 := by
          rw [hp', hs', ht', step, pow_one, map_neg]
          ring
    _ = _ := by simp only [map_add, map_mul]; ring

private noncomputable def finiteGeom (p : Polynomial ℂ) (n : ℕ) : Polynomial ℂ :=
  ∑ j ∈ range n, p ^ j

private theorem one_sub_mul_finiteGeom (p : Polynomial ℂ) (n : ℕ) :
    (1 - p) * finiteGeom p n = 1 - p ^ n := by
  induction n with
  | zero => simp [finiteGeom]
  | succ n ih =>
    rw [finiteGeom, sum_range_succ, ← finiteGeom, mul_add, ih, pow_succ]
    ring

private theorem finiteGeom_remainder {p : Polynomial ℂ} (hp : X ∣ p)
    (s : Polynomial ℂ) (n : ℕ) : X ^ n ∣ (1 - p) * (s * finiteGeom p n) - s := by
  obtain ⟨q, hq⟩ := hp
  refine ⟨-(s * q ^ n), ?_⟩
  calc
    _ = s * ((1 - p) * finiteGeom p n) - s := by ring
    _ = _ := by rw [one_sub_mul_finiteGeom, hq, mul_pow]; ring

-- A polynomial with constant coefficient one does not change the order of vanishing.
private theorem X_pow_dvd_cancel_left {d : Polynomial ℂ} (hd : d.coeff 0 = 1)
    {n : ℕ} {f : Polynomial ℂ} (h : X ^ n ∣ d * f) : X ^ n ∣ f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hx : X ∣ d * f := (dvd_pow_self _ (Nat.succ_ne_zero _)).trans h
    have hf : f.coeff 0 = 0 := by
      simpa only [X_dvd_iff, mul_coeff_zero, hd, one_mul] using hx
    obtain ⟨g, hg⟩ := X_dvd_iff.mpr hf
    obtain ⟨q, hq⟩ := h
    have hg' : X ^ n ∣ d * g := by
      refine ⟨q, mul_left_cancel₀ X_ne_zero ?_⟩
      calc
        X * (d * g) = d * f := by rw [hg]; ring
        _ = X ^ (n + 1) * q := hq
        _ = X * (X ^ n * q) := by rw [pow_succ']; ring
    obtain ⟨v, hv⟩ := ih hg'
    exact ⟨v, by rw [hg, hv, pow_succ']; ring⟩

private noncomputable def finiteAntiderivative (p : Polynomial ℂ) (n : ℕ) : Polynomial ℂ :=
  ∑ j ∈ range n, C ((j + 1 : ℂ)⁻¹) * p ^ (j + 1)

private theorem derivative_finiteAntiderivative (p : Polynomial ℂ) (n : ℕ) :
    derivative (finiteAntiderivative p n) = derivative p * finiteGeom p n := by
  rw [finiteAntiderivative, derivative_sum, finiteGeom, mul_sum]
  apply sum_congr rfl
  intro j _
  have h : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [derivative_C_mul, derivative_pow_succ]
  calc
    _ = C ((j + 1 : ℂ)⁻¹ * (j + 1)) * (derivative p * p ^ j) := by rw [map_mul]; ring
    _ = _ := by rw [inv_mul_cancel₀ h, map_one, one_mul]

private theorem coeff_weightedDiagonal (z w : ℂ) (n : ℕ) (hn : 0 < n) :
    (derivative (step z w) * finiteGeom (step z w) n).coeff (n - 1) =
      ∑ k ∈ range (2 * n / 3 + 1),
        (trinomialCoefficient (n - k) k : ℂ) * n / (n - k : ℕ) * w ^ (2 * n - 3 * k) * z ^ k := by
  have hncast : (↑(n - 1) : ℂ) + 1 = ↑n := by exact_mod_cast Nat.sub_add_cancel hn
  rw [← derivative_finiteAntiderivative, coeff_derivative, Nat.sub_add_cancel hn,
    hncast, finiteAntiderivative, finsetSum_coeff, sum_mul]
  let f := fun j : ℕ ↦ ((C ((j + 1 : ℂ)⁻¹) * step z w ^ (j + 1)).coeff n) * (n : ℂ)
  change ∑ j ∈ range n, f j = _
  rw [← sum_range_reflect f n]
  let g := fun k : ℕ ↦ (trinomialCoefficient (n - k) k : ℂ) * n / (n - k : ℕ) *
    w ^ (2 * n - 3 * k) * z ^ k
  calc
    _ = ∑ k ∈ range n, g k := by
      apply sum_congr rfl
      intro k hk
      have hkn := mem_range.mp hk
      have hsub : n - 1 - k + 1 = n - k := by omega
      have hcast : (↑(n - 1 - k) : ℂ) + 1 = ↑(n - k) := by exact_mod_cast hsub
      dsimp only [f, g]
      rw [coeff_C_mul, hsub, coeff_step_pow_sub z w hkn.le, hcast, div_eq_mul_inv]
      ring
    _ = _ := sum_range_eq_sum_range_two_mul_div_three (by omega) g (fun k hk ↦ by simp [g, hk])

private theorem coeff_rootGeom (a : ℂ) (n : ℕ) (hn : 0 < n) :
    (C a * finiteGeom (C a * X) n).coeff (n - 1) = a ^ n := by
  rw [coeff_C_mul, finiteGeom, finsetSum_coeff, sum_eq_single (n - 1)]
  · rw [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow]
    simp only [ite_true, mul_one]
    rw [← pow_succ', Nat.sub_add_cancel hn]
  · intro j hj hne
    rw [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow]
    simp [Ne.symm hne]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private theorem derivative_factor_sum (p : Polynomial ℂ) (a b c : ℂ)
    (h : 1 - p = (1 - C a * X) * (1 - C b * X) * (1 - C c * X)) :
    derivative p = C a * (1 - C b * X) * (1 - C c * X) +
      C b * (1 - C a * X) * (1 - C c * X) +
      C c * (1 - C a * X) * (1 - C b * X) := by
  have h' := congrArg derivative h
  simp only [map_sub, derivative_one, zero_sub, derivative_mul, derivative_C, derivative_X,
    zero_mul, zero_add, mul_one] at h'
  linear_combination -h'

private theorem coeff_weightedGeom_eq_roots (p : Polynomial ℂ) (hp : X ∣ p) (a b c : ℂ)
    (h : 1 - p = (1 - C a * X) * (1 - C b * X) * (1 - C c * X))
    (n : ℕ) (hn : 0 < n) :
    (derivative p * finiteGeom p n).coeff (n - 1) = a ^ n + b ^ n + c ^ n := by
  let S := fun x : ℂ ↦ C x * finiteGeom (C x * X) n
  let U := fun x : ℂ ↦ (1 : Polynomial ℂ) - C x * X
  let F := derivative p * finiteGeom p n
  have hp' : derivative p = C a * U b * U c + C b * U a * U c + C c * U a * U b :=
    derivative_factor_sum _ _ _ _ h
  have hz (x : ℂ) (q : Polynomial ℂ) (hq : 1 - p = U x * q) :
      X ^ n ∣ (1 - p) * S x - C x * q := by
    have hx : X ∣ C x * X := ⟨C x, mul_comm _ _⟩
    have hr := dvd_mul_of_dvd_right (finiteGeom_remainder hx (C x) n) q
    have he : q * ((1 - C x * X) * (C x * finiteGeom (C x * X) n) - C x) =
        (1 - p) * S x - C x * q := by
      rw [hq]; unfold S U; ring
    exact he ▸ hr
  have ha : X ^ n ∣ (1 - p) * S a - C a * (U b * U c) :=
    hz a (U b * U c) (h.trans (by unfold U; ring))
  have hb : X ^ n ∣ (1 - p) * S b - C b * (U a * U c) :=
    hz b (U a * U c) (h.trans (by unfold U; ring))
  have hc : X ^ n ∣ (1 - p) * S c - C c * (U a * U b) :=
    hz c (U a * U b) (h.trans (by unfold U; ring))
  have hs : X ^ n ∣ (1 - p) * (S a + S b + S c) - derivative p := by
    convert (dvd_add (dvd_add ha hb) hc) using 1
    rw [hp']; ring
  have hf : X ^ n ∣ (1 - p) * (F - (S a + S b + S c)) := by
    convert dvd_sub (finiteGeom_remainder hp (derivative p) n) hs using 1
    unfold F
    ring
  have h0 : (1 - p).coeff 0 = 1 := by
    simp [X_dvd_iff.mp hp]
  have hcoeff := X_pow_dvd_iff.mp (X_pow_dvd_cancel_left h0 hf) (n - 1) (by omega)
  rw [coeff_sub, sub_eq_zero] at hcoeff
  rw [hcoeff, coeff_add, coeff_add]
  simp only [S, coeff_rootGeom _ _ hn]

/-- **Power-sum formula for weighted diagonal sums of trinomial coefficients.** Write
$\binom{n}{k}_2$ for the trinomial coefficient, the coefficient of $t^k$ in $(1+t+t^2)^n$. Let
$z, w \in \mathbb{C}$ and let $r_1, r_2, r_3 \in \mathbb{C}$ satisfy $r_1 + r_2 + r_3 = 2w$,
$r_1 r_2 + r_1 r_3 + r_2 r_3 = 2w^2$ and $r_1 r_2 r_3 = z + w^3$, that is, let $r_1, r_2, r_3$
be the zeros, with multiplicity, of $t^3 - 2wt^2 + 2w^2 t - (z + w^3)$. Then for every integer
$n > 0$
$$\sum_{k=0}^{\lfloor 2n/3 \rfloor} \binom{n-k}{k}_2 \frac{n}{n-k} w^{2n-3k} z^k =
(w^2 - w r_1 + r_1^2)^n + (w^2 - w r_2 + r_2^2)^n + (w^2 - w r_3 + r_3^2)^n.$$

The zeros (Cardano's $\alpha_{z,w}, \beta_{z,w}, \bar\beta_{z,w}$ in the paper) are given by
Vieta's relations.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Corollary 36 (`jis-2025-25.3.5-cor-36`). -/
public theorem sum_trinomialCoefficient_diagonal_weighted_power_sum (z w r₁ r₂ r₃ : ℂ)
    (h₁ : r₁ + r₂ + r₃ = 2 * w) (h₂ : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = 2 * w ^ 2)
    (h₃ : r₁ * r₂ * r₃ = z + w ^ 3) (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ Finset.range (2 * n / 3 + 1),
        (trinomialCoefficient (n - k) k : ℂ) * n / (n - k : ℕ) * w ^ (2 * n - 3 * k) * z ^ k =
      (w ^ 2 - w * r₁ + r₁ ^ 2) ^ n + (w ^ 2 - w * r₂ + r₂ ^ 2) ^ n +
        (w ^ 2 - w * r₃ + r₃ ^ 2) ^ n := by
  have hp : (X : Polynomial ℂ) ∣ step z w :=
    ⟨((Q).scaleRoots w).comp (C z * X), (step_eq z w).trans (mul_comm _ _)⟩
  rw [← coeff_weightedDiagonal z w n hn]
  exact coeff_weightedGeom_eq_roots _ hp _ _ _ (weightedDiagonal_factor z w r₁ r₂ r₃ h₁ h₂ h₃) n hn

end MetaMathlibExt
