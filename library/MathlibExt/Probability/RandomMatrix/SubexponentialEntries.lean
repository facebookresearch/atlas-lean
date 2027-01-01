/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.Combinatorics.DoubledEdgeWalks
public import MathlibExt.Probability.SubExponential

/-!
# The norm of a random matrix with independent sub-exponential entries

Let `X` be an `n × p` random matrix whose entries are independent, centred and sub-exponential
with common parameters `(ν, α)`. Then for every `δ > 0` there is a constant `K`, depending only on
`ν`, `α` and `δ`, such that outside an event of probability at most `(n + p)^(-δ) + (n p)^(-δ)`,
`∑_j (∑_i u_i X_ij)² ≤ K² max(n, p) ∑_i u_i²` for every `u ∈ ℝⁿ`, that is
`‖Xᵀ‖ ≤ K √(max(n, p))` in operator norm (`exists_measureReal_quad_gt_le`). There is no
logarithmic factor.

## Proof

* Truncate each entry at `λ ≍ log (n p)` and recentre. The truncation changes the matrix only on an
  event of probability at most `(n p)^(-δ)`, and the recentring shifts it by a matrix of Frobenius
  norm at most `1`.
* For the truncated matrix `H`, take the symmetric dilation `A = [[0, H], [Hᵀ, 0]]` on `n + p`
  points. For `q` a power of two, `(‖A x‖²)^q ≤ ‖x‖^(2q) tr (A^(2q))` by repeated Cauchy–Schwarz.
* Expand `E tr (A^(2q))` over closed walks of length `2q`. By independence and centring, only walks
  that traverse every edge at least twice contribute, and the count of such walks
  (`MathlibExt.Combinatorics.DoubledWalk.card_doubledWalks_le`) gives
  `E tr (A^(2q)) ≤ 2 (n + p) (9 (n + p) s²)^q` once `(q + 1)⁴ λ²` is small compared with `n + p`.
  Markov's inequality with `q ≍ log (n + p)` finishes the large dimensions; small dimensions follow
  from the truncation alone.

This is the classical moment method; the argument here, including the count of walks, is derived
here.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomMatrix

section

open Finset Matrix


variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem dotProduct_sq_le (x y : V → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simp only [dotProduct]
  have := Finset.sum_mul_sq_le_sq_mul_sq univ x y
  simpa [sq] using this

private theorem dot_pow_sq_le (A : Matrix V V ℝ) (hA : Aᵀ = A) (x : V → ℝ) (a : ℕ) :
    (x ⬝ᵥ ((A ^ (2 * a)) *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ x) * (x ⬝ᵥ ((A ^ (4 * a)) *ᵥ x)) := by
  have hsym : ∀ k : ℕ, (A ^ k)ᵀ = A ^ k := fun k => by rw [transpose_pow, hA]
  have h1 : x ⬝ᵥ ((A ^ (4 * a)) *ᵥ x) = ((A ^ (2 * a)) *ᵥ x) ⬝ᵥ ((A ^ (2 * a)) *ᵥ x) := by
    rw [show 4 * a = 2 * a + 2 * a by ring, pow_add, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hsym]
  rw [h1]
  exact dotProduct_sq_le _ _

private theorem dot_sq_pow_le (A : Matrix V V ℝ) (hA : Aᵀ = A) (x : V → ℝ) (m : ℕ) :
    (x ⬝ᵥ ((A ^ 2) *ᵥ x)) ^ (2 ^ m) ≤ (x ⬝ᵥ x) ^ (2 ^ m - 1) *
      (x ⬝ᵥ ((A ^ (2 * 2 ^ m)) *ᵥ x)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hxx : 0 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h0 : 0 ≤ x ⬝ᵥ ((A ^ 2) *ᵥ x) := by
      have hsym : (A)ᵀ = A := hA
      rw [pow_two, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hsym]
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    calc (x ⬝ᵥ ((A ^ 2) *ᵥ x)) ^ (2 ^ (m + 1)) = ((x ⬝ᵥ ((A ^ 2) *ᵥ x)) ^ (2 ^ m)) ^ 2 := by
          rw [show 2 ^ (m + 1) = 2 ^ m * 2 by rw [pow_succ], pow_mul]
      _ ≤ ((x ⬝ᵥ x) ^ (2 ^ m - 1) * (x ⬝ᵥ ((A ^ (2 * 2 ^ m)) *ᵥ x))) ^ 2 := by
          gcongr
      _ = ((x ⬝ᵥ x) ^ (2 ^ m - 1)) ^ 2 * (x ⬝ᵥ ((A ^ (2 * 2 ^ m)) *ᵥ x)) ^ 2 := by ring
      _ ≤ ((x ⬝ᵥ x) ^ (2 ^ m - 1)) ^ 2 * ((x ⬝ᵥ x) * (x ⬝ᵥ ((A ^ (4 * 2 ^ m)) *ᵥ x))) := by
          gcongr
          exact dot_pow_sq_le A hA x (2 ^ m)
      _ = (x ⬝ᵥ x) ^ (2 ^ (m + 1) - 1) * (x ⬝ᵥ ((A ^ (2 * 2 ^ (m + 1))) *ᵥ x)) := by
          have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          have e1 : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by rw [pow_succ]; omega
          have e2 : 2 * 2 ^ (m + 1) = 4 * 2 ^ m := by rw [pow_succ]; ring
          rw [e1, e2, pow_succ, pow_mul]
          ring

private theorem dot_pow_le_trace (A : Matrix V V ℝ) (hA : Aᵀ = A) (x : V → ℝ) (k : ℕ) :
    x ⬝ᵥ ((A ^ (2 * k)) *ᵥ x) ≤ (x ⬝ᵥ x) * trace (A ^ (2 * k)) := by
  have hsym : (A ^ k)ᵀ = A ^ k := by rw [transpose_pow, hA]
  have h1 : x ⬝ᵥ ((A ^ (2 * k)) *ᵥ x) = ((A ^ k) *ᵥ x) ⬝ᵥ ((A ^ k) *ᵥ x) := by
    rw [two_mul, pow_add, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hsym]
  have h2 : trace (A ^ (2 * k)) = ∑ i, ∑ j, (A ^ k) i j ^ 2 := by
    rw [two_mul, pow_add, trace]
    simp only [diag_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sq]
    congr 1
    rw [← transpose_apply (A ^ k) j i, hsym]
  rw [h1, h2]
  simp only [dotProduct, mulVec]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := dotProduct_sq_le (fun j => (A ^ k) i j) x
  simp only [dotProduct] at this
  rw [← sq]
  calc (∑ j, (A ^ k) i j * x j) ^ 2 ≤ (∑ j, (A ^ k) i j * (A ^ k) i j) * ∑ j, x j * x j := this
    _ = (∑ j, x j * x j) * ∑ j, (A ^ k) i j ^ 2 := by
        rw [mul_comm]; congr 1; simp [sq]

private theorem norm_sq_pow_le_trace (A : Matrix V V ℝ) (hA : Aᵀ = A) (x : V → ℝ) (m : ℕ) :
    ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) ^ (2 ^ m) ≤ (x ⬝ᵥ x) ^ (2 ^ m) * trace (A ^ (2 * 2 ^ m)) := by
  have h1 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((A ^ 2) *ᵥ x) := by
    rw [pow_two, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  rw [h1]
  have hxx : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine (dot_sq_pow_le A hA x m).trans ?_
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  calc (x ⬝ᵥ x) ^ (2 ^ m - 1) * (x ⬝ᵥ ((A ^ (2 * 2 ^ m)) *ᵥ x))
      ≤ (x ⬝ᵥ x) ^ (2 ^ m - 1) * ((x ⬝ᵥ x) * trace (A ^ (2 * 2 ^ m))) := by
        gcongr
        exact dot_pow_le_trace A hA x _
    _ = (x ⬝ᵥ x) ^ (2 ^ m) * trace (A ^ (2 * 2 ^ m)) := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]


end

section

open Finset


private theorem sum_bound {N s B : ℝ} (hN : 1 ≤ N) (hs : 0 < s) (q : ℕ)
    (hq : 2 * ((q + 1 : ℕ) : ℝ) ^ 4 * B ^ 2 ≤ N * s ^ 2) :
    ∑ v ∈ range (q + 2), N ^ v * 9 ^ q * (v : ℝ) ^ (4 * (q + 1 - v)) *
        (s ^ (2 * (v - 1)) * B ^ (2 * (q + 1 - v))) ≤ 2 * N * (9 * N * s ^ 2) ^ q := by
  have hN0 : 0 < N := by linarith
  have hNs : 0 < N * s ^ 2 := by positivity
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, Nat.sub_zero]
  rw [zero_pow (by omega), mul_zero, zero_mul, add_zero]
  have hterm : ∀ v ∈ range (q + 1),
      N ^ (v + 1) * 9 ^ q * ((v + 1 : ℕ) : ℝ) ^ (4 * (q + 1 - (v + 1))) *
      (s ^ (2 * (v + 1 - 1)) * B ^ (2 * (q + 1 - (v + 1)))) ≤
      9 ^ q * N * (N * s ^ 2) ^ q * (1 / 2) ^ (q - v) := by
    intro v hv
    rw [Finset.mem_range] at hv
    have e1 : q + 1 - (v + 1) = q - v := by omega
    have e2 : v + 1 - 1 = v := by omega
    rw [e1, e2]
    have hv4 : ((v + 1 : ℕ) : ℝ) ^ 4 * B ^ 2 ≤ N * s ^ 2 / 2 := by
      have : ((v + 1 : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : v + 1 ≤ q + 1)
      have h4 : ((v + 1 : ℕ) : ℝ) ^ 4 ≤ ((q + 1 : ℕ) : ℝ) ^ 4 := by gcongr
      nlinarith [sq_nonneg B]
    have hq' : (N * s ^ 2) ^ q = (N * s ^ 2) ^ v * (N * s ^ 2) ^ (q - v) := by
      rw [← pow_add]; congr 1; omega
    calc N ^ (v + 1) * 9 ^ q * ((v + 1 : ℕ) : ℝ) ^ (4 * (q - v)) * (s ^ (2 * v) * B ^ (2 * (q - v)))
        = 9 ^ q * N * (N * s ^ 2) ^ v * (((v + 1 : ℕ) : ℝ) ^ 4 * B ^ 2) ^ (q - v) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_succ, pow_mul s 2 v]; ring
      _ ≤ 9 ^ q * N * (N * s ^ 2) ^ v * (N * s ^ 2 / 2) ^ (q - v) := by
          gcongr
      _ = 9 ^ q * N * (N * s ^ 2) ^ q * (1 / 2) ^ (q - v) := by
          rw [hq', div_eq_mul_one_div (N * s ^ 2) 2, mul_pow]; ring
  calc ∑ v ∈ range (q + 1), N ^ (v + 1) * 9 ^ q * ((v + 1 : ℕ) : ℝ) ^ (4 * (q + 1 - (v + 1))) *
        (s ^ (2 * (v + 1 - 1)) * B ^ (2 * (q + 1 - (v + 1))))
      ≤ ∑ v ∈ range (q + 1), 9 ^ q * N * (N * s ^ 2) ^ q * (1 / 2) ^ (q - v) :=
        Finset.sum_le_sum hterm
    _ = 9 ^ q * N * (N * s ^ 2) ^ q * ∑ v ∈ range (q + 1), (1 / 2 : ℝ) ^ (q - v) := by
        rw [Finset.mul_sum]
    _ ≤ 9 ^ q * N * (N * s ^ 2) ^ q * 2 := by
        gcongr
        have hr := Finset.sum_range_reflect (fun e => (1 / 2 : ℝ) ^ e) (q + 1)
        simp only [Nat.add_sub_cancel] at hr
        rw [hr]
        have := geom_sum_Ico_le_of_lt_one (x := (1 / 2 : ℝ)) (m := 0) (n := q + 1)
          (by norm_num) (by norm_num)
        rw [Finset.range_eq_Ico]
        simpa using this.trans (by norm_num)
    _ = 2 * N * (9 * N * s ^ 2) ^ q := by rw [mul_pow, mul_pow]; ring


end

section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {ν α : ℝ≥0}

omit [IsProbabilityMeasure μ] in
private theorem hasSubexponentialMGF_mono (h : HasSubexponentialMGF X ν α μ) {α' : ℝ≥0}
    (hα : α ≤ α') :
    HasSubexponentialMGF X ν α' μ where
  integrable_exp_mul t ht := h.integrable_exp_mul t
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hα) (abs_nonneg t)) ht)
  mgf_le t ht := h.mgf_le t
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hα) (abs_nonneg t)) ht)

private theorem sq_le_exp_add_exp (x t : ℝ) (ht : 0 < t) :
    x ^ 2 ≤ 2 / t ^ 2 * (exp (t * x) + exp (-t * x)) := by
  have hy : (t * |x|) ^ 2 ≤ 2 * exp (t * |x|) := by
    have h2 := Real.quadratic_le_exp_of_nonneg (x := t * |x|) (by positivity)
    nlinarith [sq_nonneg (t * |x|), abs_nonneg x]
  have habs : exp (t * |x|) ≤ exp (t * x) + exp (-t * x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [exp_pos (-t * x)]
    · rw [abs_of_nonpos hx]; have : t * -x = -t * x := by ring
      rw [this]; linarith [exp_pos (t * x)]
  have ht2 : 0 < t ^ 2 := by positivity
  rw [mul_pow, sq_abs] at hy
  rw [div_mul_eq_mul_div, le_div_iff₀ ht2]
  nlinarith


omit [IsProbabilityMeasure μ] in
private theorem integrable_sq_of_hasSubexponentialMGF (hX : AEMeasurable X μ)
    (h : HasSubexponentialMGF X ν α μ) (hα : 0 < α) : Integrable (fun ω => X ω ^ 2) μ := by
  have ht : (0 : ℝ) < 1 / (2 * α) := by positivity
  have hα1 : ∀ t : ℝ, |t| = 1 / (2 * α) → (α : ℝ) * |t| < 1 := by
    intro t htt; rw [htt]; field_simp; norm_num
  have h1 := h.integrable_exp_mul (1 / (2 * α)) (hα1 _ (abs_of_pos ht))
  have h2 := h.integrable_exp_mul (-(1 / (2 * α))) (hα1 _ (by rw [abs_neg, abs_of_pos ht]))
  refine Integrable.mono' ((h1.add h2).const_mul (2 / (1 / (2 * α)) ^ 2)) (by fun_prop) ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := sq_le_exp_add_exp (X ω) (1 / (2 * α)) ht
  simpa [neg_mul] using this

omit [IsProbabilityMeasure μ] in
private theorem integral_sq_le_of_hasSubexponentialMGF (hX : AEMeasurable X μ)
    (h : HasSubexponentialMGF X ν α μ) (hα : 0 < α) :
    ∫ ω, X ω ^ 2 ∂μ ≤ 16 * α ^ 2 * exp (ν ^ 2 / (8 * α ^ 2)) := by
  have ht : (0 : ℝ) < 1 / (2 * α) := by positivity
  have hα1 : ∀ t : ℝ, |t| = 1 / (2 * α) → (α : ℝ) * |t| < 1 := by
    intro t htt; rw [htt]; field_simp; norm_num
  have hp := hα1 _ (abs_of_pos ht)
  have hn := hα1 (-(1 / (2 * α))) (by rw [abs_neg, abs_of_pos ht])
  have h1 := h.integrable_exp_mul _ hp
  have h2 := h.integrable_exp_mul _ hn
  calc ∫ ω, X ω ^ 2 ∂μ ≤ ∫ ω, 2 / (1 / (2 * α)) ^ 2 *
        (exp (1 / (2 * α) * X ω) + exp (-(1 / (2 * α)) * X ω)) ∂μ := by
        refine integral_mono (integrable_sq_of_hasSubexponentialMGF hX h hα)
          ((h1.add h2).const_mul _) fun ω => ?_
        have := sq_le_exp_add_exp (X ω) (1 / (2 * α)) ht
        simpa [neg_mul] using this
    _ = 2 / (1 / (2 * α)) ^ 2 * (mgf X μ (1 / (2 * α)) + mgf X μ (-(1 / (2 * α)))) := by
        rw [integral_const_mul, integral_add h1 h2]; rfl
    _ ≤ 2 / (1 / (2 * α)) ^ 2 * (exp (ν ^ 2 * (1 / (2 * α)) ^ 2 / 2) +
          exp (ν ^ 2 * (-(1 / (2 * α))) ^ 2 / 2)) := by
        gcongr
        · exact h.mgf_le _ hp
        · exact h.mgf_le _ hn
    _ = 16 * α ^ 2 * exp (ν ^ 2 / (8 * α ^ 2)) := by
        rw [neg_sq]
        have : (ν : ℝ) ^ 2 * (1 / (2 * α)) ^ 2 / 2 = ν ^ 2 / (8 * α ^ 2) := by
          field_simp; ring
        rw [this]
        field_simp
        ring

private theorem measureReal_abs_ge_le (h : HasSubexponentialMGF X ν α μ) (hα : 0 < α) (t : ℝ) :
    μ.real {ω | t ≤ |X ω|} ≤ 2 * exp (-t / α + ν ^ 2 / (2 * α ^ 2)) := by
  have hs : (0 : ℝ) ≤ 1 / α := by positivity
  have hαs : (α : ℝ) * (1 / α) ≤ 1 := by field_simp; rfl
  have h1 := h.measureReal_ge_le_exp t hs hαs
  have h2 := h.neg.measureReal_ge_le_exp t hs hαs
  have hset : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
    rcases le_total 0 (X ω) with hx | hx
    · left; rwa [abs_of_nonneg hx] at hω
    · right; rwa [abs_of_nonpos hx] at hω
  have heq : -(1 / (α : ℝ)) * t + ν ^ 2 * (1 / α) ^ 2 / 2 = -t / α + ν ^ 2 / (2 * α ^ 2) := by
    field_simp
  rw [heq] at h1 h2
  calc μ.real {ω | t ≤ |X ω|} ≤ μ.real ({ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω}) :=
        measureReal_mono hset
    _ ≤ μ.real {ω | t ≤ X ω} + μ.real {ω | t ≤ (-X) ω} := measureReal_union_le _ _
    _ ≤ _ := by linarith


/-- Truncation at level `l`: `x` if `|x| ≤ l`, and `0` otherwise. -/
private noncomputable def trunc (l : ℝ) (x : ℝ) : ℝ := if |x| ≤ l then x else 0

private theorem measurable_trunc (l : ℝ) : Measurable (trunc l) := by
  unfold trunc
  exact Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_id
    measurable_const

private theorem abs_trunc_le {l : ℝ} (hl : 0 ≤ l) (x : ℝ) : |trunc l x| ≤ l := by
  unfold trunc; split_ifs with h
  · exact h
  · simpa using hl

private theorem trunc_sq_le (l x : ℝ) : trunc l x ^ 2 ≤ x ^ 2 := by
  unfold trunc; split_ifs <;> simp [sq_nonneg]

private theorem trunc_eq_of_abs_le {l x : ℝ} (h : |x| ≤ l) : trunc l x = x := by
  unfold trunc; rw [ite_eq_left h]

private theorem abs_integral_trunc_le (hXm : Measurable X) (hint2 : Integrable (fun ω => X ω ^ 2) μ)
    (hcent : ∫ ω, X ω ∂μ = 0) (l : ℝ) :
    |∫ ω, trunc l (X ω) ∂μ| ≤ √(∫ ω, X ω ^ 2 ∂μ) * √(μ.real {ω | l < |X ω|}) := by
  set Bset := {ω | l < |X ω|} with hBset
  have hBm : MeasurableSet Bset := measurableSet_lt measurable_const hXm.abs
  have hmemLp : MemLp X 2 μ := (memLp_two_iff_integrable_sq hXm.aestronglyMeasurable).mpr hint2
  have hint : Integrable X μ := hmemLp.integrable one_le_two
  have hsplit : ∀ ω, trunc l (X ω) = X ω - Bset.indicator X ω := by
    intro ω
    unfold trunc
    by_cases h : |X ω| ≤ l
    · rw [ite_eq_left h, Set.indicator_of_notMem (by simp [hBset, not_lt.mpr h]), sub_zero]
    · rw [ite_eq_right h, Set.indicator_of_mem (by simpa [hBset] using h), sub_self]
  have hintB : Integrable (Bset.indicator X) μ := hint.indicator hBm
  simp_rw [hsplit]
  rw [integral_sub hint hintB, hcent, zero_sub, abs_neg]
  calc |∫ ω, Bset.indicator X ω ∂μ| ≤ ∫ ω, |Bset.indicator X ω| ∂μ :=
        abs_integral_le_integral_abs
    _ = ∫ ω, |X ω| * Bset.indicator 1 ω ∂μ := by
        congr 1; ext ω
        by_cases h : ω ∈ Bset <;> simp [h]
    _ ≤ (∫ ω, |X ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ ω, (Bset.indicator 1 ω : ℝ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
        have hf2 : MemLp (fun ω => |X ω|) (ENNReal.ofReal 2) μ := by
          rw [ENNReal.ofReal_ofNat]; exact hmemLp.abs
        have hg2 : MemLp (Bset.indicator (1 : Ω → ℝ)) (ENNReal.ofReal 2) μ := by
          rw [ENNReal.ofReal_ofNat]
          exact memLp_indicator_const 2 hBm.nullMeasurableSet (1 : ℝ)
            (Or.inr (measure_ne_top _ _))
        exact integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (Filter.Eventually.of_forall fun ω => abs_nonneg _)
          (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          hf2 hg2
    _ = √(∫ ω, X ω ^ 2 ∂μ) * √(μ.real Bset) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        congr 2
        · congr 1; ext ω; rw [Real.rpow_two, sq_abs]
        · rw [← integral_indicator_one hBm]
          congr 1; ext ω
          by_cases h : ω ∈ Bset <;> simp [h]


end

section

open Finset Matrix MeasureTheory ProbabilityTheory


variable {n p : ℕ}

/-- The matrix entry that a step between the two sides of `Fin n ⊕ Fin p` traverses. -/
private def entryOf : (Fin n ⊕ Fin p) → (Fin n ⊕ Fin p) → Option (Fin n × Fin p)
  | Sum.inl a, Sum.inr b => some (a, b)
  | Sum.inr b, Sum.inl a => some (a, b)
  | _, _ => none

private theorem fromBlocks_apply_eq (H : Matrix (Fin n) (Fin p) ℝ) (x y : Fin n ⊕ Fin p) :
    fromBlocks 0 H Hᵀ 0 x y = (entryOf x y).elim 0 fun e => H e.1 e.2 := by
  rcases x with a | b <;> rcases y with a' | b' <;> simp [entryOf, fromBlocks]

private theorem entryOf_symm (x y : Fin n ⊕ Fin p) : entryOf x y = entryOf y x := by
  rcases x with a | b <;> rcases y with a' | b' <;> rfl

private theorem ne_of_entryOf_ne_none {x y : Fin n ⊕ Fin p} (h : entryOf x y ≠ none) : x ≠ y := by
  rintro rfl
  rcases x with a | b <;> simp [entryOf] at h

private theorem entryOf_eq_some_iff {x y : Fin n ⊕ Fin p} {e : Fin n × Fin p} :
    entryOf x y = some e ↔ s(x, y) = s(Sum.inl e.1, Sum.inr e.2) := by
  rcases x with a | b <;> rcases y with a' | b' <;>
    simp [entryOf, Prod.ext_iff, and_comm, eq_comm]



variable {n p : ℕ}

/-- The number of steps of a walk that traverse the entry `e`. -/
private def mult {L : ℕ} (w : Fin (L + 1) → Fin n ⊕ Fin p) (e : Fin n × Fin p) : ℕ :=
  #{t : Fin L | entryOf (w t.castSucc) (w t.succ) = some e}

/-- A walk whose steps all go between the two sides of `Fin n ⊕ Fin p`. -/
private def Alt {L : ℕ} (w : Fin (L + 1) → Fin n ⊕ Fin p) : Prop :=
  ∀ t : Fin L, entryOf (w t.castSucc) (w t.succ) ≠ none

private theorem prod_fromBlocks_walk {L : ℕ} (H : Matrix (Fin n) (Fin p) ℝ)
    (w : Fin (L + 1) → Fin n ⊕ Fin p) [Decidable (Alt w)] :
    ∏ t : Fin L, fromBlocks 0 H Hᵀ 0 (w t.castSucc) (w t.succ) =
      if Alt w then ∏ e : Fin n × Fin p, H e.1 e.2 ^ mult w e else 0 := by
  classical
  set f : Option (Fin n × Fin p) → ℝ := fun o => o.elim 0 fun e => H e.1 e.2 with hf
  set g : Fin L → Option (Fin n × Fin p) := fun t => entryOf (w t.castSucc) (w t.succ) with hg
  have key : ∀ t : Fin L, fromBlocks 0 H Hᵀ 0 (w t.castSucc) (w t.succ) = f (g t) := fun t => by
    rw [fromBlocks_apply_eq]
  simp_rw [key]
  split_ifs with h
  · rw [Finset.prod_comp, Finset.prod_subset (Finset.subset_univ _), Fintype.prod_option]
    · have h0 : #{t ∈ (univ : Finset (Fin L)) | g t = none} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun t _ => h t
      rw [h0, pow_zero, one_mul]
      rfl
    · intro o _ ho
      have : #{t ∈ (univ : Finset (Fin L)) | g t = o} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ ht
        exact ho (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
      rw [this, pow_zero]
  · unfold Alt at h
    push Not at h
    obtain ⟨t, ht⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    simp only [hf, hg, ht, Option.elim_none]


section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The random matrix with entries `X (a, b) ω`. -/
private def rmat (X : Fin n × Fin p → Ω → ℝ) (ω : Ω) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun a b => X (a, b) ω

omit [IsProbabilityMeasure μ] in
private theorem integral_prod_walk (X : Fin n × Fin p → Ω → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ e, Measurable (X e)) {L : ℕ} (w : Fin (L + 1) → Fin n ⊕ Fin p)
    [Decidable (Alt w)] :
    ∫ ω, ∏ t : Fin L, fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0 (w t.castSucc) (w t.succ) ∂μ =
      if Alt w then ∏ e, ∫ ω, X e ω ^ mult w e ∂μ else 0 := by
  simp_rw [prod_fromBlocks_walk]
  split_ifs with h
  · exact hind.integral_fun_prod_comp (f := fun e x => x ^ mult w e)
      (fun e => (hmeas e).aemeasurable) (fun e => by fun_prop)
  · simp

private theorem abs_integral_pow_le (Y : Ω → ℝ) (hY : Measurable Y)
    {s B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ ω, |Y ω| ≤ B) (hvar : ∫ ω, Y ω ^ 2 ∂μ ≤ s ^ 2) {m : ℕ}
    (hm : m ≠ 1) :
    |∫ ω, Y ω ^ m ∂μ| ≤ if m = 0 then 1 else s ^ 2 * B ^ (m - 2) := by
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · interval_cases m
    · simp
    · exact absurd rfl hm
  · rw [ite_eq_right (show ¬ m = 0 by omega)]
    have hint2 : Integrable (fun ω => Y ω ^ 2) μ := by
      refine Integrable.of_bound (C := B ^ 2) (by fun_prop) (Filter.Eventually.of_forall
        fun ω => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2
    calc |∫ ω, Y ω ^ m ∂μ| ≤ ∫ ω, |Y ω ^ m| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, Y ω ^ 2 * B ^ (m - 2) ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _)
            (hint2.mul_const _) (Filter.Eventually.of_forall fun ω => ?_)
          have : m = 2 + (m - 2) := by omega
          simp only
          rw [this, pow_add, abs_mul, abs_pow, abs_pow, sq_abs, Nat.add_sub_cancel_left]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hB ω) _)
            (sq_nonneg _)
      _ = (∫ ω, Y ω ^ 2 ∂μ) * B ^ (m - 2) := integral_mul_const _ _
      _ ≤ s ^ 2 * B ^ (m - 2) := mul_le_mul_of_nonneg_right hvar (pow_nonneg hB0 _)



omit [IsProbabilityMeasure μ] in
private theorem sum_mult_eq {L : ℕ} (w : Fin (L + 1) → Fin n ⊕ Fin p) (h : Alt w) :
    ∑ e, mult w e = L := by
  classical
  unfold mult
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin L)))
    (t := (univ : Finset (Option (Fin n × Fin p))))
    (f := fun t => entryOf (w t.castSucc) (w t.succ)) (fun _ _ => mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin, Fintype.sum_option] at this
  have h0 : #{t ∈ (univ : Finset (Fin L)) | entryOf (w t.castSucc) (w t.succ) = none} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun t _ => h t
  rw [h0, zero_add] at this
  exact this.symm

private theorem abs_prod_integral_le (X : Fin n × Fin p → Ω → ℝ) (hmeas : ∀ e, Measurable (X e))
    (hcent : ∀ e, ∫ ω, X e ω ∂μ = 0) {s B : ℝ} (hB0 : 0 ≤ B)
    (hbd : ∀ e ω, |X e ω| ≤ B) (hvar : ∀ e, ∫ ω, X e ω ^ 2 ∂μ ≤ s ^ 2) {L : ℕ}
    (w : Fin (L + 1) → Fin n ⊕ Fin p) (halt : Alt w) :
    |∏ e, ∫ ω, X e ω ^ mult w e ∂μ| ≤
      if ∀ e, mult w e ≠ 1 then
        s ^ (2 * #{e | mult w e ≠ 0}) * B ^ (L - 2 * #{e | mult w e ≠ 0}) else 0 := by
  classical
  split_ifs with h
  · rw [Finset.abs_prod]
    have hge : ∀ e ∈ univ.filter (fun e => mult w e ≠ 0), 2 ≤ mult w e := by
      intro e he
      simp only [mem_filter, mem_univ, true_and] at he
      have := h e
      omega
    have hsum : ∑ e ∈ univ.filter (fun e => mult w e ≠ 0), mult w e = L := by
      refine Eq.trans ?_ (sum_mult_eq w halt)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with he
      · rfl
      · push Not at he; exact he.symm
    have hsub : ∑ e ∈ univ.filter (fun e => mult w e ≠ 0), (mult w e - 2) =
        L - 2 * #{e | mult w e ≠ 0} := by
      rw [Finset.sum_tsub_distrib _ hge, hsum,
        Finset.sum_const, smul_eq_mul, mul_comm]
    calc ∏ e, |∫ ω, X e ω ^ mult w e ∂μ|
        ≤ ∏ e, (if mult w e = 0 then 1 else s ^ 2 * B ^ (mult w e - 2)) := by
          gcongr with e
          exact abs_integral_pow_le (X e) (hmeas e) hB0 (hbd e) (hvar e) (h e)
      _ = ∏ e ∈ univ.filter (fun e => mult w e ≠ 0), s ^ 2 * B ^ (mult w e - 2) := by
          rw [Finset.prod_filter]
          refine Finset.prod_congr rfl fun e _ => ?_
          by_cases he : mult w e = 0 <;> simp [he]
      _ = s ^ (2 * #{e | mult w e ≠ 0}) *
            B ^ (∑ e ∈ univ.filter (fun e => mult w e ≠ 0), (mult w e - 2)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← pow_mul,
            mul_comm 2]
      _ = s ^ (2 * #{e | mult w e ≠ 0}) * B ^ (L - 2 * #{e | mult w e ≠ 0}) := by
          rw [hsub]
  · push Not at h
    obtain ⟨e, he⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp only [he, pow_one]; exact hcent e),
      abs_zero]

private theorem pow_mul_pow_le {s B : ℝ} (hs : 0 ≤ s) (hsB : s ≤ B) {k v q : ℕ} (hvk : v - 1 ≤ k)
    (hkq : k ≤ q) (hv : 1 ≤ v) :
    s ^ (2 * k) * B ^ (2 * q - 2 * k) ≤ s ^ (2 * (v - 1)) * B ^ (2 * (q + 1 - v)) := by
  have hB : 0 ≤ B := hs.trans hsB
  have e1 : 2 * k = 2 * (v - 1) + 2 * (k - (v - 1)) := by omega
  have e2 : 2 * (q + 1 - v) = 2 * (k - (v - 1)) + (2 * q - 2 * k) := by omega
  rw [e1, pow_add, e2, pow_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs _)
  have h1 : 2 * q - 2 * (v - 1 + (k - (v - 1))) = 2 * q - 2 * k := by omega
  rw [show 2 * (v - 1) + 2 * (k - (v - 1)) = 2 * (v - 1 + (k - (v - 1))) by ring, h1]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hsB _) (pow_nonneg hB _)



open MathlibExt.Combinatorics.DoubledWalk in
private theorem isDoubledWalk_of {q : ℕ} (w : Fin (2 * q + 1) → Fin n ⊕ Fin p) (halt : Alt w)
    (h1 : ∀ e, mult w e ≠ 1) : IsDoubledWalk w := by
  classical
  refine ⟨fun t => ne_of_entryOf_ne_none (halt t), fun t => ?_⟩
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (halt t)
  have hpos : 1 ≤ mult w e := by
    unfold mult
    exact Finset.card_pos.mpr ⟨t, by simp [he]⟩
  have h2 : 2 ≤ mult w e := by have := h1 e; omega
  unfold mult at h2
  obtain ⟨u, hu, hut⟩ := Finset.exists_mem_ne h2 t
  simp only [mem_filter, mem_univ, true_and] at hu
  refine ⟨u, hut, ?_⟩
  rw [entryOf_eq_some_iff.mp hu, entryOf_eq_some_iff.mp he]

private theorem card_filter_mult_eq {L : ℕ} (w : Fin (L + 1) → Fin n ⊕ Fin p) (halt : Alt w) :
    #{e | mult w e ≠ 0} = (univ.image fun t : Fin L => s(w t.castSucc, w t.succ)).card := by
  classical
  set φ : Fin n × Fin p → Sym2 (Fin n ⊕ Fin p) := fun e => s(Sum.inl e.1, Sum.inr e.2)
  have hφ : Function.Injective φ := by
    intro e e' h
    simp only [φ, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
      or_false] at h
    exact Prod.ext h.1 h.2
  rw [← Finset.card_image_of_injective _ hφ]
  congr 1
  ext f
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨e, he, rfl⟩
    unfold mult at he
    obtain ⟨t, ht⟩ := Finset.card_ne_zero.mp he
    simp only [mem_filter, mem_univ, true_and] at ht
    exact ⟨t, (entryOf_eq_some_iff.mp ht)⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (halt t)
    refine ⟨e, ?_, (entryOf_eq_some_iff.mp he).symm⟩
    unfold mult
    exact Finset.card_ne_zero.mpr ⟨t, by simp [he]⟩



omit [IsProbabilityMeasure μ] in
private theorem pow_apply_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (k : ℕ)
    (a b : V) :
    (A ^ k) a b = ∑ w : Fin (k + 1) → V,
      if w 0 = a ∧ w (Fin.last k) = b then ∏ t : Fin k, A (w t.castSucc) (w t.succ) else 0 := by
  induction k generalizing b with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    rw [← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
    simp only [Equiv.funUnique_symm_apply, Fin.isValue, univ_eq_empty, prod_empty]
    by_cases h : a = b
    · subst h
      simp
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (h1.symm.trans h2) h
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [← (Fin.snocEquiv (fun _ : Fin (k + 2) => V)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.snocEquiv_apply]
    have h0 : ∀ x : V, (Fin.snoc w x : Fin (k + 2) → V) 0 = w 0 := fun x => by
      rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, Fin.snoc_castSucc]
    have hs : ∀ (x : V) (t : Fin k),
        (Fin.snoc w x : Fin (k + 2) → V) t.castSucc.succ = w t.succ := fun x t => by
      rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, h0, hs]
    rw [Finset.sum_eq_single (w (Fin.last k)), Finset.sum_eq_single b]
    · by_cases ha : w 0 = a <;> simp [ha]
    · intro x _ hx
      simp [hx]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp


omit [IsProbabilityMeasure μ] in
private theorem trace_pow_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (k : ℕ) :
    trace (A ^ k) = ∑ w : Fin (k + 1) → V,
      if w 0 = w (Fin.last k) then ∏ t : Fin k, A (w t.castSucc) (w t.succ) else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, pow_apply_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_filter]
  by_cases h : w 0 = w (Fin.last k)
  · rw [ite_eq_left h]
    have : (univ.filter fun a => w 0 = a ∧ w (Fin.last k) = a) = {w 0} := by
      ext a; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h1, _⟩; exact h1.symm
      · rintro rfl; exact ⟨rfl, h.symm⟩
    rw [this, Finset.sum_singleton]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a ha => ?_
    simp only [mem_filter, mem_univ, true_and] at ha
    exact absurd (ha.1.trans ha.2.symm) h

omit [IsProbabilityMeasure μ] in
private theorem integrable_trace_pow (X : Fin n × Fin p → Ω → ℝ) (hmeas : ∀ e, Measurable (X e))
    {B : ℝ}
    (hbd : ∀ e ω, |X e ω| ≤ B) (hB0 : 0 ≤ B) [IsFiniteMeasure μ] (k : ℕ) :
    Integrable (fun ω => trace ((fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0) ^ k)) μ := by
  classical
  have hentry : ∀ (x y : Fin n ⊕ Fin p) (ω : Ω), fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0 x y =
      (entryOf x y).elim 0 fun e => X e ω := by
    intro x y ω
    rw [fromBlocks_apply_eq]
    cases entryOf x y <;> rfl
  have hmeas_entry : ∀ x y : Fin n ⊕ Fin p,
      Measurable fun ω => fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0 x y := by
    intro x y
    simp_rw [hentry]
    cases entryOf x y with
    | none => exact measurable_const
    | some e => exact hmeas e
  have hbd_entry : ∀ (x y : Fin n ⊕ Fin p) (ω : Ω),
      |fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0 x y| ≤ B := by
    intro x y ω
    rw [hentry]
    cases entryOf x y with
    | none => simpa using hB0
    | some e => exact hbd e ω
  simp_rw [trace_pow_eq_sum]
  refine integrable_finsetSum _ fun w _ => ?_
  by_cases hw : w 0 = w (Fin.last k)
  · simp only [hw, ite_true]
    refine Integrable.of_bound (C := B ^ k) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (Finset.measurable_prod _ fun t _ => hmeas_entry _ _).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Finset.abs_prod]
      calc ∏ t : Fin k, |fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0 (w t.castSucc) (w t.succ)|
          ≤ ∏ _t : Fin k, B := by
            gcongr with t
            exact hbd_entry _ _ ω
        _ = B ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hw, ite_false]
    exact integrable_zero _ _ _

omit [IsProbabilityMeasure μ] in
private theorem trace_pow_two_mul_nonneg {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (hA : Aᵀ = A) (k : ℕ) : 0 ≤ trace (A ^ (2 * k)) := by
  have hsym : (A ^ k)ᵀ = A ^ k := by rw [transpose_pow, hA]
  have h2 : trace (A ^ (2 * k)) = ∑ i, ∑ j, (A ^ k) i j ^ 2 := by
    rw [two_mul, pow_add, trace]
    simp only [diag_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sq]
    congr 1
    rw [← transpose_apply (A ^ k) j i, hsym]
  rw [h2]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

private theorem integral_trace_pow_le (X : Fin n × Fin p → Ω → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ e, Measurable (X e)) (hcent : ∀ e, ∫ ω, X e ω ∂μ = 0) {s B : ℝ} (hs : 0 ≤ s)
    (hsB : s ≤ B) (hbd : ∀ e ω, |X e ω| ≤ B) (hvar : ∀ e, ∫ ω, X e ω ^ 2 ∂μ ≤ s ^ 2) (q : ℕ) :
    ∫ ω, trace ((fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0) ^ (2 * q)) ∂μ ≤
      ∑ v ∈ range (q + 2), ((n + p : ℕ) : ℝ) ^ v * 9 ^ q * (v : ℝ) ^ (4 * (q + 1 - v)) *
        (s ^ (2 * (v - 1)) * B ^ (2 * (q + 1 - v))) := by
  classical
  have hB0 : 0 ≤ B := hs.trans hsB
  set V := Fin n ⊕ Fin p
  -- entries of the dilation
  have hentry : ∀ (x y : V) (ω : Ω), fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0 x y =
      (entryOf x y).elim 0 fun e => X e ω := by
    intro x y ω
    rw [fromBlocks_apply_eq]
    cases entryOf x y <;> rfl
  have hmeas_entry : ∀ x y : V, Measurable fun ω => fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0 x y := by
    intro x y
    simp_rw [hentry]
    cases entryOf x y with
    | none => exact measurable_const
    | some e => exact hmeas e
  have hbd_entry : ∀ (x y : V) (ω : Ω), |fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0 x y| ≤ B := by
    intro x y ω
    rw [hentry]
    cases entryOf x y with
    | none => simpa using hB0
    | some e => exact hbd e ω
  have hint : ∀ w : Fin (2 * q + 1) → V, Integrable (fun ω => ∏ t : Fin (2 * q),
      fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0 (w t.castSucc) (w t.succ)) μ := by
    intro w
    refine Integrable.of_bound (C := B ^ (2 * q)) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (Finset.measurable_prod _ fun t _ => hmeas_entry _ _).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Finset.abs_prod]
      calc ∏ t : Fin (2 * q), |fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0 (w t.castSucc) (w t.succ)|
          ≤ ∏ _t : Fin (2 * q), B := by
            gcongr with t
            exact hbd_entry _ _ ω
        _ = B ^ (2 * q) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [trace_pow_eq_sum]
  rw [integral_finsetSum _ fun w _ => (by
    split_ifs
    · exact hint w
    · exact integrable_zero _ _ _)]
  -- bound each walk
  set g : ℕ → ℝ := fun v => s ^ (2 * (v - 1)) * B ^ (2 * (q + 1 - v)) with hg
  have hterm : ∀ w : Fin (2 * q + 1) → V,
      (∫ ω, (if w 0 = w (Fin.last (2 * q)) then ∏ t : Fin (2 * q),
        fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0 (w t.castSucc) (w t.succ) else 0) ∂μ) ≤
      if MathlibExt.Combinatorics.DoubledWalk.IsDoubledWalk w then g (univ.image w).card
      else 0 := by
    intro w
    have hle : (∫ ω, (if w 0 = w (Fin.last (2 * q)) then ∏ t : Fin (2 * q),
        fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0 (w t.castSucc) (w t.succ) else 0) ∂μ) ≤
        |∫ ω, ∏ t : Fin (2 * q),
          fromBlocks 0 (rmat X ω) (rmat X ω)ᵀ 0 (w t.castSucc) (w t.succ) ∂μ| := by
      split_ifs
      · exact le_abs_self _
      · simp
    refine hle.trans ?_
    rw [integral_prod_walk X hind hmeas w]
    have hg0 : 0 ≤ g (univ.image w).card := by simp only [hg]; positivity
    have hR0 : 0 ≤ if MathlibExt.Combinatorics.DoubledWalk.IsDoubledWalk w then
        g (univ.image w).card else 0 := by split_ifs <;> simp [hg0]
    by_cases halt : Alt w
    · rw [ite_eq_left halt]
      refine (abs_prod_integral_le X hmeas hcent hB0 hbd hvar w halt).trans ?_
      by_cases h1 : ∀ e, mult w e ≠ 1
      · have hdw := isDoubledWalk_of w halt h1
        rw [ite_eq_left h1, ite_eq_left hdw, card_filter_mult_eq w halt]
        have h1v := MathlibExt.Combinatorics.DoubledWalk.card_image_le_card_edges_add_one w
        have hkq := MathlibExt.Combinatorics.DoubledWalk.card_edges_le_of_isDoubledWalk hdw
        have hv1 : 1 ≤ (univ.image w).card :=
          Finset.card_pos.mpr ⟨w 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        exact pow_mul_pow_le hs hsB (by omega) hkq hv1
      · rw [ite_eq_right h1]
        exact hR0
    · rw [ite_eq_right halt, abs_zero]
      exact hR0
  refine (Finset.sum_le_sum fun w _ => hterm w).trans ?_
  rw [← Finset.sum_filter]
  have hmaps : ∀ w ∈ univ.filter (fun w : Fin (2 * q + 1) → V =>
      MathlibExt.Combinatorics.DoubledWalk.IsDoubledWalk w),
      (univ.image w).card ∈ range (q + 2) := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    have h1v := MathlibExt.Combinatorics.DoubledWalk.card_image_le_card_edges_add_one w
    have hkq := MathlibExt.Combinatorics.DoubledWalk.card_edges_le_of_isDoubledWalk hw
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g v) (fun w hw => by
    simp only [mem_filter] at hw
    rw [hw.2]), Finset.sum_const, nsmul_eq_mul]
  have hcard := MathlibExt.Combinatorics.DoubledWalk.card_doubledWalks_le (V := V) q v
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
  have hfilt : (univ.filter (fun w : Fin (2 * q + 1) → V =>
      MathlibExt.Combinatorics.DoubledWalk.IsDoubledWalk w)).filter
        (fun w => (univ.image w).card = v) =
      univ.filter (fun w : Fin (2 * q + 1) → V =>
        MathlibExt.Combinatorics.DoubledWalk.IsDoubledWalk w ∧ (univ.image w).card = v) := by
    rw [Finset.filter_filter]
  rw [hfilt]
  have hg0 : 0 ≤ g v := by simp only [hg]; positivity
  calc (#(univ.filter fun w : Fin (2 * q + 1) → V =>
          MathlibExt.Combinatorics.DoubledWalk.IsDoubledWalk w ∧ (univ.image w).card = v) : ℝ) *
        g v ≤ ((n + p) ^ v * 9 ^ q * v ^ (4 * (q + 1 - v)) : ℕ) * g v := by
          gcongr
    _ = _ := by simp only [hg]; push_cast; ring

end Moments


end

section Final

open Finset Matrix MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal

variable {n p : ℕ}

private theorem dilation_quad (H : Matrix (Fin n) (Fin p) ℝ) (u : Fin n → ℝ) :
    ((fromBlocks 0 H Hᵀ 0) *ᵥ (Sum.elim u 0)) ⬝ᵥ ((fromBlocks 0 H Hᵀ 0) *ᵥ (Sum.elim u 0)) =
      ∑ j, (∑ i, u i * H i j) ^ 2 := by
  rw [fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h1 : (Sum.elim u 0 : Fin n ⊕ Fin p → ℝ) ∘ Sum.inr = 0 := by ext; simp
  have h2 : (Sum.elim u 0 : Fin n ⊕ Fin p → ℝ) ∘ Sum.inl = u := by ext; simp
  rw [h1, h2]
  simp only [zero_mulVec, mulVec_zero, add_zero, zero_add, Pi.zero_apply, mul_zero,
    sum_const_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sq]
  congr 1
  simp only [mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem dot_elim_self (u : Fin n → ℝ) :
    (Sum.elim u 0 : Fin n ⊕ Fin p → ℝ) ⬝ᵥ (Sum.elim u 0) = ∑ i, u i ^ 2 := by
  simp [dotProduct, Fintype.sum_sum_type, sq]

private theorem quad_le_of_split (X H M : Matrix (Fin n) (Fin p) ℝ) (hXHM : X = H + M) {T : ℝ}
    (hT : ∀ u : Fin n → ℝ, ∑ j, (∑ i, u i * H i j) ^ 2 ≤ T * ∑ i, u i ^ 2)
    (hM : ∑ i, ∑ j, M i j ^ 2 ≤ 1) (u : Fin n → ℝ) :
    ∑ j, (∑ i, u i * X i j) ^ 2 ≤ (2 * T + 2) * ∑ i, u i ^ 2 := by
  have hu : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hb : ∑ j, (∑ i, u i * M i j) ^ 2 ≤ (∑ i, u i ^ 2) * ∑ i, ∑ j, M i j ^ 2 := by
    rw [Finset.sum_comm (f := fun i j => M i j ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq univ u (fun i => M i j)
    exact this
  calc ∑ j, (∑ i, u i * X i j) ^ 2
      = ∑ j, (∑ i, u i * H i j + ∑ i, u i * M i j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hXHM, ← Finset.sum_add_distrib]
        simp [mul_add]
    _ ≤ ∑ j, (2 * (∑ i, u i * H i j) ^ 2 + 2 * (∑ i, u i * M i j) ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        nlinarith [sq_nonneg (∑ i, u i * H i j - ∑ i, u i * M i j)]
    _ = 2 * ∑ j, (∑ i, u i * H i j) ^ 2 + 2 * ∑ j, (∑ i, u i * M i j) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (T * ∑ i, u i ^ 2) + 2 * ((∑ i, u i ^ 2) * 1) := by
        gcongr
        · exact hT u
        · exact hb.trans (mul_le_mul_of_nonneg_left hM hu)
    _ = (2 * T + 2) * ∑ i, u i ^ 2 := by ring

private theorem quad_le_frob (X : Matrix (Fin n) (Fin p) ℝ) (u : Fin n → ℝ) :
    ∑ j, (∑ i, u i * X i j) ^ 2 ≤ (∑ i, ∑ j, X i j ^ 2) * ∑ i, u i ^ 2 := by
  rw [Finset.sum_comm (f := fun i j => X i j ^ 2), Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq univ u (fun i => X i j)
  linarith [mul_comm (∑ i, u i ^ 2) (∑ i, X i j ^ 2)]

private theorem exists_nat_log_poly_le (c : ℝ) (hc : 0 ≤ c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c * (Real.log N + 1) ^ 6 ≤ N := by
  have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 one_ne_zero
  simp only [one_mul, add_zero] at ht
  have hev : ∀ᶠ x : ℝ in atTop, 64 * c * (Real.log x ^ 6 / x) ≤ 1 := by
    have := (ht.const_mul (64 * c))
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop (Real.exp 1)))
  refine ⟨⌈x₀⌉₊ + 1, fun N hN => ?_⟩
  have hNx : x₀ ≤ N := by
    have := Nat.le_ceil x₀
    have h2 : (⌈x₀⌉₊ : ℝ) ≤ N := by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ N)
    linarith
  obtain ⟨h1, h2⟩ := hx₀ N hNx
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos 1) h2
  have hlog1 : 1 ≤ Real.log N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h2
  have hle : Real.log N + 1 ≤ 2 * Real.log N := by linarith
  have h6 : (Real.log N + 1) ^ 6 ≤ 64 * Real.log N ^ 6 := by
    calc (Real.log N + 1) ^ 6 ≤ (2 * Real.log N) ^ 6 := by gcongr
      _ = 64 * Real.log N ^ 6 := by ring
  have : 64 * c * Real.log N ^ 6 ≤ N := by
    rw [mul_div_assoc'] at h1
    rwa [div_le_one hNpos] at h1
  calc c * (Real.log N + 1) ^ 6 ≤ c * (64 * Real.log N ^ 6) := by gcongr
    _ = 64 * c * Real.log N ^ 6 := by ring
    _ ≤ N := this



/-- Truncation and recentring of independent entries. -/
private theorem exists_trunc_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (X : Fin n × Fin p → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ e, Measurable (X e))
    (hcent : ∀ e, ∫ ω, X e ω ∂μ = 0) (hint2 : ∀ e, Integrable (fun ω => X e ω ^ 2) μ)
    {lam S2 τ : ℝ} (hlam : 0 ≤ lam) (hvar : ∀ e, ∫ ω, X e ω ^ 2 ∂μ ≤ S2)
    (htail : ∀ e, μ.real {ω | lam < |X e ω|} ≤ τ) (hτ : S2 * τ ≤ 1)
    (hsum : (n : ℝ) * p * (S2 * τ) ≤ 1) :
    ∃ (m : Fin n × Fin p → ℝ) (H : Fin n × Fin p → Ω → ℝ), iIndepFun H μ ∧
      (∀ e, Measurable (H e)) ∧ (∀ e, ∫ ω, H e ω ∂μ = 0) ∧ (∀ e ω, |H e ω| ≤ lam + 1) ∧
      (∀ e, ∫ ω, H e ω ^ 2 ∂μ ≤ S2) ∧
      (∑ i, ∑ j, (Matrix.of fun (i : Fin n) (j : Fin p) => m (i, j)) i j ^ 2 ≤ 1) ∧
      ∀ ω, (∀ e, |X e ω| ≤ lam) → ∀ e, X e ω = H e ω + m e := by
  set m : Fin n × Fin p → ℝ := fun e => ∫ ω, trunc lam (X e ω) ∂μ with hm
  have hm_sq : ∀ e, m e ^ 2 ≤ S2 * τ := by
    intro e
    have h := abs_integral_trunc_le (hmeas e) (hint2 e) (hcent e) lam
    have hX2 : 0 ≤ ∫ ω, X e ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    calc m e ^ 2 = |m e| ^ 2 := (sq_abs _).symm
      _ ≤ (√(∫ ω, X e ω ^ 2 ∂μ) * √(μ.real {ω | lam < |X e ω|})) ^ 2 := by gcongr
      _ = (∫ ω, X e ω ^ 2 ∂μ) * μ.real {ω | lam < |X e ω|} := by
          rw [mul_pow, Real.sq_sqrt hX2, Real.sq_sqrt measureReal_nonneg]
      _ ≤ S2 * τ := mul_le_mul (hvar e) (htail e) measureReal_nonneg
          (le_trans hX2 (hvar e))
  have hm_abs : ∀ e, |m e| ≤ 1 := by
    intro e
    rw [← sq_le_one_iff_abs_le_one]; exact (hm_sq e).trans hτ
  refine ⟨m, fun e ω => trunc lam (X e ω) - m e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hind.comp (fun e x => trunc lam x - m e) (fun e => (measurable_trunc lam).sub_const _)
  · exact fun e => ((measurable_trunc lam).comp (hmeas e)).sub_const _
  · intro e
    have hZint : Integrable (fun ω => trunc lam (X e ω)) μ :=
      Integrable.of_bound (C := lam) ((measurable_trunc lam).comp (hmeas e)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_trunc_le hlam _)
    rw [integral_sub hZint (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  · intro e ω
    calc |trunc lam (X e ω) - m e| ≤ |trunc lam (X e ω)| + |m e| := abs_sub _ _
      _ ≤ lam + 1 := add_le_add (abs_trunc_le hlam _) (hm_abs e)
  · intro e
    have hZint : Integrable (fun ω => trunc lam (X e ω)) μ :=
      Integrable.of_bound (C := lam) ((measurable_trunc lam).comp (hmeas e)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_trunc_le hlam _)
    have hZ2int : Integrable (fun ω => trunc lam (X e ω) ^ 2) μ :=
      Integrable.of_bound (C := lam ^ 2)
        (((measurable_trunc lam).comp (hmeas e)).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_trunc_le hlam _) 2)
    have hexp : ∀ ω, (trunc lam (X e ω) - m e) ^ 2 =
        trunc lam (X e ω) ^ 2 - 2 * m e * trunc lam (X e ω) + m e ^ 2 := fun ω => by ring
    simp_rw [hexp]
    rw [integral_add (f := fun ω => trunc lam (X e ω) ^ 2 - 2 * m e * trunc lam (X e ω))
        (g := fun _ => m e ^ 2) (hZ2int.sub (hZint.const_mul _)) (integrable_const _),
      integral_sub (f := fun ω => trunc lam (X e ω) ^ 2)
        (g := fun ω => 2 * m e * trunc lam (X e ω)) hZ2int (hZint.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have hZ2le : ∫ ω, trunc lam (X e ω) ^ 2 ∂μ ≤ ∫ ω, X e ω ^ 2 ∂μ :=
      integral_mono hZ2int (hint2 e) fun ω => trunc_sq_le _ _
    have hme : (∫ ω, trunc lam (X e ω) ∂μ) = m e := rfl
    rw [hme]
    have hm2 : 0 ≤ m e ^ 2 := sq_nonneg _
    have hv := hvar e
    nlinarith
  · calc ∑ i, ∑ j, (Matrix.of fun (i : Fin n) (j : Fin p) => m (i, j)) i j ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin p, S2 * τ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hm_sq (i, j)
      _ = (n : ℝ) * p * (S2 * τ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 1 := hsum
  · intro ω hω e
    change X e ω = trunc lam (X e ω) - m e + m e
    rw [trunc_eq_of_abs_le (hω e)]; ring



private theorem measureReal_quad_gt_le_small {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (X : Fin n × Fin p → Ω → ℝ) {lam K2 : ℝ} (hK : (n : ℝ) * p * lam ^ 2 ≤ K2) :
    μ.real {ω | ∃ u : Fin n → ℝ, K2 * ∑ i, u i ^ 2 < ∑ j, (∑ i, u i * X (i, j) ω) ^ 2} ≤
      μ.real {ω | ∃ e, lam < |X e ω|} := by
  refine measureReal_mono fun ω ⟨u, hu⟩ => ?_
  by_contra hω
  simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hω
  have hfrob : ∑ i, ∑ j, X (i, j) ω ^ 2 ≤ (n : ℝ) * p * lam ^ 2 := by
    calc ∑ i, ∑ j, X (i, j) ω ^ 2 ≤ ∑ _i : Fin n, ∑ _j : Fin p, lam ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hω (i, j)) 2
      _ = (n : ℝ) * p * lam ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hq := quad_le_frob (rmat X ω) u
  simp only [rmat, Matrix.of_apply] at hq
  have hu0 : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have := hq.trans (mul_le_mul_of_nonneg_right (hfrob.trans hK) hu0)
  linarith

private theorem measureReal_quad_gt_le_large {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X H : Fin n × Fin p → Ω → ℝ) (m : Fin n × Fin p → ℝ)
    (hHind : iIndepFun H μ) (hHmeas : ∀ e, Measurable (H e)) (hHcent : ∀ e, ∫ ω, H e ω ∂μ = 0)
    {lam S2 : ℝ} (hS2 : 1 ≤ S2) (hHbd : ∀ e ω, |H e ω| ≤ lam + 1)
    (hHvar : ∀ e, ∫ ω, H e ω ^ 2 ∂μ ≤ S2)
    (hm : ∑ i, ∑ j, (Matrix.of fun (i : Fin n) (j : Fin p) => m (i, j)) i j ^ 2 ≤ 1)
    (hsplit : ∀ ω, (∀ e, |X e ω| ≤ lam) → ∀ e, X e ω = H e ω + m e) {K2 : ℝ} (m₂ : ℕ)
    (hN1 : (1 : ℝ) ≤ n + p)
    (hcond : 2 * ((2 ^ m₂ + 1 : ℕ) : ℝ) ^ 4 * max (lam + 1) √S2 ^ 2 ≤ ((n : ℝ) + p) * S2)
    (hK : 2 * (9 * exp 1 ^ 2 * ((n : ℝ) + p) * S2) + 2 ≤ K2) :
    μ.real {ω | ∃ u : Fin n → ℝ, K2 * ∑ i, u i ^ 2 < ∑ j, (∑ i, u i * X (i, j) ω) ^ 2} ≤
      μ.real {ω | ∃ e, lam < |X e ω|} + 2 * ((n : ℝ) + p) / exp (2 * 2 ^ m₂) := by
  classical
  have hs0 : 0 < √S2 := Real.sqrt_pos.mpr (by linarith)
  have hss : √S2 ^ 2 = S2 := Real.sq_sqrt (by linarith)
  have hsBd : √S2 ≤ max (lam + 1) √S2 := le_max_right _ _
  have hBd0 : 0 ≤ max (lam + 1) √S2 := hs0.le.trans hsBd
  have hHbd' : ∀ e ω, |H e ω| ≤ max (lam + 1) √S2 := fun e ω => (hHbd e ω).trans (le_max_left _ _)
  have hHvar' : ∀ e, ∫ ω, H e ω ^ 2 ∂μ ≤ √S2 ^ 2 := fun e => by rw [hss]; exact hHvar e
  have hAsym : ∀ ω, (fromBlocks 0 (rmat H ω) (rmat H ω)ᵀ 0)ᵀ =
      fromBlocks 0 (rmat H ω) (rmat H ω)ᵀ 0 := fun ω => by
    simp only [fromBlocks_transpose, transpose_zero, transpose_transpose]
  have hcast : (((n + p : ℕ) : ℝ)) = (n : ℝ) + p := by push_cast; ring
  have hEtr : ∫ ω, trace ((fromBlocks 0 (rmat H ω) (rmat H ω)ᵀ 0) ^ (2 * 2 ^ m₂)) ∂μ ≤
      2 * ((n : ℝ) + p) * (9 * ((n : ℝ) + p) * √S2 ^ 2) ^ (2 ^ m₂) := by
    have h1 := integral_trace_pow_le H hHind hHmeas hHcent hs0.le hsBd hHbd' hHvar' (2 ^ m₂)
    rw [hcast] at h1
    refine h1.trans (sum_bound hN1 hs0 (2 ^ m₂) ?_)
    rw [hss]; push_cast at hcond ⊢; exact hcond
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 9 * exp 1 ^ 2 * ((n : ℝ) + p) * S2 := ⟨_, rfl⟩
  rw [← hT] at hK
  have hT0 : 0 < T := by rw [hT]; positivity
  have hBad : μ.real {ω | T ^ (2 ^ m₂) ≤
      trace ((fromBlocks 0 (rmat H ω) (rmat H ω)ᵀ 0) ^ (2 * 2 ^ m₂))} ≤
      2 * ((n : ℝ) + p) / exp (2 * 2 ^ m₂) := by
    have hint := integrable_trace_pow (μ := μ) H hHmeas hHbd' hBd0 (2 * 2 ^ m₂)
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Filter.Eventually.of_forall fun ω => trace_pow_two_mul_nonneg _ (hAsym ω) (2 ^ m₂))
      hint (T ^ (2 ^ m₂))
    have he : exp 1 ^ 2 = exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hT' : T = (9 * ((n : ℝ) + p) * √S2 ^ 2) * exp 2 := by rw [hT, hss, he]; ring
    have hTeq : T ^ (2 ^ m₂) = (9 * ((n : ℝ) + p) * √S2 ^ 2) ^ (2 ^ m₂) * exp (2 * 2 ^ m₂) := by
      rw [hT', mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast; ring
    generalize μ.real {ω | T ^ (2 ^ m₂) ≤
      trace ((fromBlocks 0 (rmat H ω) (rmat H ω)ᵀ 0) ^ (2 * 2 ^ m₂))} = bb at hmk ⊢
    generalize ∫ ω, trace ((fromBlocks 0 (rmat H ω) (rmat H ω)ᵀ 0) ^ (2 * 2 ^ m₂)) ∂μ = EE
      at hmk hEtr
    generalize (9 * ((n : ℝ) + p) * √S2 ^ 2) ^ (2 ^ m₂) = cc at hTeq hEtr
    have hcc : 0 < cc := by
      have : 0 < T ^ (2 ^ m₂) := pow_pos hT0 _
      rw [hTeq] at this
      exact pos_of_mul_pos_left this (Real.exp_pos _).le
    rw [hTeq] at hmk
    rw [le_div_iff₀ (Real.exp_pos _)]
    have h1 : cc * (bb * exp (2 * 2 ^ m₂)) ≤ cc * (2 * ((n : ℝ) + p)) := by
      have := hmk.trans hEtr
      linarith [this]
    exact le_of_mul_le_mul_left h1 hcc
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hBad))
  intro ω ⟨u, hu⟩
  by_contra hω
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_exists, not_lt, not_le] at hω
  obtain ⟨hω1, hω2⟩ := hω
  have hHq : ∀ v : Fin n → ℝ, ∑ j, (∑ i, v i * rmat H ω i j) ^ 2 ≤ T * ∑ i, v i ^ 2 := by
    intro v
    have h1 := norm_sq_pow_le_trace _ (hAsym ω) (Sum.elim v 0) m₂
    rw [dilation_quad, dot_elim_self] at h1
    have hv0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hlhs0 : 0 ≤ ∑ j, (∑ i, v i * rmat H ω i j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h2 : (∑ j, (∑ i, v i * rmat H ω i j) ^ 2) ^ (2 ^ m₂) ≤ (T * ∑ i, v i ^ 2) ^ (2 ^ m₂) := by
      calc (∑ j, (∑ i, v i * rmat H ω i j) ^ 2) ^ (2 ^ m₂)
          ≤ (∑ i, v i ^ 2) ^ (2 ^ m₂) *
              trace ((fromBlocks 0 (rmat H ω) (rmat H ω)ᵀ 0) ^ (2 * 2 ^ m₂)) := h1
        _ ≤ (∑ i, v i ^ 2) ^ (2 ^ m₂) * T ^ (2 ^ m₂) := by gcongr
        _ = (T * ∑ i, v i ^ 2) ^ (2 ^ m₂) := by rw [mul_pow]; ring
    exact (pow_le_pow_iff_left₀ hlhs0 (by positivity) (by positivity)).mp h2
  have hsplitω : rmat X ω = rmat H ω + Matrix.of fun (i : Fin n) (j : Fin p) => m (i, j) := by
    ext i j
    simp only [rmat, Matrix.of_apply, Matrix.add_apply]
    exact hsplit ω hω1 (i, j)
  have hquad := quad_le_of_split (rmat X ω) (rmat H ω) _ hsplitω hHq hm u
  simp only [rmat, Matrix.of_apply] at hquad
  have hu0 : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have := hquad.trans (mul_le_mul_of_nonneg_right hK hu0)
  linarith



private theorem clog_bounds {Q : ℕ} (hQ : 1 ≤ Q) :
    Q ≤ 2 ^ Nat.clog 2 Q ∧ 2 ^ Nat.clog 2 Q + 1 ≤ 2 * Q := by
  refine ⟨Nat.le_pow_clog one_lt_two Q, ?_⟩
  rcases Nat.lt_or_ge 1 Q with h | h
  · have h1 := Nat.pow_pred_clog_lt_self 2 h
    have hm : 0 < Nat.clog 2 Q := Nat.clog_pos one_lt_two h
    have h2 : 2 ^ Nat.clog 2 Q = 2 * 2 ^ (Nat.clog 2 Q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    rw [h2]
    generalize 2 ^ (Nat.clog 2 Q - 1) = t at h1
    omega
  · have hQ1' : Q = 1 := by omega
    rw [hQ1', Nat.clog_one_right]; omega

private theorem cond_arith {δ L a c s lam Q q1 : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (ha : 0 < a)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hlam : 0 ≤ lam) (hlamup : lam ≤ a * ((δ + 2) * (2 * L) + c))
    (hQup : Q < (δ + 1) * L + 1 + 1) (hq1 : q1 ≤ 2 * Q) (hq10 : 0 ≤ q1) :
    2 * q1 ^ 4 * max (lam + 1) s ^ 2 ≤
      2 * (2 * δ + 7) ^ 4 * (2 * a * (δ + 2) + a * c + 1 + s) ^ 2 * (L + 1) ^ 6 := by
  have hq_up : q1 ≤ (2 * δ + 7) * (L + 1) := by
    have h1 : (2 * δ + 7) * (L + 1) = 2 * (δ * L) + 7 * L + 2 * δ + 7 := by ring
    have h2 : (δ + 1) * L + 1 + 1 = δ * L + L + 2 := by ring
    rw [h1]; rw [h2] at hQup
    have : 0 ≤ δ * L := mul_nonneg hδ.le hL0
    linarith
  have hBd_up : max (lam + 1) s ≤ (2 * a * (δ + 2) + a * c + 1 + s) * (L + 1) := by
    have h1 : max (lam + 1) s ≤ lam + 1 + s := max_le (by linarith) (by linarith)
    have h2 : lam ≤ 2 * a * (δ + 2) * L + a * c := by
      have : a * ((δ + 2) * (2 * L) + c) = 2 * a * (δ + 2) * L + a * c := by ring
      linarith
    have h3 : (2 * a * (δ + 2) + a * c + 1 + s) * (L + 1) =
        2 * a * (δ + 2) * L + (a * c + 1 + s) * L + (2 * a * (δ + 2) + a * c + 1 + s) := by ring
    have h4 : 0 ≤ (a * c + 1 + s) * L := by positivity
    have h5 : 0 ≤ 2 * a * (δ + 2) := by positivity
    rw [h3]; linarith
  have hBd0 : 0 ≤ max (lam + 1) s := le_max_of_le_right hs
  have hL1 : 0 ≤ L + 1 := by linarith
  calc 2 * q1 ^ 4 * max (lam + 1) s ^ 2
      ≤ 2 * ((2 * δ + 7) * (L + 1)) ^ 4 * ((2 * a * (δ + 2) + a * c + 1 + s) * (L + 1)) ^ 2 := by
        gcongr
    _ = 2 * (2 * δ + 7) ^ 4 * (2 * a * (δ + 2) + a * c + 1 + s) ^ 2 * (L + 1) ^ 6 := by ring

private theorem two_mul_div_exp_le {N δ : ℝ} (hN : 1 ≤ N) {Q : ℕ}
    (hQ : (δ + 1) * Real.log N + 1 ≤ Q) (hδ : 0 < δ) {q : ℕ} (hq : Q ≤ q) :
    2 * N / exp (2 * q) ≤ N ^ (-δ) := by
  have hNpos : 0 < N := by linarith
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg hN
  rw [div_le_iff₀ (Real.exp_pos _)]
  have hqQ : 2 * (δ + 1) * Real.log N + 2 ≤ 2 * (q : ℝ) := by
    have : (Q : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hexp : exp (2 * (δ + 1) * Real.log N + 2) ≤ exp (2 * q) := Real.exp_le_exp.mpr hqQ
  have hNe : exp (2 * (δ + 1) * Real.log N) = N ^ (2 * (δ + 1)) := by
    rw [Real.rpow_def_of_pos hNpos]; ring_nf
  have hmul : N ^ (-δ) * N ^ (2 * (δ + 1)) = N ^ (δ + 2) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have hNδ2 : N ≤ N ^ (δ + 2) := by
    calc N = N ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ N ^ (δ + 2) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have he2 : (2 : ℝ) ≤ exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
  have hNpow0 : 0 ≤ N ^ (-δ) := Real.rpow_nonneg hNpos.le _
  calc 2 * N ≤ exp 2 * N ^ (δ + 2) := by nlinarith
    _ = N ^ (-δ) * exp (2 * (δ + 1) * Real.log N + 2) := by
        rw [Real.exp_add, hNe, ← mul_assoc, hmul]; ring
    _ ≤ N ^ (-δ) * exp (2 * q) := by gcongr

private theorem quad_bound_large {α' : ℝ≥0} {δ S2 c₀ cq cB Kl : ℝ} {N₀ : ℕ} (hδ : 0 < δ)
    (hα'0 : (0 : ℝ) < α') (hS2 : 1 ≤ S2) (hc₀ : 0 ≤ c₀) (hcq : cq = 2 * δ + 7)
    (hcB : cB = 2 * α' * (δ + 2) + α' * c₀ + 1 + √S2)
    (hN₀ : ∀ N : ℕ, N₀ ≤ N → 2 * cq ^ 4 * cB ^ 2 / S2 * (Real.log N + 1) ^ 6 ≤ N)
    (hKl2 : Kl ^ 2 = 18 * exp 1 ^ 2 * S2 * 2 + 4) (hKl0 : 0 ≤ Kl) {K : ℝ} (hKK : Kl ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X H : Fin n × Fin p → Ω → ℝ) (m : Fin n × Fin p → ℝ) (hHind : iIndepFun H μ)
    (hHmeas : ∀ e, Measurable (H e)) (hHcent : ∀ e, ∫ ω, H e ω ∂μ = 0) {lam : ℝ}
    (hlam : lam = α' * ((δ + 2) * Real.log ((n : ℝ) * p) + c₀)) (hlam0 : 0 ≤ lam)
    (hHbd : ∀ e ω, |H e ω| ≤ lam + 1) (hHvar : ∀ e, ∫ ω, H e ω ^ 2 ∂μ ≤ S2)
    (hm : ∑ i, ∑ j, (Matrix.of fun (i : Fin n) (j : Fin p) => m (i, j)) i j ^ 2 ≤ 1)
    (hsplit : ∀ ω, (∀ e, |X e ω| ≤ lam) → ∀ e, X e ω = H e ω + m e)
    (hn : 0 < n) (hp : 0 < p) (hNN : N₀ ≤ n + p) :
    μ.real {ω | ∃ u : Fin n → ℝ, K ^ 2 * (max n p : ℕ) * ∑ i, u i ^ 2 <
        ∑ j, (∑ i, u i * X (i, j) ω) ^ 2} ≤
      μ.real {ω | ∃ e, lam < |X e ω|} + ((n : ℝ) + p) ^ (-δ) := by
  have hN1 : (1 : ℝ) ≤ (n : ℝ) + p := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hnp0 : (0 : ℝ) < (n : ℝ) * p := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < p := by exact_mod_cast hp
    positivity
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log ((n : ℝ) + p) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg hN1
  have hlognp_le : Real.log ((n : ℝ) * p) ≤ 2 * L := by
    have hle : (n : ℝ) * p ≤ ((n : ℝ) + p) ^ 2 := by
      have h1 : ((n : ℝ) + p) ^ 2 = (n : ℝ) * p + ((n : ℝ) ^ 2 + (n : ℝ) * p + (p : ℝ) ^ 2) := by
        ring
      have h2 : 0 ≤ (n : ℝ) ^ 2 + (n : ℝ) * p + (p : ℝ) ^ 2 := by positivity
      linarith
    calc Real.log ((n : ℝ) * p) ≤ Real.log (((n : ℝ) + p) ^ 2) := Real.log_le_log hnp0 hle
      _ = 2 * L := by rw [Real.log_pow, hL]; push_cast; ring
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ⌈(δ + 1) * L + 1⌉₊ := ⟨_, rfl⟩
  have hQlow : (δ + 1) * L + 1 ≤ Q := by rw [hQ]; exact Nat.le_ceil _
  have hQup : (Q : ℝ) < (δ + 1) * L + 1 + 1 := by
    rw [hQ]; exact Nat.ceil_lt_add_one (by positivity)
  have hQ1 : 1 ≤ Q := by
    have h1 : (1 : ℝ) ≤ (δ + 1) * L + 1 := by
      have : 0 ≤ (δ + 1) * L := mul_nonneg (by linarith) hL0
      linarith
    exact_mod_cast h1.trans hQlow
  obtain ⟨hQq, hq2Q⟩ := clog_bounds hQ1
  have hlam_up : lam ≤ α' * ((δ + 2) * (2 * L) + c₀) := by
    have hδ2 : 0 ≤ δ + 2 := by linarith
    have h3 := mul_le_mul_of_nonneg_left hlognp_le hδ2
    rw [hlam]
    exact mul_le_mul_of_nonneg_left (by linarith) hα'0.le
  have hcond : 2 * ((2 ^ Nat.clog 2 Q + 1 : ℕ) : ℝ) ^ 4 * max (lam + 1) √S2 ^ 2 ≤
      ((n : ℝ) + p) * S2 := by
    have hq1 : ((2 ^ Nat.clog 2 Q + 1 : ℕ) : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hq2Q
    have h1 := cond_arith hδ hL0 hα'0 hc₀ (Real.sqrt_nonneg S2) hlam0 hlam_up hQup hq1
      (Nat.cast_nonneg _)
    have hpoly := hN₀ (n + p) hNN
    push_cast at hpoly
    rw [← hL, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at hpoly
    rw [hcq, hcB] at hpoly
    linarith
  have hmax1 : (1 : ℝ) ≤ ((max n p : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ max n p)
  have hKbig : 2 * (9 * exp 1 ^ 2 * ((n : ℝ) + p) * S2) + 2 ≤ K ^ 2 * (max n p : ℕ) := by
    have hN2 : (n : ℝ) + p ≤ 2 * ((max n p : ℕ) : ℝ) := by
      have : n + p ≤ 2 * max n p := by omega
      exact_mod_cast this
    have hS2e : 0 ≤ 18 * exp 1 ^ 2 * S2 := by positivity
    have hKl_le : Kl ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hKl0 hKK 2
    calc 2 * (9 * exp 1 ^ 2 * ((n : ℝ) + p) * S2) + 2
        = 18 * exp 1 ^ 2 * S2 * ((n : ℝ) + p) + 2 := by ring
      _ ≤ 18 * exp 1 ^ 2 * S2 * (2 * ((max n p : ℕ) : ℝ)) + 4 * ((max n p : ℕ) : ℝ) := by
          gcongr; linarith
      _ = Kl ^ 2 * (max n p : ℕ) := by rw [hKl2]; ring
      _ ≤ K ^ 2 * (max n p : ℕ) := by gcongr
  have hmain := measureReal_quad_gt_le_large X H m hHind hHmeas hHcent hS2 hHbd hHvar
    hm hsplit (Nat.clog 2 Q) hN1 hcond hKbig
  have hQ' : (δ + 1) * Real.log ((n : ℝ) + p) + 1 ≤ Q := by rw [← hL]; exact hQlow
  have hexp := two_mul_div_exp_le hN1 hQ' hδ hQq
  push_cast at hexp
  linarith

private theorem quad_bound_small {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {α' : ℝ≥0} {δ c₀ lam₀ : ℝ} {N₀ : ℕ} (hδ : 0 < δ) (hα'0 : (0 : ℝ) < α')
    (hlam₀ : lam₀ = α' * ((δ + 2) * Real.log ((N₀ : ℝ) ^ 2) + c₀)) (hlam₀0 : 0 ≤ lam₀) {K : ℝ}
    (hKK : (N₀ : ℝ) * lam₀ ≤ K) (X : Fin n × Fin p → Ω → ℝ) {lam : ℝ}
    (hlam : lam = α' * ((δ + 2) * Real.log ((n : ℝ) * p) + c₀)) (hlam0 : 0 ≤ lam)
    (hn : 0 < n) (hp : 0 < p) (hNN : n + p < N₀) :
    μ.real {ω | ∃ u : Fin n → ℝ, K ^ 2 * (max n p : ℕ) * ∑ i, u i ^ 2 <
        ∑ j, (∑ i, u i * X (i, j) ω) ^ 2} ≤ μ.real {ω | ∃ e, lam < |X e ω|} := by
  have hnp0 : (0 : ℝ) < (n : ℝ) * p := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < p := by exact_mod_cast hp
    positivity
  have hnpN : (n : ℝ) * p ≤ (N₀ : ℝ) ^ 2 := by
    have h1 : (n : ℝ) ≤ N₀ := by exact_mod_cast (by omega : n ≤ N₀)
    have h2 : (p : ℝ) ≤ N₀ := by exact_mod_cast (by omega : p ≤ N₀)
    calc (n : ℝ) * p ≤ (N₀ : ℝ) * N₀ := mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (N₀ : ℝ) ^ 2 := (sq _).symm
  have hlam_le : lam ≤ lam₀ := by
    have hlog : Real.log ((n : ℝ) * p) ≤ Real.log ((N₀ : ℝ) ^ 2) := Real.log_le_log hnp0 hnpN
    have hδ2 : 0 ≤ δ + 2 := by linarith
    have h3 := mul_le_mul_of_nonneg_left hlog hδ2
    rw [hlam, hlam₀]
    exact mul_le_mul_of_nonneg_left (by linarith) hα'0.le
  have hmax1 : (1 : ℝ) ≤ ((max n p : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ max n p)
  have hKs0 : 0 ≤ (N₀ : ℝ) * lam₀ := mul_nonneg (Nat.cast_nonneg _) hlam₀0
  have hK2 : (n : ℝ) * p * lam ^ 2 ≤ K ^ 2 * (max n p : ℕ) := by
    calc (n : ℝ) * p * lam ^ 2 ≤ (N₀ : ℝ) ^ 2 * lam₀ ^ 2 := by gcongr
      _ = ((N₀ : ℝ) * lam₀) ^ 2 := by ring
      _ ≤ K ^ 2 := pow_le_pow_left₀ hKs0 hKK 2
      _ ≤ K ^ 2 * (max n p : ℕ) := le_mul_of_one_le_right (sq_nonneg _) hmax1
  exact measureReal_quad_gt_le_small X hK2



-- The quadratic form of a random matrix with independent, centred, sub-exponential entries is at
-- most `K² max(n, p)` times the squared norm, for every vector, outside an event of probability at
-- most `(n + p)^(-δ) + (n p)^(-δ)`; `K` depends only on the sub-exponential parameters and `δ`.
theorem exists_measureReal_quad_gt_le (ν α : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n p : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X : Fin n × Fin p → Ω → ℝ), iIndepFun X μ →
      (∀ e, Measurable (X e)) → (∀ e, ∫ ω, X e ω ∂μ = 0) →
      (∀ e, HasSubexponentialMGF (X e) ν α μ) →
      μ.real {ω | ∃ u : Fin n → ℝ, K ^ 2 * (max n p : ℕ) * ∑ i, u i ^ 2 <
          ∑ j, (∑ i, u i * X (i, j) ω) ^ 2} ≤ ((n : ℝ) + p) ^ (-δ) + ((n : ℝ) * p) ^ (-δ) := by
  classical
  obtain ⟨α', hα'⟩ : ∃ a : ℝ≥0, a = max α 1 := ⟨_, rfl⟩
  have hα'1 : (1 : ℝ) ≤ α' := by rw [hα']; exact_mod_cast le_max_right α 1
  have hα'0 : (0 : ℝ) < α' := by linarith
  have hα'0' : (0 : ℝ≥0) < α' := by exact_mod_cast hα'0
  obtain ⟨S2, hS2def⟩ : ∃ S : ℝ, S = 16 * (α' : ℝ) ^ 2 * exp ((ν : ℝ) ^ 2 / (8 * (α' : ℝ) ^ 2)) :=
    ⟨_, rfl⟩
  have hS2 : 1 ≤ S2 := by
    have h1 : (1 : ℝ) ≤ exp ((ν : ℝ) ^ 2 / (8 * (α' : ℝ) ^ 2)) := Real.one_le_exp (by positivity)
    have h2 : (1 : ℝ) ≤ (α' : ℝ) ^ 2 := one_le_pow₀ hα'1
    rw [hS2def]; nlinarith
  obtain ⟨c₀, hc₀def⟩ : ∃ c : ℝ, c = Real.log 2 + (ν : ℝ) ^ 2 / (2 * (α' : ℝ) ^ 2) + Real.log S2 :=
    ⟨_, rfl⟩
  have hc₀ : 0 ≤ c₀ := by
    have := Real.log_nonneg hS2
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [hc₀def]; positivity
  obtain ⟨cq, hcq⟩ : ∃ c : ℝ, c = 2 * δ + 7 := ⟨_, rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ c : ℝ, c = 2 * α' * (δ + 2) + α' * c₀ + 1 + √S2 := ⟨_, rfl⟩
  have hcq0 : 0 ≤ cq := by rw [hcq]; linarith
  have hcB0 : 0 ≤ cB := by rw [hcB]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_log_poly_le (2 * cq ^ 4 * cB ^ 2 / S2) (by positivity)
  obtain ⟨lam₀, hlam₀⟩ : ∃ l : ℝ, l = α' * ((δ + 2) * Real.log ((N₀ : ℝ) ^ 2) + c₀) := ⟨_, rfl⟩
  have hlam₀0 : 0 ≤ lam₀ := by
    rcases Nat.eq_zero_or_pos N₀ with h | h
    · rw [hlam₀, h]; simp only [Nat.cast_zero]; positivity
    · have : 0 ≤ Real.log ((N₀ : ℝ) ^ 2) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ N₀ := by exact_mod_cast h
        nlinarith)
      rw [hlam₀]; positivity
  obtain ⟨Kl, hKl⟩ : ∃ k : ℝ, k = √(18 * exp 1 ^ 2 * S2 * 2 + 4) := ⟨_, rfl⟩
  have hKl2 : Kl ^ 2 = 18 * exp 1 ^ 2 * S2 * 2 + 4 := by
    rw [hKl]; exact Real.sq_sqrt (by positivity)
  have hKl0 : 0 ≤ Kl := by rw [hKl]; exact Real.sqrt_nonneg _
  refine ⟨max ((N₀ : ℝ) * lam₀) Kl, le_max_of_le_right hKl0, ?_⟩
  intro n p Ω _ μ _ X hind hmeas hcent hsub
  -- degenerate dimensions
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : {ω : Ω | ∃ u : Fin 0 → ℝ, max ((N₀ : ℝ) * lam₀) Kl ^ 2 * (max 0 p : ℕ) * ∑ i, u i ^ 2 <
        ∑ j : Fin p, (∑ i : Fin 0, u i * X (i, j) ω) ^ 2} = ∅ := by
      ext ω; simp
    rw [this, measureReal_empty]; positivity
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    have : {ω : Ω | ∃ u : Fin n → ℝ, max ((N₀ : ℝ) * lam₀) Kl ^ 2 * (max n 0 : ℕ) * ∑ i, u i ^ 2 <
        ∑ j : Fin 0, (∑ i, u i * X (i, j) ω) ^ 2} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, univ_eq_empty, sum_empty, Set.mem_empty_iff_false,
        iff_false, not_exists, not_lt]
      intro u
      have : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      positivity
    rw [this, measureReal_empty]; positivity
  have hnp1 : (1 : ℝ) ≤ (n : ℝ) * p := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  have hnp0 : (0 : ℝ) < (n : ℝ) * p := by linarith
  have hsub' : ∀ e, HasSubexponentialMGF (X e) ν α' μ := fun e =>
    hasSubexponentialMGF_mono (hsub e) (by rw [hα']; exact le_max_left α 1)
  have hint2 : ∀ e, Integrable (fun ω => X e ω ^ 2) μ := fun e =>
    integrable_sq_of_hasSubexponentialMGF (hmeas e).aemeasurable (hsub' e) hα'0'
  have hvarX : ∀ e, ∫ ω, X e ω ^ 2 ∂μ ≤ S2 := fun e => by
    rw [hS2def]; exact integral_sq_le_of_hasSubexponentialMGF (hmeas e).aemeasurable (hsub' e)
      hα'0'
  obtain ⟨lam, hlam⟩ : ∃ l : ℝ, l = α' * ((δ + 2) * Real.log ((n : ℝ) * p) + c₀) := ⟨_, rfl⟩
  have hlognp : 0 ≤ Real.log ((n : ℝ) * p) := Real.log_nonneg hnp1
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  obtain ⟨τ, hτ⟩ : ∃ t : ℝ, t = ((n : ℝ) * p) ^ (-(δ + 2)) / S2 := ⟨_, rfl⟩
  have htail : ∀ e, μ.real {ω | lam < |X e ω|} ≤ τ := by
    intro e
    refine (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun ω hω => le_of_lt hω)).trans
      ((measureReal_abs_ge_le (hsub' e) hα'0' lam).trans (le_of_eq ?_))
    rw [hτ, Real.rpow_def_of_pos hnp0]
    have : -lam / α' + (ν : ℝ) ^ 2 / (2 * (α' : ℝ) ^ 2) =
        Real.log ((n : ℝ) * p) * -(δ + 2) - Real.log 2 - Real.log S2 := by
      rw [hlam, hc₀def]; field_simp; ring
    rw [this, Real.exp_sub, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_log (by linarith : (0 : ℝ) < S2)]
    field_simp
  have hS2τ : S2 * τ = ((n : ℝ) * p) ^ (-(δ + 2)) := by rw [hτ]; field_simp
  have hpow2 : ((n : ℝ) * p) ^ (-(δ + 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hnp1 (by linarith)
  have hnpmul : ((n : ℝ) * p) * ((n : ℝ) * p) ^ (-(δ + 2)) = ((n : ℝ) * p) ^ (-(δ + 1)) := by
    rw [show ((n : ℝ) * p) * ((n : ℝ) * p) ^ (-(δ + 2)) = ((n : ℝ) * p) ^ ((1 : ℝ) + -(δ + 2)) by
      rw [Real.rpow_add hnp0, Real.rpow_one]]
    ring_nf
  have hpow1 : ((n : ℝ) * p) ^ (-(δ + 1)) ≤ ((n : ℝ) * p) ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hnp1 (by linarith)
  have hpow1' : ((n : ℝ) * p) ^ (-(δ + 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hnp1 (by linarith)
  obtain ⟨m, H, hHind, hHmeas, hHcent, hHbd, hHvar, hmsum, hsplit⟩ :=
    exists_trunc_split X hind hmeas hcent hint2 hlam0 hvarX htail (by rw [hS2τ]; exact hpow2)
      (by rw [hS2τ, hnpmul]; exact hpow1')
  have hG1c : μ.real {ω | ∃ e, lam < |X e ω|} ≤ ((n : ℝ) * p) ^ (-δ) := by
    have hsub_union : {ω | ∃ e, lam < |X e ω|} ⊆ ⋃ e, {ω | lam < |X e ω|} := by
      rintro ω ⟨e, he⟩; exact Set.mem_iUnion.mpr ⟨e, he⟩
    have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
    calc μ.real {ω | ∃ e, lam < |X e ω|} ≤ μ.real (⋃ e, {ω | lam < |X e ω|}) :=
          measureReal_mono hsub_union
      _ ≤ ∑ e, μ.real {ω | lam < |X e ω|} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _e : Fin n × Fin p, τ := Finset.sum_le_sum fun e _ => htail e
      _ = ((n : ℝ) * p) * τ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ ((n : ℝ) * p) * (S2 * τ) := by
          have := mul_le_mul_of_nonneg_right hS2 hτ0
          exact mul_le_mul_of_nonneg_left (by linarith) hnp0.le
      _ ≤ ((n : ℝ) * p) ^ (-δ) := by rw [hS2τ, hnpmul]; exact hpow1
  have hfin0 : 0 ≤ ((n : ℝ) + p) ^ (-δ) := by positivity
  by_cases hNN : N₀ ≤ n + p
  · have := quad_bound_large hδ hα'0 hS2 hc₀ hcq hcB hN₀ hKl2 hKl0
      (le_max_right ((N₀ : ℝ) * lam₀) Kl) X H m
      hHind hHmeas hHcent hlam hlam0 hHbd hHvar hmsum hsplit hn hp hNN
    linarith
  · have := quad_bound_small hδ hα'0 hlam₀ hlam₀0 (le_max_left ((N₀ : ℝ) * lam₀) Kl) (μ := μ) X
      hlam hlam0 hn hp
      (Nat.lt_of_not_le hNN)
    linarith

end Final

end MathlibExt.Probability.RandomMatrix
