/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.DiscreteQuadratic.RationalRows
public import MathlibExt.Analysis.DiscreteQuadratic.VariableAnnuli
import Mathlib.NumberTheory.ZetaValues
import MathlibExt.NumberTheory.PrimeCounting.WeightedLargeSieve

/-!
# Local Fourier projections and selected averages for rational Hilbert truncations

The choices of rational and averaging radius are made before taking norms. Local Fourier
projections let us use the same full Hilbert transform on every scale. The comparison with
the sharp truncations appears in `BlockTruncations`.
-/

@[expose] public section

namespace MathlibExt.Analysis.DiscreteQuadratic

noncomputable section

open Finset

/-- For `Q = 2 ^ i`, an ℓ² bound on every finite window for sums of rationally modulated
annuli with `l x ≤ j < u x`. Each output chooses a reduced denominator in `[Q, 2Q)` and
endpoints `l x ≤ u x` with `Q ^ 100 ≤ 2 ^ l x`. The bounds are summable in `i` and
independent of the finitely supported input and the choices. -/
def RationalBound : Prop :=
  ∃ c : ℕ → ℝ, Summable c ∧ ∀ (i : ℕ) (X : Finset ℤ) (r : ℤ → ℚ) (l u : ℤ → ℕ)
    (f : ℤ →₀ ℂ), (∀ x ∈ X, InBand (2 ^ i) (r x)) →
    (∀ x ∈ X, (2 ^ i : ℕ) ^ 100 ≤ 2 ^ l x ∧ l x ≤ u x) →
    windowNorm X (fun x => ∑ j ∈ Ico (l x) (u x), annulus f x (2 ^ j) (r x)) ≤
      c i * windowNorm f.support f

open scoped ComplexConjugate

private def mode (n : ℤ) (t : ℝ) : ℂ := fourier n (t : AddCircle (1 : ℝ))

private lemma mode_cont (n : ℤ) : Continuous (mode n) :=
  (fourier (T := 1) n).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))

private def poly (X : Finset ℤ) (f : ℤ → ℂ) (t : ℝ) := ∑ x ∈ X, f x * mode x t

private lemma poly_cont (X : Finset ℤ) (f : ℤ → ℂ) : Continuous (poly X f) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (mode_cont i)

private lemma integral_poly (X Y : Finset ℤ) (f g : ℤ → ℂ) (m : ℝ → ℂ) (hm : Continuous m) :
    (∫ t in (0 : ℝ)..1, poly Y f t * conj (poly X g t) * m t) =
      ∑ x ∈ X, ∑ y ∈ Y, f y * conj (g x) * ∫ t in (0 : ℝ)..1, mode (-(x - y)) t * m t := by
  let F (x y : ℤ) (t : ℝ) := f y * conj (g x) * (mode (-(x - y)) t * m t)
  have hc (x y : ℤ) : Continuous (F x y) := continuous_const.mul ((mode_cont _).mul hm)
  have he (t : ℝ) : poly Y f t * conj (poly X g t) * m t =
      ∑ x ∈ X, ∑ y ∈ Y, F x y t := by
    unfold poly
    rw [map_sum, mul_sum, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [sum_mul, sum_mul]
    apply sum_congr rfl
    intro y _
    unfold F mode
    rw [show -(x - y) = y + -x by omega, fourier_add, fourier_neg, map_mul (starRingEnd ℂ)]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun x _ =>
    (continuous_finsetSum Y (fun y _ => hc x y)).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro x _
  rw [intervalIntegral.integral_finsetSum (fun y _ => (hc x y).intervalIntegrable _ _)]
  exact sum_congr rfl fun y _ => intervalIntegral.integral_const_mul _ _

private lemma bernoulli_mode (k : ℕ) (n : ℤ) :
    (∫ t in (0 : ℝ)..1, mode (-n) t * (bernoulliFun k t : ℂ)) = bernoulliFourierCoeff k n := by
  rw [bernoulliFourierCoeff, fourierCoeffOn_eq_integral]
  simp only [mode, fourier_coe_apply, sub_zero, div_one, one_smul, smul_eq_mul]

private lemma integral_mode {n : ℤ} (hn : n ≠ 0) :
    (∫ t in (0 : ℝ)..1, mode (-n) t * (1 : ℂ)) = 0 := by
  simpa only [bernoulliFun_zero, Complex.ofReal_one] using
    (bernoulli_mode 0 n).trans (bernoulli_zero_fourier_coeff hn)

private lemma mean_square (X : Finset ℤ) (f : ℤ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖poly X f t‖ ^ 2) = ∑ x ∈ X, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  have he := integral_poly X X f f (fun _ => 1) continuous_const
  simp only [mul_one, Complex.mul_conj'] at he
  simp only [Complex.ofReal_pow]
  rw [he]
  apply sum_congr rfl
  intro x hx
  rw [sum_eq_single_of_mem x hx (by
    intro y _ hne
    have ht := integral_mode (sub_ne_zero.mpr (Ne.symm hne))
    simp only [mul_one] at ht
    rw [ht, mul_zero])]
  simp only [sub_self, neg_zero, mode, fourier_zero, intervalIntegral.integral_const,
    sub_zero, one_smul, mul_one, Complex.mul_conj']

private def saw (t : ℝ) := -(2 * (Real.pi : ℂ) * Complex.I) * (bernoulliFun 1 t : ℂ)

private lemma saw_coeff (n : ℤ) :
    (∫ t in (0 : ℝ)..1, mode (-n) t * saw t) = 1 / (n : ℂ) := by
  unfold saw
  simp_rw [mul_left_comm (mode (-n) _) (-(2 * (Real.pi : ℂ) * Complex.I))]
  rw [intervalIntegral.integral_const_mul, bernoulli_mode, bernoulliFourierCoeff_eq (by decide)]
  rw [Nat.factorial_one, Nat.cast_one, pow_one, ← div_div, ← mul_div_assoc]
  have h : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [← mul_div_assoc, neg_mul_neg, mul_one, div_self h]

private lemma saw_norm (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : ‖saw t‖ ≤ 4 := by
  unfold saw
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs, bernoulliFun_one]
  have hb : |t - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  norm_num
  nlinarith [Real.pi_le_four, Real.pi_pos]

/-- The full discrete Hilbert transform from a finite integer input set `Y` to any finite
integer window `X` has squared ℓ² norm at most `16` times the input energy. Division by
zero in the sum omits the diagonal. -/
lemma hilbert_bound (X Y : Finset ℤ) (f : ℤ → ℂ) :
    ∑ x ∈ X, ‖∑ y ∈ Y, f y / ((x - y : ℤ) : ℂ)‖ ^ 2 ≤ 16 * ∑ y ∈ Y, ‖f y‖ ^ 2 := by
  let g (x : ℤ) := ∑ y ∈ Y, f y / ((x - y : ℤ) : ℂ)
  have hc : Continuous saw := by unfold saw; simp_rw [bernoulliFun_one]; fun_prop
  have hi := integral_poly X Y f g saw hc
  have he : (∫ t in (0 : ℝ)..1, poly Y f t * conj (poly X g t) * saw t) =
      ((∑ x ∈ X, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hi, Complex.ofReal_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    conv_rhs => lhs; unfold g
    rw [sum_mul]
    exact sum_congr rfl fun y _ => by rw [saw_coeff]; ring
  have h₁ : Continuous (fun t => 8 * ‖poly Y f t‖ ^ 2) :=
    continuous_const.mul ((poly_cont Y f).norm.pow 2)
  have h₂ : Continuous (fun t => (1 / 2 : ℝ) * ‖poly X g t‖ ^ 2) :=
    continuous_const.mul ((poly_cont X g).norm.pow 2)
  have ht : ‖∫ t in (0 : ℝ)..1, poly Y f t * conj (poly X g t) * saw t‖ ≤
      ∫ t in (0 : ℝ)..1, 8 * ‖poly Y f t‖ ^ 2 + 1 / 2 * ‖poly X g t‖ ^ 2 := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
      ((h₁.add h₂).intervalIntegrable _ _)
    exact Filter.Eventually.of_forall fun t ht => by
      rw [norm_mul, norm_mul, Complex.norm_conj]
      refine (mul_le_mul_of_nonneg_left (saw_norm t ht) (by positivity)).trans ?_
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (4 * ‖poly Y f t‖ - ‖poly X g t‖)]
  rw [he, Complex.norm_of_nonneg (by positivity), intervalIntegral.integral_add
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, mean_square, mean_square] at ht
  change ∑ x ∈ X, ‖g x‖ ^ 2 ≤ _
  linarith

/-! ### Translating the input

Average each demodulated input over `Q²` consecutive translates. Since the distinct
frequencies are separated by `1 / (4Q²)` on the circle, the large sieve bounds the energy
of the whole family, not just each projection separately.
-/

/-- A local Fourier coefficient, with a positive sign matching `row_sum`. -/
def localCoeff (Q : ℕ) (f : ℤ → ℂ) (v : ℚ) (z : ℤ) : ℂ :=
  (∑ t ∈ range (Q ^ 2), f (z + t) * wave v (z + t)) / ((Q ^ 2 : ℕ) : ℂ)

private lemma local_energy {Q : ℕ} (hQ : 0 < Q) (f : ℤ → ℂ) (z : ℤ) :
    ∑ v ∈ frequencies Q, ‖localCoeff Q f v z‖ ^ 2 ≤
      7 / (Q : ℝ) ^ 2 * ∑ t ∈ range (Q ^ 2), ‖f (z + t)‖ ^ 2 := by
  let V := frequencies Q
  let δ := 1 / (4 * (Q : ℝ) ^ 2)
  let x (v : V) := ((v : ℚ) : ℝ)
  have hgap (v w : V) (hvw : v ≠ w) : δ ≤ ‖((x v - x w : ℝ) : AddCircle (1 : ℝ))‖ := by
    rw [AddCircle.norm_eq, inv_one, one_mul, mul_one]
    exact frequency_gap hQ v.property w.property (fun h => hvw (Subtype.ext h)) _
  let F (v : V) (t : ℕ) := f (z + t) * phase (t * x v)
  have hs := MathlibExt.NumberTheory.PrimeCounting.weightedLargeSieve (Q ^ 2) x (fun _ => δ)
    (fun t => f (z + t)) (fun _ => by unfold δ; positivity) hgap
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hd : ((Q ^ 2 : ℕ) : ℝ) + 3 / (2 * δ) = 7 * (Q : ℝ) ^ 2 := by
    unfold δ; push_cast; field_simp; ring
  change ∑ v : V, (((Q ^ 2 : ℕ) : ℝ) + 3 / (2 * δ))⁻¹ * ‖∑ t ∈ range (Q ^ 2), F v t‖ ^ 2 ≤ _ at hs
  rw [hd, ← mul_sum, inv_mul_le_iff₀ (by positivity)] at hs
  have he (v : V) : ‖localCoeff Q f v z‖ ^ 2 =
      ‖∑ t ∈ range (Q ^ 2), F v t‖ ^ 2 / ((Q : ℝ) ^ 2) ^ 2 := by
    have h (t : ℕ) : f (z + t) * wave v (z + t) = wave v z * F v t := by
      unfold wave F x
      rw [Int.cast_add, Int.cast_natCast, mul_add, AddChar.map_add_eq_mul]
      ring_nf
    unfold localCoeff
    simp_rw [h]
    rw [← mul_sum, norm_div, norm_mul, Complex.norm_natCast, Nat.cast_pow, div_pow]
    unfold wave; rw [norm_phase, one_mul]
  rw [← sum_coe_sort (frequencies Q) (fun v => ‖localCoeff Q f v z‖ ^ 2)]
  simp_rw [he]
  rw [← sum_div, div_le_iff₀ (by positivity)]
  refine hs.trans_eq ?_
  field_simp

/-- For `Q > 0` and finitely supported `f`, the squared ℓ² norm of `localCoeff Q f` over
`frequencies Q` and any finite integer window is at most seven times the input energy. -/
lemma coefficients_energy {Q : ℕ} (hQ : 0 < Q) (f : ℤ →₀ ℂ) (Y : Finset ℤ) :
    ∑ v ∈ frequencies Q, ∑ z ∈ Y, ‖localCoeff Q f v z‖ ^ 2 ≤
      7 * ∑ z ∈ f.support, ‖f z‖ ^ 2 := by
  let A := ∑ z ∈ f.support, ‖f z‖ ^ 2
  have ht (t : ℕ) : ∑ z ∈ Y, ‖f (z + t)‖ ^ 2 ≤ A := by
    let S := Y.image (fun z => z + (t : ℤ))
    have h : ∑ z ∈ S, ‖f z‖ ^ 2 = ∑ z ∈ Y, ‖f (z + t)‖ ^ 2 :=
      sum_image (by intro i _ j _ hij; dsimp at hij; omega)
    rw [← h]
    have he : A = ∑ z ∈ f.support ∪ S, ‖f z‖ ^ 2 :=
      sum_subset subset_union_left fun z _ hz => by rw [Finsupp.notMem_support_iff.mp hz]; simp
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg subset_union_right fun _ _ _ => by positivity
  rw [sum_comm]
  refine (sum_le_sum fun z _ => local_energy hQ f z).trans ?_
  rw [← mul_sum, sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ A (fun t _ => ht t))
    (by positivity)).trans_eq ?_
  rw [card_range, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-! ### Averages of rationally selected rows

The matrix has columns indexed by a frequency and an input site. The selector can vary
with the output, and the kernel may include a phase depending on both sites.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

private def traceMatrix (Q : ℕ) (X Y : Finset ℤ) (r : ℤ → ℚ) (K : ℤ → ℤ → ℂ) :
    Matrix X (↥(frequencies Q) × ↥Y) ℂ :=
  Matrix.of fun x p => row (r x) x p.1 * K x p.2

private lemma trace_gram (Q : ℕ) (X Y : Finset ℤ) (r : ℤ → ℚ) (K : ℤ → ℤ → ℂ)
    (i j : X) :
    (traceMatrix Q X Y r K * (traceMatrix Q X Y r K)ᴴ) i j =
      rowGram Q (r i) (r j) i j * ∑ z : Y, K i z * conj (K j z) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, rowGram,
    ← sum_coe_sort (frequencies Q) (fun v => row (r i) i v * conj (row (r j) j v)),
    sum_mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun z _ => ?_
  simp only [traceMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
    map_mul (starRingEnd ℂ)]
  ring

private lemma cross_bound (X Y : Finset ℤ) (R : ℤ → ℕ) (K : ℤ → ℤ → ℂ)
    (hk : ∀ i : X, ∀ z : Y, ‖K i z‖ ≤ average X Y R i z)
    (i j : X) (hij : R j ≤ R i) :
    ‖∑ z : Y, K i z * conj (K j z)‖ ≤ 4 * average X X (fun x => 2 * R x) i j := by
  let B := average X X (fun x => 2 * R x) i j
  have hb : 0 ≤ B := average_nonneg _ _ _ _ _
  calc
    _ ≤ ∑ z : Y, 2 * B * |average X Y R j z| := by
      apply norm_sum_le_of_le
      intro z _
      rw [norm_mul, Complex.norm_conj, abs_of_nonneg (average_nonneg _ _ _ _ _)]
      refine (mul_le_mul (hk i z) (hk j z) (norm_nonneg _) (average_nonneg _ _ _ _ _)).trans ?_
      by_cases hy : ((j : ℤ) - z).natAbs ≤ R j
      · apply mul_le_mul_of_nonneg_right _ (average_nonneg _ _ _ _ _)
        by_cases hx : ((i : ℤ) - z).natAbs ≤ R i
        · have hd : ((i : ℤ) - j).natAbs ≤ 2 * R i := by omega
          simp only [B, average, Matrix.of_apply, ite_eq_left hx, ite_eq_left hd]
          push_cast; field_simp; linarith
        · rw [average, Matrix.of_apply, ite_eq_right hx]
          positivity
      · simp [average, hy]
    _ ≤ 2 * B * 2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (average_row X Y R j) (by positivity)
    _ = _ := by unfold B; ring

private lemma trace_norm {Q : ℕ} (hQ : 0 < Q) {W : ℝ} (hw : 1 ≤ W) (hw' : W ^ 8 ≤ Q)
    (X Y : Finset ℤ) (r : ℤ → ℚ) (R : ℤ → ℕ) (K : ℤ → ℤ → ℂ)
    (hr : ∀ x ∈ X, InBand Q (r x)) (hR : ∀ x ∈ X, Q ≤ R x)
    (hk : ∀ i : X, ∀ z : Y, ‖K i z‖ ≤ average X Y R i z) :
    ‖traceMatrix Q X Y r K‖ ≤ 24 / W ^ (1 / 4 : ℝ) := by
  let S := fun x => 2 * R x
  let B : Matrix X X ℝ := Matrix.of fun i j =>
    ‖rowGram Q (r i) (r j) i j‖ * (4 * average X X S i j)
  have hW : 0 < W := by linarith
  have hn (i j : X) : 0 ≤ B i j :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (average_nonneg _ _ _ _ _))
  have hb : ‖B‖ ^ 2 ≤ 40 * 12 * (108 / W) := by
    apply small_mass X X S B (by norm_num) (by positivity)
    · intro i
      simp_rw [abs_of_nonneg (hn i _)]
      let T := X.filter (fun y => ((i : ℤ) - y).natAbs ≤ S i)
      have ht := rational_rows hQ (show Q ≤ S i by unfold S; have := hR i i.property; omega)
        hw hw' i (r i) (hr i i.property) r T (fun _ hy => (mem_filter.mp hy).2)
        (fun y hy => hr y (mem_filter.mp hy).1)
      have he : ∑ j, B i j = (∑ y ∈ T, ‖rowGram Q (r i) (r y) i y‖) * (4 / (S i + 1 : ℝ)) := by
        unfold T
        rw [sum_mul, sum_filter, ← sum_coe_sort X]
        apply sum_congr rfl
        intro j _
        simp only [B, average, Matrix.of_apply]
        split <;> ring
      rw [he]
      refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
      field_simp; linarith
    · intro i j
      rw [abs_of_nonneg (hn i j)]
      have h := rowGram_le (hr i i.property) (hr j j.property) i j
      exact (mul_le_mul_of_nonneg_right h (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (average_nonneg X X S i j))).trans_eq (by ring)
  have hg : ‖traceMatrix Q X Y r K‖ ^ 2 ≤ 2 * ‖B‖ := by
    apply norm_sq_of_gram (traceMatrix Q X Y r K) B (fun i : X => R i) hn
    intro i j hij
    rw [trace_gram, norm_mul]
    exact mul_le_mul_of_nonneg_left (cross_bound X Y R K hk i j hij) (norm_nonneg _)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [div_pow, ← Real.rpow_mul_natCast hW.le]
  norm_num
  have ht := pow_le_pow_left₀ (sq_nonneg _) hg 2
  have hle : ‖traceMatrix Q X Y r K‖ ^ 4 ≤ 4 * (40 * 12 * (108 / W)) := by linarith
  exact hle.trans (by field_simp; norm_num)

/-- Apply a rationally selected Fourier row to each vector of coefficients. -/
def evaluate (Q : ℕ) (r : ℤ → ℚ) (F : ℚ → ℤ → ℂ) (x z : ℤ) : ℂ :=
  ∑ v ∈ frequencies Q, row (r x) x v * F v z

/-- Selected centered averages gain a power of the denominator even with a varying
rational, varying radius, and arbitrary phases in each averaging kernel. -/
private lemma selected_norm {Q : ℕ} (hQ : 0 < Q) {W : ℝ} (hw : 1 ≤ W) (hw' : W ^ 8 ≤ Q)
    (X Y : Finset ℤ) (r : ℤ → ℚ) (R : ℤ → ℕ) (K : ℤ → ℤ → ℂ)
    (hr : ∀ x ∈ X, InBand Q (r x)) (hR : ∀ x ∈ X, Q ≤ R x)
    (hk : ∀ i : X, ∀ z : Y, ‖K i z‖ ≤ average X Y R i z) (F : ℚ → ℤ → ℂ) :
    windowNorm X (fun x => ∑ z ∈ Y, K x z * evaluate Q r F x z) ≤
      24 / W ^ (1 / 4 : ℝ) * Real.sqrt (∑ v ∈ frequencies Q, ∑ z ∈ Y, ‖F v z‖ ^ 2) := by
  let A := traceMatrix Q X Y r K
  let g : EuclideanSpace ℂ (↥(frequencies Q) × ↥Y) := WithLp.toLp 2 fun p => F p.1 p.2
  have he (x : X) : ∑ z ∈ Y, K x z * evaluate Q r F x z = (A *ᵥ g.ofLp) x := by
    unfold evaluate
    simp_rw [mul_sum]
    rw [sum_comm, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      ← sum_coe_sort (frequencies Q)]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_coe_sort Y]
    refine sum_congr rfl fun z _ => ?_
    change K x z * (row (r x) x v * F v z) = row (r x) x v * K x z * F v z
    ring
  have hg : ‖g‖ = Real.sqrt (∑ v ∈ frequencies Q, ∑ z ∈ Y, ‖F v z‖ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg g), EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type]
    rw [← sum_coe_sort (frequencies Q)]
    simp_rw [← sum_coe_sort Y (fun z => ‖F _ z‖ ^ 2)]
    rfl
  rw [windowNorm_eq]
  simp_rw [he]
  rw [← hg]
  exact (A.l2_opNorm_mulVec g).trans (mul_le_mul_of_nonneg_right
    (trace_norm hQ hw hw' X Y r R K hr hR hk) (norm_nonneg _))

/-! ### Averages with quadratically decaying tails -/

/-- An envelope for the kernels in the comparison with the full Hilbert transform. -/
def profile (R : ℕ) (k : ℤ) : ℝ :=
  if k.natAbs ≤ 2 * R then 1 / (R : ℝ) else R / (k : ℝ) ^ 2

private def box (R : ℕ) (k : ℤ) : ℝ :=
  if k.natAbs ≤ R then 1 / (R + 1 : ℝ) else 0

private lemma profile_step {R : ℕ} (hr : 0 < R) (k : ℤ) :
    profile R k ≤ 3 * box (2 * R) k + 1 / 2 * profile (2 * R) k := by
  have h₁ : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have h₂ : 0 < (R : ℝ) := by positivity
  unfold profile box
  by_cases h : k.natAbs ≤ 2 * R
  · rw [ite_eq_left h, ite_eq_left h]
    refine le_add_of_le_of_nonneg ?_ (by split <;> positivity)
    push_cast; field_simp; linarith
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_add]
    have hk : 2 * (R : ℝ) < |(k : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast lt_of_not_ge h
    split
    · have hp : 0 < (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ)]
      push_cast
      rw [← mul_div_assoc, div_le_div_iff₀ hp (by positivity)]
      nlinarith [sq_abs (k : ℝ)]
    · push_cast; exact le_of_eq (by ring)

private lemma choose_average (Y : Finset ℤ) (x : ℤ) (b : ℤ → ℂ) (n R : ℕ) (hr : 0 < R)
    (hn : ∀ z ∈ Y, (x - z).natAbs ≤ R + n) :
    ∃ S : ℕ, R ≤ S ∧ (∑ z ∈ Y, profile R (x - z) * ‖b z‖) ≤
      6 * ∑ z ∈ Y, box S (x - z) * ‖b z‖ := by
  induction n generalizing R with
  | zero =>
    refine ⟨2 * R, by omega, ?_⟩
    rw [mul_sum]
    apply sum_le_sum
    intro z hz
    have ht := hn z hz
    rw [profile, box, ite_eq_left (by omega : (x - z).natAbs ≤ 2 * R),
      ite_eq_left (by omega : (x - z).natAbs ≤ 2 * R), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    push_cast; field_simp; linarith [show (1 : ℝ) ≤ R by exact_mod_cast hr]
  | succ n ih =>
    obtain ⟨S, hs, he⟩ := ih (2 * R) (by omega) (fun z hz => by have := hn z hz; omega)
    let M (k : ℕ) := ∑ z ∈ Y, box k (x - z) * ‖b z‖
    have h : ∑ z ∈ Y, profile R (x - z) * ‖b z‖ ≤ 3 * M (2 * R) +
        1 / 2 * ∑ z ∈ Y, profile (2 * R) (x - z) * ‖b z‖ := by
      unfold M
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro z _
      rw [← mul_assoc, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (profile_step hr _) (norm_nonneg _)
    change _ ≤ 6 * M S at he
    rcases le_total (M (2 * R)) (M S) with ht | ht
    · exact ⟨S, by omega, show _ ≤ 6 * M S by linarith⟩
    · exact ⟨2 * R, by omega, show _ ≤ 6 * M (2 * R) by linarith⟩

private def align (z : ℂ) := conj z / (‖z‖ : ℂ)

private lemma align_mul (z : ℂ) : align z * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [h]
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  rw [align, div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hn]

private lemma align_norm (z : ℂ) : ‖align z‖ ≤ 1 := by
  rw [align, norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg _)]
  by_cases h : z = 0
  · simp [h]
  · rw [div_self (norm_ne_zero_iff.mpr h)]

private lemma profile_linearize (X Y : Finset ℤ) (R : ℤ → ℕ) (b : ℤ → ℤ → ℂ)
    (g : ℤ → ℂ) (c : ℝ) (hc : 0 ≤ c) (hR : ∀ x ∈ X, 0 < R x)
    (hg : ∀ x ∈ X, ‖g x‖ ≤ c * ∑ z ∈ Y, profile (R x) (x - z) * ‖b x z‖) :
    ∃ (S : ℤ → ℕ) (K : ℤ → ℤ → ℂ), (∀ x ∈ X, R x ≤ S x) ∧
      (∀ i : X, ∀ j : Y, ‖K i j‖ ≤ average X Y S i j) ∧
      windowNorm X g ≤ 6 * c * windowNorm X (fun x => ∑ z ∈ Y, K x z * b x z) := by
  have hex (x : ℤ) (hx : x ∈ X) := choose_average Y x (b x)
    (Y.sup fun z => (x - z).natAbs) (R x) (hR x hx)
    (fun z hz => (le_sup (f := fun z => (x - z).natAbs) hz).trans (Nat.le_add_left _ _))
  choose! S hS hbox using hex
  let K (x z : ℤ) := (box (S x) (x - z) : ℂ) * align (b x z)
  have hpos (x z : ℤ) : 0 ≤ box (S x) (x - z) := by unfold box; split <;> positivity
  refine ⟨S, K, hS, ?_, ?_⟩
  · intro i j
    unfold K
    rw [norm_mul, Complex.norm_of_nonneg (hpos _ _)]
    exact mul_le_of_le_one_right (hpos _ _) (align_norm _)
  · have h (x : ℤ) (hx : x ∈ X) : ‖g x‖ ≤ 6 * c * ‖∑ z ∈ Y, K x z * b x z‖ := by
      have he : (∑ z ∈ Y, K x z * b x z) =
          ((∑ z ∈ Y, box (S x) (x - z) * ‖b x z‖ : ℝ) : ℂ) := by
        simp only [K, mul_assoc, align_mul, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [he, Complex.norm_of_nonneg (sum_nonneg fun z _ => mul_nonneg (hpos _ _) (norm_nonneg _)),
        mul_comm 6 c, mul_assoc]
      exact (hg x hx).trans (mul_le_mul_of_nonneg_left (hbox x hx) hc)
    unfold windowNorm
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity), mul_sum]
    exact sum_le_sum fun x hx => by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2

/-- Let `Q > 0`, `W ≥ 1`, `W⁸ ≤ Q`, and `c ≥ 0`. At each `x` in a finite window `X`,
choose a rational with reduced denominator in `[Q, 2Q)` and radius `R x ≥ Q`. If `‖g x‖` is at
most `c` times the sum over a finite set `Y` of the absolute row evaluations weighted by
`profile (R x)`, the ℓ² norm on `X` is at most `144 c / W^(1/4)` times the ℓ² norm of `F`
on `frequencies Q × Y`. -/
lemma selected_profile {Q : ℕ} (hQ : 0 < Q) {W : ℝ} (hw : 1 ≤ W) (hw' : W ^ 8 ≤ Q)
    (X Y : Finset ℤ) (r : ℤ → ℚ) (R : ℤ → ℕ) (F : ℚ → ℤ → ℂ) (g : ℤ → ℂ)
    (hr : ∀ x ∈ X, InBand Q (r x)) (hR : ∀ x ∈ X, Q ≤ R x) {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ x ∈ X, ‖g x‖ ≤ c * ∑ z ∈ Y, profile (R x) (x - z) * ‖evaluate Q r F x z‖) :
    windowNorm X g ≤ 6 * c * (24 / W ^ (1 / 4 : ℝ) *
      Real.sqrt (∑ v ∈ frequencies Q, ∑ z ∈ Y, ‖F v z‖ ^ 2)) := by
  obtain ⟨S, K, hs, hk, he⟩ := profile_linearize X Y R _ _ _ hc
    (fun x hx => hQ.trans_le (hR x hx)) hg
  exact he.trans (mul_le_mul_of_nonneg_left (selected_norm hQ hw hw' X Y r S K hr
    (fun x hx => (hR x hx).trans (hs x hx)) hk F) (by positivity))

/-- On finite integer windows `X, Y`, let `c ≥ 0` and `R x > 0` for `x ∈ X`. If `‖g x‖` is
at most `c` times the sum of `‖f z‖` over `z ∈ Y` weighted by `profile (R x) (x - z)`, then
`windowNorm X g ≤ 60 c * windowNorm Y f`. -/
lemma scalar_profile (X Y : Finset ℤ) (R : ℤ → ℕ) (f g : ℤ → ℂ)
    (hR : ∀ x ∈ X, 0 < R x) {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ x ∈ X, ‖g x‖ ≤ c * ∑ z ∈ Y, profile (R x) (x - z) * ‖f z‖) :
    windowNorm X g ≤ 60 * c * windowNorm Y f := by
  obtain ⟨S, K, _, hk, he⟩ := profile_linearize X Y R (fun _ => f) g c hc hR hg
  have h := norm_le_average X Y S (Matrix.of fun (i : X) (j : Y) => K i j)
    (by norm_num : (0 : ℝ) ≤ 1) (fun i j => (hk i j).trans_eq (one_mul _).symm)
  refine he.trans ((mul_le_mul_of_nonneg_left ((windowNorm_mul X Y K f).trans
    (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))) (by positivity)).trans_eq ?_)
  ring

end

end MathlibExt.Analysis.DiscreteQuadratic
