/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
import MathlibExt.NumberTheory.PrimeCounting.WeightedLargeSieve
import Mathlib.Tactic

/-!
# The additive large sieve over Farey fractions

The additive large sieve at the Farey fractions `b / q` with `q ≤ Q`, deduced from the weighted
large sieve, both for sums over `n < N` and over an interval `M < n ≤ M + N`.

## References

* [H. Davenport, *Multiplicative Number Theory* (Chapter 27)][davenport1980multiplicative]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeCounting

/-- **Spacing of fractions on the circle.** Let $r, s \ge 1$ and $z \ge s$ be natural numbers and
let $a < r$ and $b < s$ be natural numbers with $a/r \ne b/s$, that is $as \ne br$. Then the
distance from $a/r - b/s$ to the nearest integer is at least $1/(rz)$.

Source: derived here. -/
theorem one_div_mul_le_norm_div_sub_div (a b r s z : ℕ) (hr : 0 < r) (hs : 0 < s)
    (har : a < r) (hbs : b < s) (hsz : s ≤ z)
    (hne : a * s ≠ b * r) :
    1 / ((r : ℝ) * z) ≤
      ‖((((a : ℝ) / r - (b : ℝ) / s) : ℝ) : AddCircle (1 : ℝ))‖ := by
  let d : ℝ := (a : ℝ) / r - (b : ℝ) / s
  let k : ℤ := round d
  let m : ℤ := (a : ℤ) * s - (b : ℤ) * r - k * (r * s)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have ha0 : (0 : ℝ) ≤ a := by positivity
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hadiv : 0 ≤ (a : ℝ) / r ∧ (a : ℝ) / r < 1 := by
    constructor
    · positivity
    · rw [div_lt_one hrR]
      exact_mod_cast har
  have hbdiv : 0 ≤ (b : ℝ) / s ∧ (b : ℝ) / s < 1 := by
    constructor
    · positivity
    · rw [div_lt_one hsR]
      exact_mod_cast hbs
  have hd : -1 < d ∧ d < 1 := by
    simp only [d]
    constructor <;> linarith [hadiv.1, hadiv.2, hbdiv.1, hbdiv.2]
  have hm0 : m ≠ 0 := by
    intro hm
    have hmR : ((m : ℤ) : ℝ) = 0 := by rw [hm]; norm_num
    have hdk : d = (k : ℝ) := by
      simp only [m] at hmR
      push_cast at hmR
      simp only [d]
      field_simp at hmR ⊢
      nlinarith
    have hkLower : (-1 : ℤ) < k := by
      exact_mod_cast (hd.1.trans_eq hdk)
    have hkUpper : k < (1 : ℤ) := by
      exact_mod_cast (hdk.symm.trans_lt hd.2)
    have hk0 : k = 0 := by omega
    have hd0 : d = 0 := by rw [hdk, hk0]; norm_num
    have hcrossR : (a : ℝ) * s = (b : ℝ) * r := by
      simp only [d] at hd0
      field_simp at hd0
      linarith
    apply hne
    exact_mod_cast hcrossR
  have hmOne : (1 : ℝ) ≤ |(m : ℝ)| := by
    exact_mod_cast Int.one_le_abs hm0
  have hrepr : d - (k : ℝ) = (m : ℝ) / ((r : ℝ) * s) := by
    simp only [d, m]
    push_cast
    field_simp
  rw [show (((a : ℝ) / r - (b : ℝ) / s) : ℝ) = d by rfl]
  rw [AddCircle.norm_eq]
  simp only [inv_one, one_mul]
  have hk : round d = k := by rfl
  rw [hk]
  simp only [mul_one]
  rw [hrepr, abs_div, abs_of_pos (mul_pos hrR hsR)]
  calc
    1 / ((r : ℝ) * z) ≤ 1 / ((r : ℝ) * s) := by
      apply one_div_le_one_div_of_le (mul_pos hrR hsR)
      gcongr
    _ ≤ |(m : ℝ)| / ((r : ℝ) * s) := by
      exact div_le_div_of_nonneg_right hmOne (mul_pos hrR hsR).le

namespace BombieriVinogradov

/-- The Farey fractions `b / q` with `1 ≤ q ≤ Q`, `0 ≤ b < q` and `gcd(b, q) = 1`, as pairs
`⟨q, b⟩`. -/
private def fareySet (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 Q).sigma fun q => (Finset.range q).filter fun b => Nat.Coprime b q

/-- **Additive large sieve over Farey fractions.** For natural numbers `Q`, `N` and complex
numbers `a n`,
$$\sum_{q \le Q} \sum_{\substack{0 \le b < q \\ (b, q) = 1}}
\Bigl|\sum_{n < N} a_n e(nb/q)\Bigr|^2 \le \Bigl(N + \frac{3Q^2}{2}\Bigr) \sum_{n < N} |a_n|^2,$$
where `e(x) = exp(2πix)`. The Farey fractions `b / q` with `q ≤ Q` are `1 / (qQ)`-separated, so
the proof applies the weighted large sieve.

Source: [H. Davenport, *Multiplicative Number Theory*
(Chapter 27)][davenport1980multiplicative]; the constant $N + 3Q^2/2$ is derived here. -/
theorem fareyLargeSieve (Q N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
      ‖∑ n ∈ Finset.range N, a n *
          Complex.exp (((2 * Real.pi * (n * ((b : ℝ) / q)) : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      ((N : ℝ) + 3 * (Q : ℝ) ^ 2 / 2) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
    positivity
  let T := fareySet Q
  let x : T → ℝ := fun p => (p.1.2 : ℝ) / p.1.1
  let δ : T → ℝ := fun p => 1 / ((p.1.1 : ℝ) * Q)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hmem : ∀ p : T, 1 ≤ p.1.1 ∧ p.1.1 ≤ Q ∧ p.1.2 < p.1.1 ∧ Nat.Coprime p.1.2 p.1.1 := by
    intro p
    have := p.2
    simp only [T, fareySet, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_range] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
  have hδ : ∀ p, 0 < δ p := by
    intro p
    have h1 : (1 : ℝ) ≤ p.1.1 := by exact_mod_cast (hmem p).1
    have : (0 : ℝ) < (p.1.1 : ℝ) * Q := by positivity
    exact one_div_pos.mpr this
  have hsep : ∀ p p', p ≠ p' → δ p ≤ ‖((x p - x p' : ℝ) : AddCircle (1 : ℝ))‖ := by
    intro p p' hne
    obtain ⟨h1, h2, h3, h4⟩ := hmem p
    obtain ⟨h1', h2', h3', h4'⟩ := hmem p'
    apply one_div_mul_le_norm_div_sub_div p.1.2 p'.1.2 p.1.1 p'.1.1 Q (by omega) (by omega) h3 h3'
      h2'
    intro hcross
    apply hne
    have hrDivS : p.1.1 ∣ p'.1.1 := by
      apply h4.symm.dvd_of_dvd_mul_left
      exact ⟨p'.1.2, hcross.trans (mul_comm _ _)⟩
    have hsDivR : p'.1.1 ∣ p.1.1 := by
      apply h4'.symm.dvd_of_dvd_mul_left
      exact ⟨p.1.2, hcross.symm.trans (mul_comm _ _)⟩
    have hrs : p.1.1 = p'.1.1 := Nat.dvd_antisymm hrDivS hsDivR
    have hab : p.1.2 = p'.1.2 := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < p.1.1 by omega)
      simpa only [hrs] using hcross
    exact Subtype.ext (Sigma.ext hrs (heq_of_eq hab))
  have hweight : ∀ p : T, ((N : ℝ) + 3 * (Q : ℝ) ^ 2 / 2)⁻¹ ≤ ((N : ℝ) + 3 / (2 * δ p))⁻¹ := by
    intro p
    obtain ⟨h1, h2, -, -⟩ := hmem p
    have hq1 : (1 : ℝ) ≤ p.1.1 := by exact_mod_cast h1
    have hqQ : (p.1.1 : ℝ) ≤ Q := by exact_mod_cast h2
    have heq : 3 / (2 * δ p) = 3 * (p.1.1 : ℝ) * Q / 2 := by
      simp only [δ]
      field_simp
    rw [heq]
    apply inv_anti₀ (by positivity)
    nlinarith
  have hC : (0 : ℝ) < N + 3 * (Q : ℝ) ^ 2 / 2 := by positivity
  have h := weightedLargeSieve N x δ a hδ hsep
  have h2 : ((N : ℝ) + 3 * (Q : ℝ) ^ 2 / 2)⁻¹ * ∑ p : T,
      ‖∑ n ∈ Finset.range N, a n *
          Complex.exp (((2 * Real.pi * (n * x p) : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
        ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) h
    exact mul_le_mul_of_nonneg_right (hweight p) (sq_nonneg _)
  rw [inv_mul_le_iff₀ hC] at h2
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun p => ‖∑ n ∈ Finset.range N, a n *
      Complex.exp (((2 * Real.pi * (n * ((p.2 : ℝ) / p.1)) : ℝ) : ℂ) * Complex.I)‖ ^ 2
  have hconv : ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
      ‖∑ n ∈ Finset.range N, a n *
          Complex.exp (((2 * Real.pi * (n * ((b : ℝ) / q)) : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      ∑ p : T, g p := by
    rw [Finset.sum_coe_sort T g]
    simp only [T, fareySet, Finset.sum_sigma, g]
  rw [hconv]
  exact h2

/-- Reindexing a sum over `(M, M + N]` as a sum over `k < N` with `n = M + 1 + k`. -/
private theorem sum_Ioc_eq_sum_range {β : Type*} [AddCommMonoid β] (M N : ℕ) (f : ℕ → β) :
    ∑ n ∈ Finset.Ioc M (M + N), f n = ∑ k ∈ Finset.range N, f (M + 1 + k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_range_succ]
    congr 2
    omega

/-- **Additive large sieve over Farey fractions on an interval.** For natural numbers `Q`, `M`,
`N` and complex numbers `a n`,
$$\sum_{q \le Q} \sum_{\substack{0 \le b < q \\ (b, q) = 1}}
\Bigl|\sum_{M < n \le M + N} a_n e(nb/q)\Bigr|^2 \le \Bigl(N + \frac{3Q^2}{2}\Bigr)
\sum_{M < n \le M + N} |a_n|^2.$$

Source: [H. Davenport, *Multiplicative Number Theory*
(Chapter 27)][davenport1980multiplicative]; the constant $N + 3Q^2/2$ is derived here. -/
theorem fareyLargeSieve_Ioc (Q M N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
      ‖∑ n ∈ Finset.Ioc M (M + N), a n *
          Complex.exp (((2 * Real.pi * (n * ((b : ℝ) / q)) : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      ((N : ℝ) + 3 * (Q : ℝ) ^ 2 / 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  have h := fareyLargeSieve Q N (fun k => a (M + 1 + k))
  have hshift : ∀ x : ℝ,
      ‖∑ n ∈ Finset.Ioc M (M + N), a n *
          Complex.exp (((2 * Real.pi * (n * x) : ℝ) : ℂ) * Complex.I)‖ =
        ‖∑ k ∈ Finset.range N, a (M + 1 + k) *
          Complex.exp (((2 * Real.pi * (k * x) : ℝ) : ℂ) * Complex.I)‖ := by
    intro x
    rw [sum_Ioc_eq_sum_range]
    have : ∑ k ∈ Finset.range N, a (M + 1 + k) *
          Complex.exp (((2 * Real.pi * (((M + 1 + k : ℕ) : ℝ) * x) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * (((M + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ) * Complex.I) *
          ∑ k ∈ Finset.range N, a (M + 1 + k) *
            Complex.exp (((2 * Real.pi * (k * x) : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [hshift]
  rw [sum_Ioc_eq_sum_range M N (fun n => ‖a n‖ ^ 2)]
  exact h

end BombieriVinogradov

end MathlibExt.NumberTheory.PrimeCounting
