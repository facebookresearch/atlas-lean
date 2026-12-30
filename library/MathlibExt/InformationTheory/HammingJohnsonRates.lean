/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.JohnsonBound
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import MathlibExt.Combinatorics.Coding.JohnsonRadiusComparisons
import MathlibExt.Combinatorics.Coding.ListDecodingCapacity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Hamming and Johnson rates of binary codes

Fix a relative distance `δ`. If every Hamming ball of relative radius `ρ` holds only polynomially
many words of a binary code of large length, then the rate of the code is at most about
`1 - H(ρ)`, where `H` is the binary entropy in bits. A code of relative distance `δ` has this
property for `ρ < δ / 2`, by unique decoding, and for `ρ` below the Johnson radius
`J(δ) = (1 - √(1 - 2δ)) / 2`, by the Johnson bound. The best bound over each range of radii is
its value at the endpoint: the Hamming rate `1 - H(δ / 2)` and the Johnson rate `1 - H(J(δ))`.

The main theorem bounds the rate of a family of binary codes by the smaller of the two rates. For
the proof, take a radius `ρ < J(δ)`. A code of rate above `1 - H(ρ)` has a Hamming ball of relative
radius `ρ` with exponentially many codewords, by averaging over the centre, and the Johnson bound
rules this out. Then let `ρ` tend to `J(δ)`.

## References

* V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
  Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
  version of August 26, 2025, Definitions 1.8.1 and 3.3.1, Proposition 4.1.1, Theorem 7.3.1,
  Lemma 7.3.2, Theorem 7.4.1, Theorem 8.1.1 and Lemma 8.1.2.
-/

@[expose] public section

namespace InformationTheory

open Filter Set
open scoped Topology
open MathlibExt.Combinatorics.Coding.JohnsonBound
open MathlibExt.Combinatorics.Coding.ListDecodingCapacity (exists_many_in_ball)

/-! ### Binary entropy in bits -/

/-- **Binary entropy in bits.** For a real number $p$,
$$H(p)=-p\log_2p-(1-p)\log_2(1-p),\qquad 0\log_20=0.$$
For $0\le p\le1$ this is the entropy in bits of a random bit that equals $1$ with probability $p$.
It is `Real.binEntropy`, which is in nats, divided by $\ln 2$. Outside $[0,1]$ the formula reads
$\log_2x$ as $\log_2|x|$ and has no meaning as an entropy.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3, Definition 3.3.1 with $q=2$, p. 61. -/
noncomputable def binaryEntropyBits (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

theorem binaryEntropyBits_eq_logb (p : ℝ) :
    binaryEntropyBits p = -(p * Real.logb 2 p) - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binaryEntropyBits, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog, Real.logb]
  ring

@[simp] theorem binaryEntropyBits_zero : binaryEntropyBits 0 = 0 := by simp [binaryEntropyBits]

@[simp] theorem binaryEntropyBits_two_inv : binaryEntropyBits 2⁻¹ = 1 := by
  rw [binaryEntropyBits, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne']

theorem binaryEntropyBits_le_one (p : ℝ) : binaryEntropyBits p ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).mpr Real.binEntropy_le_log_two

@[fun_prop] theorem continuous_binaryEntropyBits : Continuous binaryEntropyBits :=
  Real.binEntropy_continuous.div_const _

theorem strictMonoOn_binaryEntropyBits : StrictMonoOn binaryEntropyBits (Icc 0 2⁻¹) :=
  fun _ hx _ hy hxy ↦
    div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn hx hy hxy) (Real.log_pos one_lt_two)

/-! ### The two rates -/

/-- **Hamming rate bound.** For a real number $\delta$, the number $1-H(\delta/2)$, where $H$ is the
binary entropy in bits. For a relative distance $0\le\delta\le1$, this is the asymptotic Hamming
bound on the rate of binary codes of relative distance $\delta$, and it is the least of the numbers
$1-H(\rho)$ over the radii $0\le\rho\le\delta/2$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.1, Proposition 4.1.1 with $q=2$, p. 74. The description as a least
value is derived here. -/
noncomputable def hammingRateBound (δ : ℝ) : ℝ := 1 - binaryEntropyBits (δ / 2)

/-- **Johnson rate bound.** For a real number $\delta$, the number $1-H(J(\delta))$, where $H$ is
the binary entropy in bits and $J(\delta)=\frac12\bigl(1-\sqrt{1-2\delta}\bigr)$ is the binary
Johnson radius, with the square root read as $0$ for $\delta>1/2$, so that $J(\delta)=1/2$ and the
number is $0$ there. For a relative distance $0\le\delta\le1/2$, this is the asymptotic
Elias–Bassalygo bound on the rate of binary codes of relative distance $\delta$, and it is the least
of the numbers $1-H(\rho)$ over the radii $0\le\rho\le J(\delta)$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, with $q=2$: §7.3, Theorem 7.3.1, p. 140, for the radius, and §8.1,
Theorem 8.1.1, p. 161, for the rate. The description as a least value is derived here. -/
noncomputable def johnsonRateBound (δ : ℝ) : ℝ := 1 - binaryEntropyBits (johnsonRadius 2 δ)

/-- **Minimum of the Hamming and Johnson rate bounds.** For a real number $\delta$, the smaller of
the Hamming rate $1-H(\delta/2)$ and the Johnson rate $1-H(J(\delta))$, where $H$ is the binary
entropy in bits and $J(\delta)=\frac12\bigl(1-\sqrt{1-2\delta}\bigr)$. For $0\le\delta\le1/2$, both
numbers bound the asymptotic rate of binary codes of relative distance $\delta$, so the smaller one
does. For every $\delta\ge0$ the smaller one is the Johnson rate, which is $0$ by convention for
$\delta>1/2$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, with $q=2$: §4.1, Proposition 4.1.1, p. 74, and §8.1, Theorem 8.1.1,
p. 161, for the two bounds. The minimum is taken here; the source remarks after Theorem 8.1.1 that
the second bound is the tighter one. -/
noncomputable def hammingJohnsonRateBound (δ : ℝ) : ℝ :=
  min (hammingRateBound δ) (johnsonRateBound δ)

private theorem johnsonRadius_two (δ : ℝ) : johnsonRadius 2 δ = (1 - √(1 - 2 * δ)) / 2 := by
  have h : √(max 0 (1 - 2 * δ)) = √(1 - 2 * δ) := by
    rcases le_total 0 (1 - 2 * δ) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]
  rw [johnsonRadius]
  norm_num [h]
  ring

private theorem johnsonRadius_two_mem {δ : ℝ} (hδ : 0 ≤ δ) : johnsonRadius 2 δ ∈ Icc 0 2⁻¹ := by
  have h : √(1 - 2 * δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  rw [johnsonRadius_two]
  constructor <;> linarith [Real.sqrt_nonneg (1 - 2 * δ)]

theorem johnsonRateBound_eq (δ : ℝ) :
    johnsonRateBound δ = 1 - binaryEntropyBits ((1 - √(1 - 2 * δ)) / 2) := by
  rw [johnsonRateBound, johnsonRadius_two]

private theorem isLeast_one_sub_binaryEntropyBits {r : ℝ} (hr : r ∈ Icc 0 2⁻¹) :
    IsLeast ((fun ρ ↦ 1 - binaryEntropyBits ρ) '' Icc 0 r) (1 - binaryEntropyBits r) :=
  AntitoneOn.map_isGreatest
    (fun _ hρ _ hσ h ↦ sub_le_sub_left (strictMonoOn_binaryEntropyBits.monotoneOn
      ⟨hρ.1, hρ.2.trans hr.2⟩ ⟨hσ.1, hσ.2.trans hr.2⟩ h) 1)
    (isGreatest_Icc hr.1)

/-- **Variational form of the Hamming rate.** For $0\le\delta\le1$, the Hamming rate
$1-H(\delta/2)$ is the least value of $1-H(\rho)$ over the radii $0\le\rho\le\delta/2$, where $H$ is
the binary entropy in bits.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.4, Theorem 7.4.1(ii), p. 143, for the rate $1-H(\rho)$ at one radius;
the least value is derived here. -/
theorem isLeast_hammingRateBound {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    IsLeast ((fun ρ ↦ 1 - binaryEntropyBits ρ) '' Icc 0 (δ / 2)) (hammingRateBound δ) :=
  isLeast_one_sub_binaryEntropyBits ⟨by linarith, by linarith⟩

/-- **Variational form of the Johnson rate.** For $\delta\ge0$, the Johnson rate $1-H(J(\delta))$ is
the least value of $1-H(\rho)$ over the radii $0\le\rho\le J(\delta)$, where $H$ is the binary
entropy in bits and $J(\delta)=\frac12\bigl(1-\sqrt{1-2\delta}\bigr)$ is the binary Johnson radius,
with the square root read as $0$ for $\delta>1/2$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.3, Theorem 7.3.1, p. 140, for the radius, and §7.4,
Theorem 7.4.1(ii), p. 143, for the rate $1-H(\rho)$ at one radius; the least value is derived
here. -/
theorem isLeast_johnsonRateBound {δ : ℝ} (hδ : 0 ≤ δ) :
    IsLeast ((fun ρ ↦ 1 - binaryEntropyBits ρ) '' Icc 0 (johnsonRadius 2 δ))
      (johnsonRateBound δ) :=
  isLeast_one_sub_binaryEntropyBits (johnsonRadius_two_mem hδ)

/-- **The Johnson rate is at most the Hamming rate.** For every $\delta\ge0$,
$1-H(J(\delta))\le1-H(\delta/2)$, where $H$ is the binary entropy in bits and
$J(\delta)=\frac12\bigl(1-\sqrt{1-2\delta}\bigr)$, with the square root read as $0$ for
$\delta>1/2$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.3, Lemma 7.3.2, p. 142, for $J(\delta)\ge\delta/2$, and §8.1, the
remark after Theorem 8.1.1, p. 161. The case $\delta>1/2$ is derived here. -/
theorem johnsonRateBound_le_hammingRateBound {δ : ℝ} (hδ : 0 ≤ δ) :
    johnsonRateBound δ ≤ hammingRateBound δ := by
  refine sub_le_sub_left ?_ 1
  rcases le_total δ 2⁻¹ with h | h
  · obtain ⟨h₁, h₂, -⟩ := radius_comparisons le_rfl hδ (by norm_num; linarith)
    exact strictMonoOn_binaryEntropyBits.monotoneOn ⟨by linarith, by linarith⟩
      (johnsonRadius_two_mem hδ) (h₂.trans h₁)
  · rw [johnsonRadius_two, Real.sqrt_eq_zero_of_nonpos (by linarith), sub_zero, one_div,
      binaryEntropyBits_two_inv]
    exact binaryEntropyBits_le_one _

theorem hammingJohnsonRateBound_eq_johnsonRateBound {δ : ℝ} (hδ : 0 ≤ δ) :
    hammingJohnsonRateBound δ = johnsonRateBound δ :=
  min_eq_right (johnsonRateBound_le_hammingRateBound hδ)

/-! ### The rate bound -/

-- The bound at one radius. If the rate exceeded `1 - H(ρ)`, some ball of relative radius `ρ` would
-- hold exponentially many codewords, but below the Johnson radius it holds at most `2 d n`.
private theorem rate_le_of_lt_johnsonRadius {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {n d : ℕ → ℕ} {R δ ρ : ℝ} (hn : Tendsto n atTop atTop)
    (C : ∀ i, Finset (Fin (n i) → α))
    (hC : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → d i ≤ hammingDist x y)
    (hR : Tendsto (fun i ↦ Real.logb 2 (C i).card / n i) atTop (𝓝 R))
    (hδ : Tendsto (fun i ↦ (d i : ℝ) / n i) atTop (𝓝 δ))
    (hρ : 0 < ρ) (hρδ : ρ < johnsonRadius 2 δ) : R ≤ 1 - binaryEntropyBits ρ := by
  by_contra! hlt
  obtain ⟨ε, hε, hεR⟩ : ∃ ε, 0 < ε ∧ 1 - binaryEntropyBits ρ + ε < R :=
    ⟨(R - (1 - binaryEntropyBits ρ)) / 2, by linarith, by linarith⟩
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hρ' : ρ < 1 - 1 / (Fintype.card α : ℝ) := by
    rw [johnsonRadius_two] at hρδ
    rw [hα, Nat.cast_two]
    linarith [Real.sqrt_nonneg (1 - 2 * δ)]
  obtain ⟨N, hN⟩ := exists_many_in_ball hα.ge hρ hρ' hε
  have hJ : ∀ᶠ i in atTop, ρ < johnsonRadius 2 (d i / n i) := by
    have : Continuous (johnsonRadius 2) := by unfold johnsonRadius; fun_prop
    exact ((this.tendsto δ).comp hδ).eventually_const_lt hρδ
  have hexp := ((isLittleO_pow_exp_pos_mul_atTop 2 (by positivity : 0 < ε * Real.log 2 / 2)
    ).const_mul_left (2 * (δ + 1))).bound one_pos
  obtain ⟨i, hRi, hJi, hdi, hexpi, hNi, hni⟩ := ((hR.eventually_const_lt hεR).and <| hJ.and <|
    (hδ.eventually_lt_const (lt_add_one δ)).and <|
    ((tendsto_natCast_atTop_atTop.comp hn).eventually hexp).and <|
    (hn.eventually_ge_atTop N).and (hn.eventually_gt_atTop 0)).exists
  have hn₀ : (0 : ℝ) < n i := by exact_mod_cast hni
  rw [lt_div_iff₀ hn₀] at hRi
  rw [div_lt_iff₀ hn₀] at hdi
  have hcard : (0 : ℝ) < (C i).card := by
    refine Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hRi.not_ge ?_)
    rw [h, Nat.cast_zero, Real.logb_zero]
    exact mul_nonneg (by linarith [binaryEntropyBits_le_one ρ]) hn₀.le
  obtain ⟨y, hy⟩ := hN _ hNi (C i) (by
    rw [hα, Real.qaryEntropy_two, Nat.cast_two, ← Real.le_log_iff_exp_le hcard]
    rw [Real.logb, lt_div_iff₀ hlog, binaryEntropyBits] at hRi
    refine hRi.le.trans' (le_of_eq ?_)
    field_simp)
  have hlist := isListDecodable_floor_of_lt_johnsonRadius (C i) hα.ge (hC i) hρ.le
    (by rwa [hα]) y
  simp_rw [Nat.le_floor_iff (mul_nonneg hρ.le hn₀.le)] at hlist
  rw [hα, Nat.cast_two, show ε * n i / 2 * Real.log 2 = ε * Real.log 2 / 2 * n i by ring] at hy
  have hsmall := hy.trans (Nat.cast_le.mpr hlist)
  rw [hα] at hsmall
  push_cast at hsmall
  have hbig : 2 * (δ + 1) * (n i : ℝ) ^ 2 ≤ Real.exp (ε * Real.log 2 / 2 * n i) := by
    simpa using (le_abs_self _).trans hexpi
  nlinarith

/-- **Hamming and Johnson bound on the rate of binary codes.** Let $C_0,C_1,\dots$ be codes over an
alphabet of two letters, of lengths $n_i\to\infty$, such that any two distinct words of $C_i$ differ
in at least $d_i$ positions. If the rates $\log_2|C_i|/n_i$ tend to $R$ and the relative distances
$d_i/n_i$ tend to $\delta$, then
$$R\le\min\bigl(1-H(\delta/2),\;1-H(J(\delta))\bigr),$$
where $H$ is the binary entropy in bits and $J(\delta)=\frac12\bigl(1-\sqrt{1-2\delta}\bigr)$ is the
binary Johnson radius, with the square root read as $0$ for $\delta>1/2$. An empty code counts as a
code of rate $0$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, with $q=2$: §4.1, Proposition 4.1.1, p. 74, and §8.1, Theorem 8.1.1,
pp. 161–163, for families of codes as in §1.8, Definition 1.8.1, p. 22. The form with lower bounds
$d_i$ on the distances, with lengths that merely tend to infinity, and the case $\delta>1/2$, are
derived here. -/
theorem rate_le_hammingJohnsonRateBound {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {n d : ℕ → ℕ} {R δ : ℝ} (hn : Tendsto n atTop atTop)
    (C : ∀ i, Finset (Fin (n i) → α))
    (hC : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → d i ≤ hammingDist x y)
    (hR : Tendsto (fun i ↦ Real.logb 2 (C i).card / n i) atTop (𝓝 R))
    (hδ : Tendsto (fun i ↦ (d i : ℝ) / n i) atTop (𝓝 δ)) :
    R ≤ hammingJohnsonRateBound δ := by
  have hδ₀ : 0 ≤ δ := ge_of_tendsto' hδ fun i ↦ by positivity
  rw [hammingJohnsonRateBound_eq_johnsonRateBound hδ₀, johnsonRateBound]
  rcases (johnsonRadius_two_mem hδ₀).1.eq_or_lt with h | h
  · rw [← h, binaryEntropyBits_zero, sub_zero]
    refine le_of_tendsto' hR fun i ↦ div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    rcases (C i).card.eq_zero_or_pos with h₀ | h₀
    · simp [h₀]
    · have : ((C i).card : ℝ) ≤ 2 ^ n i := by
        exact_mod_cast (C i).card_le_univ.trans_eq (by simp [hα])
      exact (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast h₀) this).trans_eq
        (by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one])
  · refine ge_of_tendsto (((continuous_binaryEntropyBits.tendsto _).const_sub 1).mono_left
      nhdsWithin_le_nhds : Tendsto _ (𝓝[<] johnsonRadius 2 δ) _) ?_
    filter_upwards [Ioo_mem_nhdsLT h] with ρ hρ
    exact rate_le_of_lt_johnsonRadius hα hn C hC hR hδ hρ.1 hρ.2

end InformationTheory
