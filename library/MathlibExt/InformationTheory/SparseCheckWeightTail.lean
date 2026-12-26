/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.RandomSubset
public import MathlibExt.InformationTheory.HammingBallVolume
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Linear-weight kernel tails for sparse random binary checks

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.15(3), pp. 230–231, asks for exponential
suppression at each fixed linear weight. Here the whole linear-weight window and row sparsity
are bounded separately; no full GV existence result follows here.
-/

public section

namespace MathlibExt.InformationTheory.SparseCheckWeightTail

open Finset Real MeasureTheory Filter Topology
open MathlibExt.Probability.Combinatorics.RandomSubset

variable {m n : ℕ}

/-- **Independent Bernoulli check rows.** Draw an $m$-by-$n$ binary array: each entry is
independently true with probability $p\in[0,1]$. Rows are independent Bernoulli product laws;
there is no fixed row-weight constraint.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.15(2)–(3), pp. 230–231, uses independent entries
at $p=c\ln(n)/n$. Here the independent matrix law is defined at every $p\in[0,1]$. -/
noncomputable def law (m n : ℕ) (p : unitInterval) : Measure (Fin m → Fin n → Bool) :=
  Measure.pi fun _ ↦ randomSubsetLaw fun _ ↦ p

/-- **Kernel test on a binary support.** A word with support $S$ passes an $m$-by-$n$ Boolean
matrix precisely when every row's sum on $S$ is zero in $\mathbb F_2$. A true entry represents
one, hence this is the usual parity-check kernel, including its zero word.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.15(2)–(3), p. 231 (check event). -/
def passes (H : Fin m → Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ i, (∑ j ∈ S, if H i j then (1 : ZMod 2) else 0) = 0

private def hits (b : Fin n → Bool) (S : Finset (Fin n)) := (S.filter fun j ↦ b j = true).card

-- The probability generating polynomial on a selected support works for all real arguments,
-- including -1 (parity) and 2 (row-weight upper tail).
private theorem pgf (p : unitInterval) (S : Finset (Fin n)) (t : ℝ) :
    (∑ b, (randomSubsetLaw fun _ : Fin n ↦ p).real {b} * t ^ hits b S) =
      (1 - (p : ℝ) + p * t) ^ S.card := by
  let g (i : Fin n) (b : Bool) : ℝ := if i ∈ S ∧ b = true then t else 1
  have hpow (b : Fin n → Bool) : t ^ hits b S = ∏ i, g i (b i) := by
    have hs : (univ.filter fun i ↦ i ∈ S ∧ b i = true) = S.filter fun i ↦ b i = true := by
      ext; simp
    simp only [g, prod_ite, prod_const, one_pow, mul_one, hs, hits]
  let f (i : Fin n) (b : Bool) := (if b then (p : ℝ) else 1 - p) * g i b
  have hrow (i : Fin n) : ∑ b, f i b = if i ∈ S then 1 - (p : ℝ) + p * t else 1 := by
    by_cases h : i ∈ S <;> simp [f, g, h]; ring
  simp_rw [randomSubsetLaw_real_singleton, hpow, ← prod_mul_distrib]
  change (∑ b : Fin n → Bool, ∏ i, f i (b i)) = _
  rw [← Fintype.prod_sum f]; simp_rw [hrow, prod_ite_mem]; simp

private theorem row_even (p : unitInterval) (S : Finset (Fin n)) :
    (randomSubsetLaw fun _ : Fin n ↦ p).real {b | Even (hits b S)} =
      (1 + (1 - 2 * (p : ℝ)) ^ S.card) / 2 := by
  let ν := randomSubsetLaw (fun _ : Fin n ↦ p)
  let U := univ.filter fun b ↦ Even (hits b S)
  have hU : (U : Set (Fin n → Bool)) = {b | Even (hits b S)} := by ext; simp [U]
  have hterm (b : Fin n → Bool) : (if Even (hits b S) then ν.real {b} else 0) * 2 =
      ν.real {b} + ν.real {b} * (-1) ^ hits b S := by
    by_cases h : Even (hits b S)
    · rw [ite_eq_left h, h.neg_one_pow]; ring
    · rw [ite_eq_right h, (Nat.not_even_iff_odd.mp h).neg_one_pow]; ring
  have hsign := pgf p S (-1)
  rw [show 1 - (p : ℝ) + p * -1 = 1 - 2 * p by ring] at hsign
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  rw [← hU, ← sum_measureReal_singleton U, sum_filter, sum_mul,
    sum_congr rfl fun b _ ↦ hterm b, sum_add_distrib, hsign, sum_measureReal_singleton]; simp [ν]

private theorem fixed (p : unitInterval) (m : ℕ) (S : Finset (Fin n)) :
    (law m n p).real {H | passes H S} = ((1 + (1 - 2 * (p : ℝ)) ^ S.card) / 2) ^ m := by
  let E := {b : Fin n → Bool | Even (hits b S)}
  have eq : {H : Fin m → Fin n → Bool | passes H S} = Set.univ.pi (fun _ ↦ E) := by
    ext H
    simp only [passes, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, E,
      sum_boole, hits, ZMod.natCast_eq_zero_iff_even]
  rw [eq, law, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  change (∏ _ : Fin m, (randomSubsetLaw fun _ : Fin n ↦ p).real E) = _
  simp [E, row_even, div_pow]

private noncomputable def band (n : ℕ) (γ δ : ℝ) := univ.filter fun S : Finset (Fin n) ↦
  γ * n ≤ S.card ∧ (S.card : ℝ) ≤ δ * n

private theorem band_card {δ : ℝ} (hδ : δ ∈ Set.Icc 0 (1 / 2)) (γ : ℝ) (n : ℕ) :
    ((band n γ δ).card : ℝ) ≤ exp (n * binEntropy δ) := by
  let d := ⌊δ * n⌋₊
  have hsub : band n γ δ ⊆ (range (d + 1)).biUnion fun j ↦ univ.powersetCard j := by
    intro S hS
    exact mem_biUnion.mpr ⟨S.card, mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor (mem_filter.mp hS).2.2)), mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hnum : (band n γ δ).card ≤ ∑ j ∈ range (d + 1), n.choose j := by simpa using hc
  have hv := HammingBallVolume.sum_choose_mul_pow_le_exp (q := 2) (n := n) (e := d)
    (by decide) hδ.1 (by norm_num; exact hδ.2) (Nat.floor_le (mul_nonneg hδ.1 (Nat.cast_nonneg _)))
  exact (Nat.cast_le.mpr hnum).trans (by simpa using hv)

/-- **Number of kernel words in a relative weight interval.** For a binary matrix $H$ with $n$
columns, count supports passing every row whose size belongs to the real interval
$[\gamma n,\delta n]$. Endpoints are inclusive; if the interval misses all admissible integer
weights the count is zero. The all-zero word is counted only if the interval contains zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.15(3), p. 231, asks about $N_w$ at each weight
in the interval. The random count of all supports in the closed window is defined here. -/
noncomputable def windowCount (γ δ : ℝ) (H : Fin m → Fin n → Bool) : ℕ := by
  classical exact ((band n γ δ).filter fun S ↦ passes H S).card

/-- **Finite bound on all kernel words in a weight window.** Let $n,m$ be the numbers of columns
and rows of a binary check matrix with independent Bernoulli-$p$ entries, $0\le p\le1/2$.
For $0<\gamma\le\delta\le1/2$, let $X$ count the kernel supports having between $\gamma n$ and
$\delta n$ entries, including both endpoints. The chance of even one such support is at most
$\mathbb E X$, bounded by $\exp(nh(\delta)+m(\exp(-2p\gamma n)-\ln2))$; entropy $h$ is in nats.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.15(3), p. 231, asks for a large-length
per-weight estimate. The finite expectation and probability bound for the entire interval, with
entropy in nats, is derived here. -/
theorem band_bound (n m : ℕ) (p : unitInterval) (hp : (p : ℝ) ≤ 1 / 2) {γ δ : ℝ}
    (hγ : 0 < γ) (hγδ : γ ≤ δ) (hδ : δ ≤ 1 / 2) :
    (law m n p).real {H | 0 < windowCount γ δ H} ≤
      (∫ H, (windowCount γ δ H : ℝ) ∂law m n p) ∧
    (∫ H, (windowCount γ δ H : ℝ) ∂law m n p) ≤
      exp (n * binEntropy δ + m * (exp (-2 * p * γ * n) - log 2)) := by
  classical
  let B := band n γ δ
  let μ := law m n p
  let _ : IsProbabilityMeasure μ := by dsimp [μ, law]; infer_instance
  let A (S : Finset (Fin n)) := {H : Fin m → Fin n → Bool | passes H S}
  have hX : (∫ H, (((B.filter fun S ↦ passes H S).card : ℕ) : ℝ) ∂μ) = ∑ S ∈ B, μ.real (A S) := by
    have he (H : Fin m → Fin n → Bool) : ((B.filter fun S ↦ passes H S).card : ℝ) =
        ∑ S ∈ B, (A S).indicator (1 : (Fin m → Fin n → Bool) → ℝ) H := by
      simp [A, Set.indicator_apply, sum_boole]
    simp_rw [he]; rw [integral_finsetSum]
    · exact sum_congr rfl fun S _ ↦ integral_indicator_one MeasurableSet.of_discrete
    · exact fun S _ ↦ (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
  have hu : {H : Fin m → Fin n → Bool | 0 < (B.filter fun S ↦ passes H S).card} = ⋃ S ∈ B, A S := by
    ext H; simp [card_pos, Finset.Nonempty, A]
  let X (H : Fin m → Fin n → Bool) := ((B.filter fun S ↦ passes H S).card : ℝ)
  change μ.real {H | 0 < (B.filter fun S ↦ passes H S).card} ≤ (∫ H, X H ∂μ) ∧
    (∫ H, X H ∂μ) ≤ _
  change (∫ H, X H ∂μ) = _ at hX
  rw [hX, hu]
  refine ⟨measureReal_biUnion_finset_le _ _, ?_⟩
  let b := exp (-2 * p * γ * n)
  have hbase : 0 ≤ 1 - 2 * (p : ℝ) := by linarith
  have hpass (S : Finset (Fin n)) (hS : S ∈ B) : μ.real (A S) ≤ exp (m * (b - log 2)) := by
    have hl := (mem_filter.mp hS).2.1
    have hpow : (1 - 2 * (p : ℝ)) ^ S.card ≤ b := by
      have hle : 1 - 2 * (p : ℝ) ≤ exp (-2 * p) := by linarith only [add_one_le_exp (-2 * (p : ℝ))]
      refine (pow_le_pow_left₀ hbase hle _).trans ?_
      rw [← exp_nat_mul]; apply exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hl p.2.1]
    rw [show μ.real (A S) = _ from fixed p m S, exp_nat_mul, exp_sub,
      exp_log (by norm_num : (0 : ℝ) < 2)]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hpow, add_one_le_exp b]
  calc _ ≤ ∑ _S ∈ B, exp (m * (b - log 2)) := sum_le_sum hpass
       _ ≤ _ := by
         rw [sum_const, nsmul_eq_mul, exp_add]
         exact mul_le_mul_of_nonneg_right (band_card ⟨hγ.le.trans hγδ, hδ⟩ γ n) (exp_pos _).le

private theorem sparse_param (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∃ p : unitInterval, (p : ℝ) = c * log n / n ∧ (p : ℝ) ≤ 1 / 2 := by
  have ht : Tendsto (fun n : ℕ ↦ c * log n / n) atTop (𝓝 0) := by
    have h := ((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul c
    simpa [Function.comp_def, mul_div_assoc] using h
  filter_upwards [ht.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop 1] with n hn hn₁
  have hlog : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn₁)
  exact ⟨⟨_, ⟨div_nonneg (mul_nonneg hc.le hlog) (Nat.cast_nonneg _), hn.trans (by norm_num)⟩⟩,
    rfl, hn⟩

/-- **Exponential suppression in a linear weight window.** Fix $c>0$, $0<\gamma\le\delta\le1/2$
and a row-density lower bound $R>h(\delta)/\ln2$, with $h$ entropy in nats. For all sufficiently
large lengths $n$, the entry probability $p=c\ln(n)/n$ lies in $[0,1/2]$. Simultaneously for
every row count $m\ge Rn$, the probability of a kernel word anywhere in the closed weight
interval $[\gamma n,\delta n]$ and the expected number there are each at most $\exp(-an)$,
where $a=(R\ln2-h(\delta))/2>0$ is independent of $n$. No lower-weight exclusion is asserted.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.15(3), p. 231, asks for $2^{-\Omega(\varepsilon
n)}$ at each linear weight with the exercise’s check density. Here an explicit exponent
controls the whole window uniformly for $m\ge Rn$ and every fixed $c>0$; sublinear weights are
excluded from the claim. -/
theorem eventually_sparse_band {c γ δ R : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hγδ : γ ≤ δ)
    (hδ : δ ≤ 1 / 2) (hR : binEntropy δ / log 2 < R) :
    let a := (R * log 2 - binEntropy δ) / 2
    0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ p : unitInterval, (p : ℝ) = c * log n / n ∧ (p : ℝ) ≤ 1 / 2 ∧
      ∀ m : ℕ, R * n ≤ m → (law m n p).real {H | 0 < windowCount γ δ H} ≤ exp (-a * n) ∧
        (∫ H, (windowCount γ δ H : ℝ) ∂law m n p) ≤ exp (-a * n) := by
  let a := (R * log 2 - binEntropy δ) / 2
  have hl : 0 < log 2 := log_pos one_lt_two
  have hh := binEntropy_nonneg (hγ.le.trans hγδ) (hδ.trans (by norm_num))
  have hgap := (div_lt_iff₀ hl).mp hR
  have ha : 0 < a := by dsimp [a]; linarith
  have hR₀ : 0 < R := (div_nonneg hh hl.le).trans_lt hR
  have hsmall : a / R < log 2 := (div_lt_iff₀ hR₀).mpr (by dsimp [a]; nlinarith)
  have ht : Tendsto (fun n : ℕ ↦ log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨ha, ?_⟩
  filter_upwards [sparse_param c hc, eventually_gt_atTop 0,
    ht.eventually_ge_atTop (-log (a / R) / (2 * c * γ))] with n hpar hn hcut
  obtain ⟨p,hp,hp₁⟩ := hpar
  refine ⟨p, hp, hp₁, fun m hm ↦ ?_⟩
  obtain ⟨hprob, hmean⟩ := band_bound n m p hp₁ hγ hγδ hδ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have herr : exp (-2 * p * γ * n) ≤ a / R := by
    rw [← exp_log (div_pos ha hR₀)]; apply exp_le_exp.mpr
    rw [hp, show -2 * (c * log n / n) * γ * n = -(log n * (2 * c * γ)) by field_simp]
    linarith only [(div_le_iff₀ (show 0 < 2 * c * γ by positivity)).mp hcut]
  have he : n * binEntropy δ + m * (exp (-2 * p * γ * n) - log 2) ≤ -a * n := by
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right herr (log 2)) (Nat.cast_nonneg m)
    have h2 := mul_le_mul_of_nonpos_right hm (sub_nonpos.mpr hsmall.le)
    have h3 : R * n * (a / R - log 2) = n * (a - R * log 2) := by field_simp
    rw [h3] at h2
    dsimp [a] at *; linarith only [h1,h2]
  exact ⟨hprob.trans (hmean.trans (exp_le_exp.mpr he)), hmean.trans (exp_le_exp.mpr he)⟩

/-- **Simultaneous logarithmic bound on row weights.** Assume $n>0$, $c>0$ and a valid entry
probability $p=c\ln(n)/n$. With $m\le n$ independent Bernoulli rows, the probability that even
one row has at least $(c+3)\ln(n)/\ln2$ ones is at most $1/n^2$. The hypothesis $c>0$ is kept
because the exercise takes $c$ to be a positive constant; the proof does not use it. This
controls sparsity of the matrix only; it does not rule out kernel words of sublinear weight.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.15(6), p. 232, asks for a code on the GV bound
with logarithmic row weight. This result controls row weights alone, with explicit threshold
and $1/n^2$ failure bound; it does not prove GV distance. -/
theorem heavy_row_probability {m n : ℕ} (hn : 0 < n) (hm : m ≤ n) {c : ℝ} (_hc : 0 < c)
    (p : unitInterval) (hp : (p : ℝ) = c * log n / n) :
    (law m n p).real {H | ∃ i, (c + 3) * log n / log 2 ≤
      ((univ.filter fun j ↦ H i j = true).card : ℝ)} ≤ 1 / (n : ℝ) ^ 2 := by
  let ν := randomSubsetLaw (fun _ : Fin n ↦ p)
  let k := (c + 3) * log n / log 2
  let U := univ.filter (fun b : Fin n → Bool ↦ k ≤ (hits b univ : ℝ))
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl : 0 < log 2 := log_pos one_lt_two
  have hw (b : Fin n → Bool) (hb : b ∈ U) : exp (k * log 2) ≤ (2 : ℝ) ^ hits b univ := by
    have hex := exp_natCast_mul (hits b univ) (log 2)
    rw [exp_log (by norm_num : (0 : ℝ) < 2)] at hex
    rw [← hex]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mem_filter.mp hb).2 hl.le)
  have htail : ν.real U ≤ 1 / (n : ℝ) ^ 3 := by
    have hsum := sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hw b hb)
      (measureReal_nonneg (μ := ν) (s := {b}))
    rw [← sum_mul, sum_measureReal_singleton U] at hsum
    have hall := sum_le_sum_of_subset_of_nonneg (subset_univ U) (f := fun b ↦ ν.real {b} *
      (2 : ℝ) ^ hits b univ) (fun _ _ _ ↦ mul_nonneg measureReal_nonneg (by positivity))
    have hpgf := pgf p (univ : Finset (Fin n)) 2
    simp only [card_univ, Fintype.card_fin] at hpgf
    have hbase : 1 - (p : ℝ) + p * 2 ≤ exp p := by linarith only [add_one_le_exp (p : ℝ)]
    have hmg := (hsum.trans hall).trans_eq hpgf |>.trans
      (pow_le_pow_left₀ (by linarith [p.2.1]) hbase n)
    rw [← exp_natCast_mul] at hmg
    have hk : k * log 2 = (c + 3) * log n := div_mul_cancel₀ _ hl.ne'
    have hx : (n : ℝ) * p = c * log n := by rw [hp]; field_simp
    rw [← le_div_iff₀ (exp_pos _), ← exp_sub, hk, hx] at hmg
    have hex := exp_natCast_mul 3 (log (n : ℝ))
    rw [exp_log hn'] at hex
    convert hmg using 1
    rw [show c * log n - (c + 3) * log n = -(3 * log n) by ring, exp_neg]
    norm_num at hex; rw [hex, one_div]
  let E (i : Fin m) := {H : Fin m → Fin n → Bool | H i ∈ U}
  have he (i : Fin m) : (law m n p).real (E i) = ν.real U :=
    (measurePreserving_eval (fun _ : Fin m ↦ ν) i).measureReal_preimage
      MeasurableSet.of_discrete.nullMeasurableSet
  have hU : {H : Fin m → Fin n → Bool | ∃ i, k ≤ ((univ.filter fun j ↦ H i j = true).card : ℝ)} =
      ⋃ i ∈ (univ : Finset (Fin m)), E i := by
    ext H; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_univ, exists_true_left, E]
    exact exists_congr fun i ↦ ⟨fun h ↦ mem_filter.mpr ⟨mem_univ _, h⟩, fun h ↦ (mem_filter.mp h).2⟩
  rw [hU]
  apply (measureReal_biUnion_finset_le _ _).trans
  simp_rw [he]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ (m : ℝ) * (1 / (n : ℝ) ^ 3) := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
       _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 3) :=
         mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)
       _ = _ := by field_simp

end MathlibExt.InformationTheory.SparseCheckWeightTail
