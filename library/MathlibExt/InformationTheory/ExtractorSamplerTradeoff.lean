/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single neighbor table as an extractor and as a sampler

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.23 and Corollary 6.24, pp. 185–186: Vadhan relates extractors on bit strings to sampler lists with K=2^k;
here one finite table realizes both roles, using real atom caps and strict upper-tail failures. -/

public section

namespace InformationTheory.ExtractorSampler

open Finset

variable {X D Y : Type*} [Fintype X] [Fintype D] [Fintype Y]

/-- **Uniform mean of a finite test.**
On a nonempty finite domain, sum the real test values and divide by the number of points.
Applied to a row of a neighbor table, this averages over seed positions, not distinct outputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.23(1), p. 185: the proof averages a bounded test over a uniform seed;
this finite mean counts seed positions, including repeated outputs. -/
@[expose] noncomputable def mean (f : Y → ℝ) := (∑ y, f y) / Fintype.card Y

/-- **Rows exceeding the one-sided tolerance.**
For a finite table $G:X\times D\to Y$, a test $f$ and additive tolerance $e$, retain exactly
the rows whose seed average is strictly greater than the uniform output mean plus $e$.
Equality at the threshold is not a failure.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, List definitions before Proposition 6.23, pp. 184–185: LIST uses a strict threshold;
here it is specialized to the uniform test mean plus a tolerance. -/
@[expose] noncomputable def bad (G : X → D → Y) (f : Y → ℝ) (e : ℝ) : Finset X :=
  univ.filter (fun x ↦ mean f + e < mean (f ∘ G x))

/-- **Output distribution for a uniform independent seed.**
For a nonnegative source mass table $w$ on $X$ summing to one, the mass at $y$ averages the
indicator of $G(x,d)=y$ over uniform $d$ and then weights each row by $w(x)$. The seed and
output domains in the sampler and extractor results are finite and nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proof of Proposition 6.23(1), p. 185: Ext(X,U_D) uses an independent uniform seed;
here its atom masses are written as a finite weighted table, counting repeated endpoints. -/
@[expose] noncomputable def law (G : X → D → Y) (w : X → ℝ) (y : Y) : ℝ := open Classical in
  ∑ x, w x * mean (fun d ↦ if G x d = y then 1 else 0)

/-- **Extractor with an atom cap.**
For every nonnegative real mass table on the finite source domain summing to one, if each
atom has mass at most $b$, the table output with an independent uniform seed is within $e$
of uniform on the nonempty output domain. Distance here is half the sum of absolute mass
differences. The source condition can be vacuous for very small caps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.23, p. 185: the source uses a k-source and statistical distance;
here the hypotheses are normalized nonnegative masses with arbitrary atom cap b (2^(−k) in the bit
model), and distance is half the ℓ₁ difference. -/
abbrev Extractor (G : X → D → Y) (b e : ℝ) := ∀ w : X → ℝ, (∀ x, 0 ≤ w x ∧ w x ≤ b) →
  ∑ x, w x = 1 → (∑ y, |law G w y - 1 / Fintype.card Y|) / 2 ≤ e

/-- **Indicator of an output event.**
For a subset $T$ of a finite output domain, its Boolean test is one on $T$ and zero elsewhere.
The values are real so the same row-mean operator handles Boolean and fractional tests.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.23(2), pp. 185–186: the source tests subsets T;
here their real 0–1 indicators use the same averaging operation as fractional tests. -/
@[expose] noncomputable def ind (T : Finset Y) (y : Y) : ℝ :=
  open Classical in if y ∈ T then 1 else 0

private lemma expect (G : X → D → Y) (w : X → ℝ) (f : Y → ℝ) :
    ∑ y, law G w y * f y = ∑ x, w x * mean (f ∘ G x) := by
  classical
  unfold law mean; simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro x _
  simp_rw [mul_assoc, ← mul_sum]; congr 1
  simp_rw [div_mul_eq_mul_div, ← sum_div]; congr 1
  simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro d _; simp

private lemma one_mean {A : Type*} [Fintype A] [Nonempty A] : mean (fun _ : A ↦ 1) = 1 := by
  simp [mean, Fintype.card_ne_zero]

private lemma law_sum [Nonempty D] (G : X → D → Y) {w : X → ℝ} (hw : ∑ x, w x = 1) :
    ∑ y, law G w y = 1 := by
  simpa [Function.comp_def, one_mean, hw] using expect G w (fun _ ↦ 1)

/-- **Output normalization and expectation formula.**
A nonnegative source table of total mass one and a nonempty uniform seed yield a nonnegative
output table of total mass one. The output expectation of every real test equals the
source-weighted sum of its row averages. There is no injectivity requirement on a row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proof of Proposition 6.23(1), p. 185: the expectation is averaged first over seeds and then over X;
here normalization and that identity are proved for arbitrary finite mass tables and real tests.
-/
theorem law_spec [Nonempty D] (G : X → D → Y) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hn : ∑ x, w x = 1) : (∀ y, 0 ≤ law G w y) ∧ (∑ y, law G w y) = 1 ∧
    ∀ f : Y → ℝ, (∑ y, law G w y * f y) = ∑ x, w x * mean (f ∘ G x) := by
  classical
  refine ⟨fun y ↦ ?_, law_sum G hn, expect G w⟩
  apply sum_nonneg; intro x _; refine mul_nonneg (hw x) (div_nonneg ?_ (Nat.cast_nonneg _))
  exact sum_nonneg fun d _ ↦ by split_ifs <;> norm_num

private lemma delta_sum [Nonempty D] [Nonempty Y] (G : X → D → Y) {w : X → ℝ} (hw : ∑ x, w x = 1) :
    ∑ y, (law G w y - 1 / Fintype.card Y) = 0 := by
  rw [sum_sub_distrib, law_sum G hw]; simp [Fintype.card_ne_zero]

private lemma positive_part (v : Y → ℝ) (hv : ∑ y, v y = 0) :
    (∑ y, |v y|) / 2 = ∑ y, max (v y) 0 := by
  have he (y) : |v y| = 2 * max (v y) 0 - v y := by
    rcases le_total (v y) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, max_eq_left h]; ring
  simp_rw [he]; rw [sum_sub_distrib, hv, sub_zero, ← mul_sum]; ring

private lemma delta_expect (G : X → D → Y) (w : X → ℝ) (f : Y → ℝ) :
    ∑ x, w x * mean (f ∘ G x) - mean f = ∑ y, (law G w y - 1 / Fintype.card Y) * f y := by
  rw [← expect, mean, sum_div, ← sum_sub_distrib]; apply sum_congr rfl; intro y _; ring

/-- **Bounded tests against the extracted law.**
For a probability mass table $w$ and a uniform independent seed, any $[0,1]$-valued test has
one-sided excess expectation over uniform bounded by the output total variation distance.
This uses the positive mass differences and does not discretize the test values.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proof of Proposition 6.23(1), p. 185: a bounded test distinguishing the output contradicts extraction;
here its one-sided excess is bounded directly by finite total variation. -/
theorem bounded_test [Nonempty D] [Nonempty Y] (G : X → D → Y) (w : X → ℝ)
    (hw : ∑ x, w x = 1) (f : Y → ℝ) (hf : ∀ y, f y ∈ Set.Icc 0 1) :
    ∑ x, w x * mean (f ∘ G x) - mean f ≤ (∑ y, |law G w y - 1 / Fintype.card Y|) / 2 := by
  rw [delta_expect, positive_part _ (delta_sum G hw)]
  apply sum_le_sum; intro y _
  exact (mul_le_mul_of_nonneg_right (le_max_left ..) (hf y).1).trans
    (mul_le_of_le_one_right (le_max_right ..) (hf y).2)

private lemma worst_event [Nonempty D] [Nonempty Y] (G : X → D → Y) (w : X → ℝ)
    (hw : ∑ x, w x = 1) : ∃ T : Finset Y, (∑ y, |law G w y - 1 / Fintype.card Y|) / 2 =
      ∑ x, w x * mean (ind T ∘ G x) - mean (ind T) := by
  classical
  let v y := law G w y - 1 / Fintype.card Y
  let T := univ.filter (fun y ↦ 0 < v y)
  refine ⟨T, ?_⟩; rw [delta_expect, positive_part _ (delta_sum G hw)]
  apply sum_congr rfl; intro y _; change max (v y) 0 = v y * ind T y
  by_cases h : 0 < v y
  · simp [ind, T, h, h.le]
  · simp [ind, T, h, le_of_not_gt h]

private lemma ind_mean (T : Finset Y) : mean (ind T) = T.card / (Fintype.card Y : ℝ) := by
  classical
  simp [mean, ind]

private lemma between {A : Type*} [Fintype A] [Nonempty A] {f : A → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    mean f ∈ Set.Icc 0 1 := by
  have h : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨div_nonneg (sum_nonneg fun a _ ↦ (hf a).1) h.le, (div_le_one h).mpr (by
    simpa using sum_le_sum (s := univ) (fun a _ ↦ (hf a).2))⟩

/-- **Bounded-test sampler.**
For each real test valued in $[0,1]$, at most a $\delta$ fraction of uniformly sampled rows
exceeds the uniform mean by more than $e$. This is the upper-tail convention: it is not a bound
on the union of upper and lower failures with the same probability parameter. The source, seed
and output sets are finite.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Corollary 6.24(1),(3), p. 186: the sampler controls the fractional-test list;
here failure is the strict upper tail, not a two-sided failure event with the same parameter. -/
abbrev Sampler (G : X → D → Y) (δ e : ℝ) := ∀ f : Y → ℝ, (∀ y, f y ∈ Set.Icc 0 1) →
  ((bad G f e).card : ℝ) ≤ δ * Fintype.card X

/-- **Boolean-test sampler.**
For each event in the output domain, use its indicator as the test. At most a $\delta$ fraction
of the rows may strictly exceed the event's uniform density plus $e$. The source, seed and output
sets are finite.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Corollary 6.24(2),(3), p. 186: the Boolean sampler controls event lists;
here the count is measured as a fraction of rows using strict excess over the event density. -/
abbrev BoolSampler (G : X → D → Y) (δ e : ℝ) := ∀ T : Finset Y,
  ((bad G (ind T) e).card : ℝ) ≤ δ * Fintype.card X

omit [Fintype Y] in
private lemma unit_ind (T : Finset Y) (y : Y) : ind T y ∈ Set.Icc 0 1 := by
  classical
  by_cases h : y ∈ T <;> simp [ind, h]

/-- **Event characterization of the extractor error.**
For a normalized nonnegative source of atom masses at most $b$, compare each output event against
its uniform density. Requiring every one-sided excess to be at most $e$ for every such source is
equivalent to the half-$\ell_1$ extractor condition. The event of positive mass differences
attains the total variation distance for each source separately. The source, seed and output sets
are finite.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proof of Proposition 6.23(2), pp. 185–186: it suffices to control every output event;
here the positive-difference event realizes half-ℓ₁ distance for each normalized source. -/
theorem extractor_iff_events [Nonempty D] [Nonempty Y] (G : X → D → Y) (b e : ℝ) :
    Extractor G b e ↔ ∀ w : X → ℝ, (∀ x, 0 ≤ w x ∧ w x ≤ b) → ∑ x, w x = 1 →
      ∀ T : Finset Y, ∑ x, w x * mean (ind T ∘ G x) ≤ T.card / (Fintype.card Y : ℝ) + e := by
  constructor
  · intro h w hw hn T
    have H := (bounded_test G w hn _ (unit_ind T)).trans (h w hw hn)
    rw [ind_mean] at H; linarith
  · intro h w hw hn
    obtain ⟨T, ht⟩ := worst_event G w hn
    rw [ht, ind_mean]; linarith [h w hw hn T]

private noncomputable def flat (S : Finset X) (x : X) := ind S x / S.card

private lemma flat_avg (S : Finset X) (f : X → ℝ) :
    ∑ x, flat S x * f x = (∑ x ∈ S, f x) / S.card := by
  classical
  simp only [flat, div_mul_eq_mul_div, ← sum_div]; congr 1; simp [ind, ite_mul]

/-- **List bound forced by extraction.**
Fix a finite table with nonempty seed and output domains. Suppose its extractor error is at
most $e$ at source cap $1/B$, where $B>0$ is real. For each test valued in $[0,1]$ strictly
fewer than $B$ rows exceed the uniform mean plus $e$. For $B=K$ integral, equality in the
bad-row count would already supply a forbidden source (uniform on those rows).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.23(1), p. 185: extraction implies strictly fewer than K=2^k bad rows for every fractional test.
Here the threshold is any real B>0 and the cap is 1/B. -/
theorem bad_lt [Nonempty D] [Nonempty Y] (G : X → D → Y) {B e : ℝ} (hB : 0 < B)
    (h : Extractor G (1 / B) e) (f : Y → ℝ) (hf : ∀ y, f y ∈ Set.Icc 0 1) :
    ((bad G f e).card : ℝ) < B := by
  classical
  let S := bad G f e
  by_contra! hbig
  have hb : B ≤ (S.card : ℝ) := hbig
  have hp := hB.trans_le hb
  have hS : S.Nonempty := card_pos.mp (Nat.cast_pos.mp hp)
  have hw (x) : 0 ≤ flat S x ∧ flat S x ≤ 1 / B := by
    refine ⟨div_nonneg (unit_ind S x).1 hp.le, ?_⟩
    exact (div_le_div_of_nonneg_right (unit_ind S x).2 hp.le).trans (one_div_le_one_div_of_le hB hb)
  have hn : ∑ x, flat S x = 1 := by
    simpa [hp.ne'] using flat_avg S (fun _ ↦ 1)
  have hrow (x) (hx : x ∈ S) : mean f + e < mean (f ∘ G x) := (mem_filter.mp hx).2
  have hh := sum_lt_sum_of_nonempty hS hrow
  simp only [sum_const, nsmul_eq_mul] at hh
  have htv := (bounded_test G _ hn f hf).trans (h _ hw hn)
  rw [flat_avg] at htv
  linarith [(lt_div_iff₀ hp).mpr (by simpa only [mul_comm] using hh :
    (mean f + e) * S.card < ∑ x ∈ S, mean (f ∘ G x))]

/-- **Extractor from Boolean failure counts.**
With nonempty finite seed and output domains, assume every Boolean event has at most $B$
bad rows at tolerance $e\ge0$. Against any source capped at $b\ge0$ the extractor error is
at most $e+bB$. This charges only source mass on bad rows and does not assume a flat source.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.23(2), pp. 185–186: a Boolean list bound K yields error 2ε at min-entropy k+log₂(1/ε).
Here the same bad-mass argument gives error e+bB for cap b and list bound B. -/
theorem of_event_count [Nonempty D] [Nonempty Y] (G : X → D → Y) {B b e : ℝ}
    (hb : 0 ≤ b) (he : 0 ≤ e) (h : ∀ T : Finset Y, ((bad G (ind T) e).card : ℝ) ≤ B) :
    Extractor G b (e + b * B) := by
  classical
  intro w hw hn
  obtain ⟨T, hT⟩ := worst_event G w hn
  rw [hT]
  let S := bad G (ind T) e
  let l := mean (ind T) + e
  have hl : 0 ≤ l := add_nonneg (between (unit_ind T)).1 he
  have hrow (x) : mean (ind T ∘ G x) ≤ l + ind S x := by
    by_cases hx : x ∈ S
    · rw [ind, ite_eq_left hx]
      exact (between (f := ind T ∘ G x) (fun d ↦ unit_ind T (G x d))).2.trans (by linarith)
    · have hh : ¬ l < mean (ind T ∘ G x) := fun h ↦ hx (mem_filter.mpr ⟨mem_univ _, h⟩)
      simpa [ind, hx] using le_of_not_gt hh
  have hh := sum_le_sum (s := univ) fun x _ ↦ mul_le_mul_of_nonneg_left (hrow x) (hw x).1
  simp only [mul_add, sum_add_distrib, ← sum_mul, hn, one_mul] at hh
  have hm : ∑ x, w x * ind S x ≤ b * B := by
    have hsum := sum_le_sum (s := S) fun x _ ↦ (hw x).2
    simp only [sum_const, nsmul_eq_mul] at hsum
    have hgt := (mul_le_mul_of_nonneg_right (h T) hb)
    simp [ind, mul_ite]; linarith only [hsum, hgt]
  dsimp [l] at hh; linarith

/-- **Sampler from an extractor at cap reciprocal to list size.**
For $N>0$ rows, nonempty finite seed and output domains, and an integer $K>0$, extraction
at cap $1/K$ and error $e$ makes the same table a real-valued sampler at failure fraction
$K/N$ and tolerance $e$. The strict cardinal bound before division is stronger.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Corollary 6.24(1), p. 186: a (k,ε) extractor yields a (K/N,ε) averaging sampler for K=2^k;
here finite domains and integer K>0 use cap 1/K directly. -/
theorem extractor_to_sampler [Nonempty X] [Nonempty D] [Nonempty Y] (G : X → D → Y) {K : ℕ}
    (hK : 0 < K) {e : ℝ} (h : Extractor G (1 / K) e) : Sampler G (K / Fintype.card X) e := by
  intro f hf
  rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card X).ne']
  exact (bad_lt G (Nat.cast_pos.mpr hK) h f hf).le

/-- **Extractor with the shifted source cap.**
Let a Boolean sampler with $N>0$ rows and nonempty finite seed and output domains have
failure fraction $K/N$ at tolerance $e\ge0$, where $K$ is a positive integer. Every
normalized source of atom masses at most $e/K$ then produces output distance at most $2e$.
The zero-error statement at cap zero is vacuous for normalized sources.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Corollary 6.24(2), p. 186: a (K/N,ε) Boolean sampler yields a (k+log₂(1/ε),2ε) extractor;
here the shifted cap is e/K, including the vacuous cap-zero endpoint. -/
theorem boolean_to_extractor [Nonempty X] [Nonempty D] [Nonempty Y] (G : X → D → Y) {K : ℕ}
    (hK : 0 < K) {e : ℝ} (he : 0 ≤ e) (h : BoolSampler G (K / Fintype.card X) e) :
    Extractor G (e / K) (2 * e) := by
  have hk := (Nat.cast_pos.mpr hK : (0 : ℝ) < K)
  have hn := (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card X)
  have H := of_event_count G (b := e / K) (B := K) (div_nonneg he hk.le) he (fun T ↦ by
    simpa only [div_mul_cancel₀ _ hn.ne'] using h T)
  rwa [div_mul_cancel₀ _ hk.ne', ← two_mul] at H

/-- **Real-valued sampler from Boolean tests.**
For a finite row set and nonempty finite seed and output domains, suppose Boolean tests have bad
fraction at most $\delta\ge0$ at tolerance $e>0$. Every test into $[0,1]$ then has bad
fraction at most $\delta/e$ at tolerance $2e$, for the very same table. Neither $\delta N$
nor $\delta N/e$ needs to be integral; $\delta=0$ is allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Corollary 6.24(3), p. 186: a (δ,ε) Boolean sampler yields a (δ/ε,2ε) averaging sampler;
here the same finite table handles real δ≥0 and ε>0 without rounding a row count. -/
theorem boolean_to_real [Nonempty D] [Nonempty Y] (G : X → D → Y) {δ e : ℝ}
    (hd : 0 ≤ δ) (he : 0 < e) (h : BoolSampler G δ e) : Sampler G (δ / e) (2 * e) := by
  intro f hf
  let s := ((bad G f (2 * e)).card : ℝ)
  by_contra! hc
  have hs : (δ / e) * Fintype.card X < s := hc
  have hp : 0 < s := (mul_nonneg (div_nonneg hd he.le) (Nat.cast_nonneg _)).trans_lt hs
  have hh := of_event_count G (b := 1 / s) (B := δ * Fintype.card X) (by positivity) he.le h
  have hmul : (1 / s) * (δ * Fintype.card X) ≤ e := by
    rw [one_div_mul_eq_div, div_le_iff₀ hp]; nlinarith only [(mul_lt_mul_of_pos_right hs he),
      congrArg (fun z : ℝ ↦ z * Fintype.card X) (div_mul_cancel₀ δ he.ne')]
  have hext : Extractor G (1 / s) (2 * e) := fun w hw hn ↦ (hh w hw hn).trans (by linarith)
  exact (lt_irrefl s) (bad_lt G hp hext f hf)

end InformationTheory.ExtractorSampler
