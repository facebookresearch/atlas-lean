/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IIDRepeatProbability
public import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Reliability of iterated single-error-correcting product decoders

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.13, p. 131.
-/

public section

namespace InformationTheory.EliasProduct

open Finset Real Filter Topology MeasureTheory
open scoped ENNReal

/-- **One binary constituent.**
For message dimension $k$ and block length $n$, `enc` is a binary encoder and `dec` maps
received length-$n$ words back to $k$ bits. Correction properties are separate hypotheses.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13, p. 131. The setup specifies tensor encoders and Hamming codes. The separate encoder/decoder interface with correctness as a hypothesis is introduced here. -/
structure Factor (n k : ℕ) where
  enc : (Fin k → Bool) → Fin n → Bool
  dec : (Fin n → Bool) → Fin k → Bool

/-- **Single-error decoder guarantee.**
For an $n$-bit constituent carrying $k$ bits, at most one adversarial bit change from an
encoding is permitted, independently of the particular message.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. -/
abbrev Factor.CorrectsOne {n k : ℕ} (H : Factor n k) :=
  ∀ x y, hammingDist y (H.enc x) ≤ 1 → H.dec y = x

/-- **Independent row responses.**
Given finite row-output alphabet $A$ and one PMF $p_i$ at each of $n$ rows, sample the
entire array with joint mass $\prod_i p_i(w_i)$. The laws may depend on the row messages.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. The problem asks about iid BSC noise on the Hamming product. The product of arbitrary finite row-output laws, which may depend on row messages, is defined here. -/
@[expose] noncomputable def rows {n : ℕ} {A : Type*} [Fintype A] (p : Fin n → PMF A) :
    PMF (Fin n → A) := open scoped Classical in PMF.ofFintype (fun x ↦ ∏ i, p i (x i)) (by
  rw [← Fintype.prod_sum]
  have h i : ∑ a, p i a = 1 := by simpa only [tsum_fintype] using (p i).tsum_coe
  simp only [h, prod_const_one])

private lemma univ_mass {A : Type*} (p : PMF A) : p.toOuterMeasure Set.univ = 1 := by
  simpa only [PMF.toOuterMeasure_apply, Set.indicator_univ] using p.tsum_coe

private lemma finite_mass {A : Type*} (p : PMF A) (s : Set A) :
    p.toOuterMeasure s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((p.toOuterMeasure.mono (Set.subset_univ s)).trans_eq (univ_mass p))

private lemma rectangle {n : ℕ} {A : Type*} [Fintype A] (p : Fin n → PMF A) (E : Fin n → Set A) :
    (rows p).toOuterMeasure {w | ∀ i, w i ∈ E i} = ∏ i, (p i).toOuterMeasure (E i) := by
  classical
  simp only [PMF.toOuterMeasure_apply_fintype, Fintype.prod_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  by_cases h : ∀ i, w i ∈ E i
  · simp [h, rows]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [Set.indicator_of_notMem h, prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)]

/-- **Two-row error bound.**
For $n$ independent row laws on a finite output alphabet, let $E_i$ be the error event in
row $i$. If every row error probability is at most $\delta$, any failure set $B$ requiring
at least two erroneous rows has probability at most $\binom n2\delta^2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. Its hint asks for a squaring inequality for Hamming products. Here the binomial(n,2) bound is proved for arbitrary independent row laws and any event requiring two failed rows. -/
theorem two_row_bound {n : ℕ} {A : Type*} [Fintype A] (p : Fin n → PMF A) (E : Fin n → Set A)
    (B : Set (Fin n → A)) {δ : ℝ}
    (hrow : ∀ i, ((p i).toOuterMeasure (E i)).toReal ≤ δ)
    (bad : open scoped Classical in ∀ w ∈ B, 2 ≤ (univ.filter fun i ↦ w i ∈ E i).card) :
    ((rows p).toOuterMeasure B).toReal ≤ n.choose 2 * δ ^ 2 := by
  classical
  let I := (univ : Finset (Fin n)).powersetCard 2
  let ev (s : Finset (Fin n)) : Set (Fin n → A) :=
    {w | ∀ i, w i ∈ (if i ∈ s then E i else Set.univ)}
  have hsub : B ⊆ ⋃ s ∈ I, ev s := by
    intro w hw
    obtain ⟨s, hs, hc⟩ := exists_subset_card_eq (bad w hw)
    exact Set.mem_iUnion₂.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hc⟩,
      fun i ↦ by by_cases h : i ∈ s <;> simp_all [(fun hi ↦ (mem_filter.mp (hs hi)).2)]⟩
  have h := ((rows p).toOuterMeasure.mono hsub).trans
    (measure_biUnion_finset_le (μ := (rows p).toOuterMeasure) I ev)
  have hb := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun s _ ↦ finite_mass _ _) h
  rw [ENNReal.toReal_sum (fun s _ ↦ finite_mass _ _)] at hb
  calc _ ≤ _ := hb
       _ ≤ ∑ _s ∈ I, δ ^ 2 := by
          refine sum_le_sum fun s hs ↦ ?_
          dsimp only [ev]
          rw [rectangle, ENNReal.toReal_prod]
          simp only [apply_ite, univ_mass, ENNReal.toReal_one, prod_ite_mem, univ_inter]
          have hprod := prod_le_prod₀ (s := s) (fun i _ ↦ ENNReal.toReal_nonneg)
            (fun i _ ↦ hrow i)
          simpa [prod_const, (mem_powersetCard.mp hs).2] using hprod
       _ = _ := by simp [I]

/-- **Row-then-column response at one product step.**
Let $H$ be an outer binary constituent of length $n$ and dimension $k$. The message is a
$k$-by-$J$ array. Encode each column using $H$, transmit the resulting $n$ rows independently
through the inner end-to-end channel $P$, and decode each received column with $H$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. The exercise specifies recursive row decoding followed by Hamming column decoding. Here one step is modeled using a supplied outer constituent and an arbitrary independent inner row channel. -/
noncomputable def step {n k : ℕ} {J : Type*} [Fintype J] (H : Factor n k)
    (P : (J → Bool) → PMF (J → Bool)) (x : Fin k × J → Bool) : PMF (Fin k × J → Bool) :=
  let r (i : Fin n) (j : J) := H.enc (fun a ↦ x (a, j)) i
  open scoped Classical in (rows fun i ↦ P (r i)).map fun w aj ↦ H.dec (fun i ↦ w i aj.2) aj.1

/-- **Correction of a single bad inner row.**
For any message array $x$ in a product step, if the outer constituent corrects one bit and
at most one inner row output differs from its transmitted message, every decoded column is
correct. The erroneous row itself may be wrong at any number of column positions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. The row-then-column decoder is specified in the question. The fact that a single arbitrarily corrupted row cannot spoil a column is proved here from the outer correction guarantee. -/
theorem single_row {n k : ℕ} {J : Type*} (H : Factor n k) (hc : H.CorrectsOne)
    (x : Fin k × J → Bool) (w : Fin n → J → Bool)
    (hw : open scoped Classical in
      (univ.filter fun i ↦ w i ≠ fun j ↦ H.enc (fun a ↦ x (a, j)) i).card ≤ 1) :
    (fun aj : Fin k × J ↦ H.dec (fun i ↦ w i aj.2) aj.1) = x := by
  classical
  funext ⟨a, j⟩
  have h := hc (fun b ↦ x (b, j)) (fun i ↦ w i j) (by
    apply le_trans _ hw
    apply card_le_card
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact fun he ↦ hi (congrFun he j))
  exact congrFun h a

/-- **Squaring the decoder error at a product step.**
For an outer constituent $H$ of length $n$ correcting one bit and an inner row channel $P$
with failure probability at most $\delta$ uniformly over all row messages, the product
response has error probability at most $\binom n2\delta^2$ on every transmitted array.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. Its hint asks for δ_i≤4^i δ_(i−1)^2. Here the sharper binomial(n,2) coefficient is proved for arbitrary independent row channels satisfying a common error bound. -/
theorem step_error {n k : ℕ} {J : Type*} [Fintype J] (H : Factor n k) (hc : H.CorrectsOne)
    (P : (J → Bool) → PMF (J → Bool)) {δ : ℝ}
    (hp : ∀ r, ((P r).toOuterMeasure {s | s ≠ r}).toReal ≤ δ) (x : Fin k × J → Bool) :
    ((step H P x).toOuterMeasure {z | z ≠ x}).toReal ≤ n.choose 2 * δ ^ 2 := by
  classical
  rw [step, PMF.toOuterMeasure_map_apply]
  apply two_row_bound _ (fun i ↦ {w | w ≠ fun j ↦ H.enc (fun a ↦ x (a, j)) i}) _
  · exact fun i ↦ hp _
  · intro w hw
    by_contra! h
    exact hw (single_row H hc x w (by simpa using h))

/-- **Seven independent binary flips at the base.**
For a length-seven binary constituent $H$ with four information bits and a flip PMF $p$ on
Bool, draw seven independent errors. XOR them into the encoded word and run the base decoder.
The crossover probability is $p(\mathrm{true})$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131 (BSC base case). -/
noncomputable def base (H : Factor 7 4) (p : PMF Bool) (x : Fin 4 → Bool) : PMF (Fin 4 → Bool) :=
  (p.iidTuple 7).map fun e ↦ H.dec (fun i ↦ H.enc x i ^^ e i)

/-- **Base error on the binary symmetric channel.**
For seven iid flips with law $p$, any single-error-correcting $[7,4]$ constituent fails with
probability at most $21p(\mathrm{true})^2$ on each message.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. The exercise starts with the
[7,4,3] Hamming code on a BSC. Here the explicit 21p² base-error bound follows by counting
pairs of flipped bits. -/
theorem base_error (H : Factor 7 4) (hc : H.CorrectsOne) (p : PMF Bool) (x : Fin 4 → Bool) :
    ((base H p x).toOuterMeasure {z | z ≠ x}).toReal ≤ 21 * (p true).toReal ^ 2 := by
  classical
  rw [base, PMF.toOuterMeasure_map_apply]
  have eq : p.iidTuple 7 = rows (fun _ : Fin 7 ↦ p) := by
    ext e; simp [rows]
  rw [eq]
  convert two_row_bound (fun _ : Fin 7 ↦ p) (fun _ ↦ {true}) _
    (fun _ ↦ (congrArg ENNReal.toReal (p.toOuterMeasure_apply_singleton true)).le) ?_ using 1
  · norm_num [Nat.choose]
  · intro e he
    by_contra! h
    apply he
    apply hc
    change (univ.filter _).card ≤ 1
    apply le_trans _ (Nat.le_of_lt_succ h)
    apply card_le_card; intro i hi
    simp only [mem_filter, mem_univ, true_and, Set.mem_singleton_iff] at hi ⊢
    cases hh : e i <;> simp_all


/-- **Hamming constituent schedule.**
At offset $t\ge0$ let $i=t+3$. The specified binary factors have length $2^i-1$ and message
dimension $2^i-i-1$. Natural subtraction is truncated at zero, but is exact in this range.
No encoder or decoder existence is included in this type of input data.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13, p. 131 (factor parameters). -/
abbrev Schedule := (t : ℕ) → Factor (2 ^ (t + 3) - 1) (2 ^ (t + 3) - (t + 3) - 1)

/-- **Message positions in the iterated array.**
At offset zero use the four base positions. At successor offset, prepend the message index of
the new constituent of rank $i=t+4$ to the previous tuple of indices. Its dimension uses
ordinary natural subtraction, exact because $i\ge4$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13, p. 131 (iterated message shape). -/
@[reducible, expose] def Pos : ℕ → Type
  | 0 => Fin 4
  | t + 1 => Fin (2 ^ (t + 4) - (t + 4) - 1) × Pos t

instance posFintype : (t : ℕ) → Fintype (Pos t)
  | 0 => inferInstanceAs (Fintype (Fin 4))
  | t + 1 => let := posFintype t; instFintypeProd _ _

/-- **Decoded-message channel of the whole iteration.**
For a supplied factor schedule $H$, independent flip law $p$, offset $t$, and transmitted
information array, return the PMF of the final decoded array. At the bottom use seven BSC
bits; each higher step uses independent copies of the preceding channel on encoded rows,
then decodes columns. This describes the channel law without constructing any Hamming codes.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. -/
noncomputable def channel (H : Schedule) (p : PMF Bool) :
    (t : ℕ) → (Pos t → Bool) → PMF (Pos t → Bool)
  | 0 => base (H 0) p
  | t + 1 => step (H (t + 1)) (channel H p t)

/-- **Hamming-length pair coefficient.**
For rank $i$, the number of unordered pairs among $2^i-1$ positions is at most $4^i$.
Natural subtraction in the length is exact, including $i=0$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. The hint uses 4^i in the proposed
recurrence; the comparison binomial(2^i−1,2)≤4^i is proved here. -/
theorem pair_coefficient (i : ℕ) : (2 ^ i - 1).choose 2 ≤ 4 ^ i := by
  calc _ ≤ (2 ^ i - 1) ^ 2 := Nat.choose_le_pow _ _
       _ ≤ (2 ^ i) ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
       _ = 4 ^ i := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl

/-- **Doubly exponential error envelope.**
For any schedule correcting one bit at each constituent and BSC flip probability $p_1$,
put $c=4^5\,21p_1^2$. At rank $i=t+3$, every message has block-error probability at most
$c^{2^t}/4^{i+2}$. This decays doubly exponentially whenever $c<1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. The exercise asks for reliability and suggests squaring the previous error bound. The displayed doubly exponential envelope with c=4^5·21p₁² is derived here. -/
theorem block_error_le (H : Schedule) (hc : ∀ i, (H i).CorrectsOne) (p : PMF Bool)
    (t : ℕ) (x : Pos t → Bool) :
    ((channel H p t x).toOuterMeasure {z | z ≠ x}).toReal ≤
      (4 ^ 5 * (21 * (p true).toReal ^ 2)) ^ (2 ^ t) / 4 ^ (t + 5) := by
  let c : ℝ := 4 ^ 5 * (21 * (p true).toReal ^ 2)
  change _ ≤ c ^ (2 ^ t) / 4 ^ (t + 5)
  induction t with
  | zero => simpa [c, channel] using base_error (H 0) (hc 0) p x
  | succ t ih =>
    have hs := step_error (H (t + 1)) (hc _) (channel H p t) ih x
    have hcard : (((2 ^ (t + 4) - 1).choose 2 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (t + 4) := by
      exact_mod_cast pair_coefficient (t + 4)
    apply hs.trans <| (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans (le_of_eq ?_)
    rw [pow_succ 2 t, pow_mul, div_pow]
    have hpos : (4 : ℝ) ^ t ≠ 0 := by positivity
    simp only [show t + 1 + 5 = t + 6 by omega, pow_add]
    field_simp

/-- **Reliability at positive crossover probability.**
For a schedule of single-error-correcting constituents and any sequence of messages (one per
offset), block-error probability tends to zero if the common BSC flip law has one-mass at
most $1/256$. The cutoff is sufficient, not a claimed decoding threshold.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. The exercise asks for some positive noise level. Here p≤1/256 is shown sufficient for any supplied schedule correcting one error at each factor; it is not an optimal threshold. -/
theorem reliable (H : Schedule) (hc : ∀ i, (H i).CorrectsOne) (p : PMF Bool)
    (hp : (p true).toReal ≤ 1 / 256) (x : (t : ℕ) → Pos t → Bool) :
    Tendsto (fun t ↦ ((channel H p t (x t)).toOuterMeasure {z | z ≠ x t}).toReal) atTop (𝓝 0) := by
  let c : ℝ := 4 ^ 5 * (21 * (p true).toReal ^ 2)
  have hn : 0 ≤ c := by dsimp [c]; positivity
  have hl : c < 1 := by
    have hs := pow_le_pow_left₀ ENNReal.toReal_nonneg hp 2
    dsimp [c]; nlinarith
  apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun t ↦ (block_error_le H hc p t (x t)).trans
    (show c ^ (2 ^ t) / 4 ^ (t + 5) ≤ c ^ (2 ^ t) from
      div_le_self (by positivity) (one_le_pow₀ (by norm_num))))
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hn hl).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))

/-- **Rate product bounded away from zero.**
Assuming the standard tensor parameter multiplication, the rate through rank $t+3$ is the
product of the constituent rates $1-i/(2^i-1)$ for $3\le i\le t+3$. This numerical product
is at least $1/8$ at every offset, independently of the decoder or the noise law.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(2), p. 131. It asks for a lower bound on the rate and whether it vanishes. The explicit uniform 1/8 bound for the product of constituent rates is proved here. -/
theorem rate_product_lower (t : ℕ) : (1 / 8 : ℝ) ≤
    ∏ j ∈ range (t + 1), (1 - (j + 3 : ℝ) / ((2 : ℝ) ^ (j + 3) - 1)) := by
  let R (u : ℕ) := ∏ j ∈ range (u + 1), (1 - (j + 3 : ℝ) / ((2 : ℝ) ^ (j + 3) - 1))
  have inv (u : ℕ) : R u ≤ 4 / 7 ∧
      1 / 8 + (2 / 3) * ((u : ℝ) + 5) / 2 ^ (u + 3) ≤ R u := by
    induction u with
    | zero => norm_num [R, prod_range_succ]
    | succ u ih =>
      let q : ℝ := 2 ^ (u + 3)
      have hq : 8 ≤ q := by
        dsimp [q]; rw [pow_add]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := u)]
      have hq0 : 0 < q := by linarith
      have hd : 0 < 2 * q - 1 := by linarith
      have hu : (0 : ℝ) ≤ u := by positivity
      have hR : 0 ≤ R u := le_trans (by positivity) ih.2
      have hs : R (u + 1) = R u * (1 - ((u : ℝ) + 4) / (2 * q - 1)) := by
        dsimp only [R, q]; rw [prod_range_succ]; push_cast; rw [pow_succ 2 (u + 3)]; ring
      have hdrop : R u / (2 * q - 1) ≤ (2 / 3) / (2 * q) := by
        rw [div_le_div_iff₀ hd (by positivity)]; nlinarith [mul_le_mul_of_nonneg_right ih.1 hq0.le]
      have hprev : 1 / 8 + (2 / 3) * ((u : ℝ) + 5) / q ≤ R u := ih.2
      have iden : (2 / 3) * ((u : ℝ) + 5) / q - ((2 / 3) / (2 * q)) * (u + 4) =
          (2 / 3) * ((u : ℝ) + 6) / (2 * q) := by field_simp; ring
      rw [hs]
      constructor
      · have hn := div_nonneg (by linarith : 0 ≤ (u : ℝ) + 4) hd.le
        exact (mul_le_of_le_one_right hR (by linarith)).trans ih.1
      · rw [show u + 1 + 3 = (u + 3) + 1 by omega, pow_succ]; push_cast
        change 1 / 8 + (2 / 3) * (_ + 5) / (q * 2) ≤ _
        rw [mul_comm q 2]
        rw [show (u : ℝ) + 1 + 5 = u + 6 by ring, ← iden]
        calc _ = (1 / 8 + (2 / 3) * ((u : ℝ) + 5) / q) - ((2 / 3) / (2 * q)) * (u + 4) := by ring
             _ ≤ R u - (R u / (2 * q - 1)) * (u + 4) := sub_le_sub hprev
               (mul_le_mul_of_nonneg_right hdrop (by linarith))
             _ = _ := by ring
  exact (le_add_of_nonneg_right (by positivity)).trans (inv t).2

/-- **Vanishing relative-distance product.**
Under tensor distance multiplication, the relative distance through rank $t+3$ is the product
of $3/(2^i-1)$ from $i=3$ to $i=t+3$. This tends to zero even though the small-noise block
decoding error also tends to zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(1), p. 131. The exercise asks for a relative-distance bound and its limiting behavior. Here the numerical product of the Hamming factors’ relative distances is proved to tend to zero. -/
theorem relative_distance_limit : Tendsto
    (fun t : ℕ ↦ ∏ j ∈ range (t + 1), (3 : ℝ) / (2 ^ (j + 3) - 1)) atTop (𝓝 0) := by
  have h (j : ℕ) : 8 ≤ (2 : ℝ) ^ (j + 3) := by
    rw [pow_add]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
  refine squeeze_zero (g := fun t : ℕ ↦ (3 / 7 : ℝ) ^ (t + 1)) ?_ ?_ ?_
  · intro t; exact prod_nonneg fun j _ ↦ div_nonneg (by norm_num) (by linarith [h j])
  · intro t
    calc _ ≤ ∏ _j ∈ range (t + 1), (3 / 7 : ℝ) := by
            apply prod_le_prod₀
            · intro j _; exact div_nonneg (by norm_num) (by linarith [h j])
            · intro j _
              exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [h j])
         _ = _ := by simp only [prod_const, card_range]
  · simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 7)
        (by norm_num)).mul_const (3 / 7)

end InformationTheory.EliasProduct
