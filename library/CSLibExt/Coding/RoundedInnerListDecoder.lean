/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IIDRepeatProbability
public import Mathlib.InformationTheory.Hamming

/-!
# Ordinary outer list decoding after independent inner-list rounding

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, asks for efficient binary concatenated list decoding at radius 1/2−2α for β<α/ℓ; finite rounding guarantees, not a runtime, are proved here. -/

public section

namespace Cslib.CodingTheory.RoundedLists

open Finset Real Filter Topology
open scoped ENNReal

/-- **Inner list for a binary block.** For a finite symbol alphabet, select those symbols whose
$m$-bit inner encodings differ from the received block in at most $r$ positions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.2, Definition 7.2.1 and the following paragraph, p. 137 (not read; unverified),
defines the list of codewords within Hamming distance $\rho n$ of a received word; §14.4,
Exercise 14.2(1), p. 298, list-decodes each inner block. This is that list for the inner code,
indexed by outer symbols. -/
@[expose] noncomputable def innerList {A : Type*} [Fintype A] {m : ℕ} (I : A → Fin m → Bool)
    (y : Fin m → Bool) (r : ℝ) : Finset A := univ.filter fun a ↦ (hammingDist (I a) y : ℝ) ≤ r

/-- **Independent list rounding.** For $N$ lists over a finite alphabet, sample each nonempty
list uniformly and independently. Use a fixed symbol $a_0$ for every empty list.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, suggests sampling from inner lists; the independent rounding law with fallback on empty lists is defined here. -/
noncomputable def rounded {A : Type*} [Fintype A] {N : ℕ} (S : Fin N → Finset A) (a₀ : A) :
    PMF (Fin N → A) :=
  let p i := if h : (S i).Nonempty then PMF.uniformFinset (S i) h else PMF.pure a₀
  PMF.ofFintype (fun w ↦ ∏ i, p i (w i)) (by
    rw [← Fintype.prod_sum]
    have h i : ∑ a, p i a = 1 := by simpa only [tsum_fintype] using (p i).tsum_coe
    simp only [h, prod_const_one])

/-- **Binary error count.** Sum the bit disagreements between the $N$ received blocks and the
corresponding inner encodings of length $m$ of a given outer word.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, asks about binary concatenated decoding; the blockwise expression for its error count is defined here. -/
@[expose] def errors {A : Type*} {N m : ℕ} (I : A → Fin m → Bool) (y : Fin N → Fin m → Bool)
    (u : Fin N → A) : ℕ := ∑ i, hammingDist (I (u i)) (y i)

/-- **One validated outer list.** Given a rounded word $w$, call the ordinary decoder $D(w)$.
Retain a message precisely if it is returned and its concatenation disagrees with the received
binary blocks in at most $R$ positions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, suggests an outer call on a rounded word; the additional binary-radius filter is defined here. -/
@[expose] noncomputable def trial {A M : Type*} {N m : ℕ} (E : M → Fin N → A) (I : A → Fin m → Bool)
    (y : Fin N → Fin m → Bool) (R : ℝ) (D : (Fin N → A) → Finset M) (w : Fin N → A) :=
  (D w).filter fun c ↦ (errors I y (E c) : ℝ) ≤ R

/-- **Soundness of the union over repeated calls.**
For arbitrary outer and inner encoders, received binary blocks $y$, real bit budget $R$, and
any outer decoder $D$, every message in the union of $k$ validated trials has at most $R$
concatenated bit errors. This holds for every sequence of rounded words, not just with high
probability, and requires neither an agreement guarantee nor a size bound on $D$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, asks for a list decoder; absence of false positives after filtering and repetition is proved here. -/
theorem validated_sound {A M : Type*} [DecidableEq M] {N m k : ℕ} (E : M → Fin N → A)
    (I : A → Fin m → Bool) (y : Fin N → Fin m → Bool) (R : ℝ) (D : (Fin N → A) → Finset M)
    (w : Fin k → Fin N → A) {c : M} (h : c ∈ univ.biUnion fun i ↦ trial E I y R D (w i)) :
    (errors I y (E c) : ℝ) ≤ R := by
  obtain ⟨_, _, hh⟩ := mem_biUnion.mp h
  exact (mem_filter.mp hh).2

private noncomputable def mean {B : Type*} [Fintype B] (P : PMF B) (f : B → ℝ) :=
  ∑ b, (P b).toReal * f b

private lemma mass_sum {B : Type*} [Fintype B] (P : PMF B) : ∑ b, (P b).toReal = 1 := by
  have h := P.tsum_coe; rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun b _ ↦ P.apply_ne_top b), h, ENNReal.toReal_one]

/-- **Event probability under a PMF.**
For a PMF $P$ and a predicate $B$, this is the real mass of the event $B$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, suggests randomized rounding; the
real-valued event law is defined here. -/
noncomputable def prob {W : Type*} (P : PMF W) (B : W → Prop) : ℝ :=
  (P.toOuterMeasure {w | B w}).toReal

private lemma prob_sum {W : Type*} [Fintype W] (P : PMF W) (B : W → Prop) :
    open scoped Classical in prob P B = ∑ w, if B w then (P w).toReal else 0 := by
  rw [prob, PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
  · apply sum_congr rfl; intro w _; by_cases h : B w <;> simp [h]
  · intro w _; by_cases h : B w <;> simp [h, P.apply_ne_top]

/-- **Marginal law at a rounded coordinate.**
For a finite outer alphabet, under the independent word draw from $N$ lists, the probability of
symbol $x$ at position $j$ is its probability under that one list sampler, including the
deterministic empty case.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, suggests drawing each outer symbol; the marginal identity including empty lists is proved here. -/
theorem coord {A : Type*} [Fintype A] {N : ℕ} (S : Fin N → Finset A) (a₀ : A)
    (j : Fin N) (x : A) : prob (rounded S a₀) (fun w ↦ w j = x) =
      ((if h : (S j).Nonempty then PMF.uniformFinset (S j) h else PMF.pure a₀) x).toReal := by
  classical
  let p i := if h : (S i).Nonempty then PMF.uniformFinset (S i) h else PMF.pure a₀
  let f (i : Fin N) (a : A) := if i = j ∧ a ≠ x then (0 : ℝ) else (p i a).toReal
  have he (w : Fin N → A) : (if w j = x then ((rounded S a₀) w).toReal else 0) =
      ∏ i, f i (w i) := by
    by_cases h : w j = x
    · rw [ite_eq_left h, rounded, PMF.ofFintype_apply, ENNReal.toReal_prod]
      exact prod_congr rfl fun i _ ↦ by by_cases hi : i = j <;> simp [f, hi, h, p]
    · rw [ite_eq_right h, prod_eq_zero (mem_univ j) (by simp [f, h])]
  rw [prob_sum, sum_congr rfl (fun w _ ↦ he w), ← Fintype.prod_sum]
  have single (i : Fin N) : (∑ a, f i a) = if i = j then (p j x).toReal else 1 := by
    by_cases h : i = j
    · subst i; simp [f]
    · simp [f, h, mass_sum]
  simp only [single, prod_ite_eq', mem_univ, ite_true]; rfl

/-- **Expected agreements after rounding.** Fix a word $u$ on a finite alphabet with decidable
equality. Independently sample each nonempty list uniformly and use a designated fallback in
empty lists. If each list has size at most $\ell$ and $g$ positions list the true symbol, the
mean number of agreements is at least $g/\ell$ (with $0/0=0$).

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, hints at inner-list rounding; the expected agreement lower bound g/ℓ is proved here. -/
theorem agreement_mean {A : Type*} [Fintype A] [DecidableEq A] {N ℓ : ℕ} (S : Fin N → Finset A)
    (a₀ : A) (u : Fin N → A) (cap : ∀ i, (S i).card ≤ ℓ) :
    (univ.filter (fun i ↦ u i ∈ S i)).card / (ℓ : ℝ) ≤
      ∑ w, ((rounded S a₀) w).toReal * (univ.filter fun i ↦ w i = u i).card := by
  rw [← sum_boole, sum_div]
  simp_rw [← sum_boole, mul_sum]
  rw [sum_comm]
  apply sum_le_sum; intro i _
  have eq : (∑ w, ((rounded S a₀) w).toReal * (if w i = u i then 1 else 0)) =
      prob (rounded S a₀) (fun w ↦ w i = u i) := by
    rw [prob_sum]
    apply sum_congr rfl; intro w _; by_cases hw : w i = u i <;> simp [hw]
  rw [eq, coord]
  by_cases h : u i ∈ S i
  · have hi : (S i).Nonempty := ⟨_, h⟩
    rw [ite_eq_left h, dite_eq_left hi, PMF.uniformFinset_apply_of_mem hi h, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, one_div]
    exact inv_anti₀ (by exact_mod_cast hi.card_pos) (by exact_mod_cast cap i)
  · rw [ite_eq_right h, zero_div]; exact ENNReal.toReal_nonneg

private theorem threshold {W : Type*} [Fintype W] (P : PMF W) (X : W → ℝ) (B : W → Prop)
    {T N : ℝ} (h : T < N) (top : ∀ w, X w ≤ N) (good : ∀ w, T ≤ X w → B w) :
    (mean P X - T) / (N - T) ≤ prob P B := by
  classical
  rw [div_le_iff₀ (by linarith), prob_sum]
  have point (w) : (P w).toReal * X w ≤ (P w).toReal * T +
      (if B w then (P w).toReal else 0) * (N - T) := by
    by_cases hb : B w
    · simp only [hb, ite_true]
      nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := P w)) (sub_nonneg.mpr (top w))]
    · have ht := lt_of_not_ge (mt (good w) hb)
      simp only [hb, ite_false, zero_mul, add_zero]; gcongr
  have hh := sum_le_sum (s := univ) fun w _ ↦ point w
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, mass_sum, one_mul] at hh
  dsimp [mean]; linarith

/-- **Success probability for one validated outer call.** Let a fixed message have binary error
count at most $R$ over $N$ blocks. Suppose its true symbol lies in $g$ inner lists at radius
$r$, all of size at most $\ell$, over a finite alphabet with decidable equality. If $D$ includes
this message at every word with at least $T<N$ agreements, independent uniform rounding with
fixed fallback returns it after validation with probability at least $(g/\ell-T)/(N-T)$, using
real division.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, asks for decoding with β<α/ℓ; the one-call bound (g/ℓ−T)/(N−T) for T<N is proved here. -/
theorem one_call {A M : Type*} [Fintype A] [DecidableEq A] {N m ℓ : ℕ} (E : M → Fin N → A)
    (I : A → Fin m → Bool) (y : Fin N → Fin m → Bool) (a₀ : A) (r R T : ℝ)
    (D : (Fin N → A) → Finset M) (c : M) (hc : (errors I y (E c) : ℝ) ≤ R)
    (ht : T < N) (cap : ∀ i, (innerList I (y i) r).card ≤ ℓ)
    (oracle : ∀ w, T ≤ ((univ.filter fun i ↦ w i = E c i).card : ℝ) → c ∈ D w) :
    let S i := innerList I (y i) r
    let g := (univ.filter (fun i ↦ E c i ∈ S i)).card
    (g / (ℓ : ℝ) - T) / (N - T) ≤ prob (rounded S a₀) (fun w ↦ c ∈ trial E I y R D w) := by
  intro S g
  apply le_trans _ (threshold _ (fun w ↦ ((univ.filter fun i ↦ w i = E c i).card : ℝ)) _ ht
    (fun w ↦ by
      exact_mod_cast (univ.filter _ : Finset (Fin N)).card_le_univ.trans_eq (Fintype.card_fin N))
    (fun w hw ↦ mem_filter.mpr ⟨oracle w hw, hc⟩))
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact sub_le_sub_right (agreement_mean S a₀ (E c) cap) _

/-- **Many hit blocks at the binary decoding radius.**
For a finite outer alphabet, with $m>0$ and $\alpha>0$, suppose the received $N$ blocks have at
most $(1/2-2\alpha)Nm$ errors against the concatenation of $u$ with inner encoder $I$. Then at
least $\alpha N$ of the inner lists at radius $(1/2-\alpha)m$ contain the true outer symbol.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, suggests counting correctly list-decoded blocks; the explicit αN estimate at binary error 1/2−2α is proved here. -/
theorem hit_blocks {A : Type*} [Fintype A] [DecidableEq A] {N m : ℕ} (hm : 0 < m)
    (I : A → Fin m → Bool) (y : Fin N → Fin m → Bool) (u : Fin N → A) {α : ℝ} (hα : 0 < α)
    (close : (errors I y u : ℝ) ≤ (1 / 2 - 2 * α) * N * m) :
    α * N ≤ ((univ.filter fun i ↦ u i ∈ innerList I (y i) ((1 / 2 - α) * m)).card : ℝ) := by
  let r := (1 / 2 - α) * (m : ℝ)
  let g (i : Fin N) : ℝ := if u i ∈ innerList I (y i) r then 1 else 0
  have h (i : Fin N) : r - g i * m ≤ (hammingDist (I (u i)) (y i) : ℝ) := by
    by_cases hi : u i ∈ innerList I (y i) r
    · simp only [g, hi, ite_true, one_mul]; dsimp [r]
      nlinarith only [Nat.cast_nonneg (hammingDist (I (u i)) (y i)) (α := ℝ),
        Nat.cast_nonneg m (α := ℝ), mul_nonneg hα.le (Nat.cast_nonneg m (α := ℝ))]
    · have hb : r < (hammingDist (I (u i)) (y i) : ℝ) := by simpa [innerList] using hi
      simp [g, hi, hb.le]
  have hh := sum_le_sum (s := univ) fun i _ ↦ h i
  rw [sum_sub_distrib, ← sum_mul (f := g), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    show ∑ i, g i = ((univ.filter fun i ↦ u i ∈ innerList I (y i) r).card : ℝ) from
      sum_boole _ _] at hh
  simp only [errors, Nat.cast_sum] at close
  dsimp [r] at hh
  apply (mul_le_mul_iff_left₀ (show 0 < (m : ℝ) by exact_mod_cast hm)).mp
  nlinarith only [hh, close]

/-- **Uniform success slack for binary concatenation.**
For a finite outer alphabet, take positive block sizes $N,m$, $0<\alpha\le1/4$, a positive integer
$\ell$, and $\beta<\alpha/\ell$. Suppose the inner lists of the received blocks at radius
$(1/2-\alpha)m$ have size at most $\ell$. The ordinary outer oracle must include every message
agreeing on at least $\beta N$ rounded symbols. For each message within $(1/2-2\alpha)Nm$ binary
errors, independently round its received blocks' inner lists at radius $(1/2-\alpha)m$, using the
specified fallback. Its inclusion probability after validation is at least the strictly positive
number $(\alpha/\ell-\beta)/(1-\beta)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, asks for decoding at 1/2−2α; the finite success bound (α/ℓ−β)/(1−β) is proved here for 0<α≤1/4 and β<α/ℓ. -/
theorem binary_success {A M : Type*} [Fintype A] [DecidableEq A] {N m ℓ : ℕ} (hN : 0 < N)
    (hm : 0 < m) (hℓ : 0 < ℓ) {α β : ℝ} (hα : 0 < α) (ha : α ≤ 1 / 4) (hb : β < α / ℓ)
    (E : M → Fin N → A) (I : A → Fin m → Bool) (y : Fin N → Fin m → Bool) (a₀ : A)
    (D : (Fin N → A) → Finset M)
    (oracle : ∀ w c, β * N ≤ ((univ.filter fun i ↦ w i = E c i).card : ℝ)
      → c ∈ D w) (cap : ∀ i, (innerList I (y i) ((1 / 2 - α) * m)).card ≤ ℓ) (c : M)
    (hc : (errors I y (E c) : ℝ) ≤ (1 / 2 - 2 * α) * N * m) :
    let ε := (α / ℓ - β) / (1 - β)
    0 < ε ∧ ε ≤ prob (rounded (fun i ↦ innerList I (y i) ((1 / 2 - α) * m)) a₀)
      (fun w ↦ c ∈ trial E I y ((1 / 2 - 2 * α) * N * m) D w) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hb1 : β < 1 := lt_trans hb (by apply (div_lt_iff₀ (by linarith)).mpr; linarith)
  refine ⟨div_pos (by linarith) (by linarith), ?_⟩
  have hs := one_call E I y a₀ ((1 / 2 - α) * m) _ (β * N) D c hc (by nlinarith) cap
    (fun w ↦ oracle w c)
  apply le_trans _ hs
  have hhit := hit_blocks hm I y (E c) hα hc
  calc _ = ((α * N) / ℓ - β * N) / (N - β * N) := by field_simp
       _ ≤ _ := by gcongr; nlinarith

private lemma total_prob {W : Type*} [Finite W] (P : PMF W) (B : W → Prop) :
    prob P (fun w ↦ ¬ B w) + prob P B = 1 := by
  classical
  let := Fintype.ofFinite W
  simp only [prob_sum, ← sum_add_distrib, ← mass_sum P]
  refine sum_congr rfl fun w _ ↦ ?_; by_cases h : B w <;> simp [h]

/-- **Repeated independent trials miss a message with exponentially small probability.**
Given any finite trial source $P$ and list output function $T$, make $k$ independent draws
and take their union. If a particular message has one-trial success probability at least
$\varepsilon$, the probability of missing it in the union is at most $(1-\varepsilon)^k$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, asks for randomized decoding; the per-message miss bound (1−ε)^k for independent trials is proved here. -/
theorem repeated_miss {W M : Type*} [Fintype W] [DecidableEq M] (P : PMF W) (T : W → Finset M)
    (c : M) (k : ℕ) {ε : ℝ} (hs : ε ≤ prob P (fun w ↦ c ∈ T w)) :
    prob (P.iidTuple k) (fun J ↦ c ∉ univ.biUnion (fun i ↦ T (J i))) ≤ (1 - ε) ^ k := by
  classical
  let g w : ℝ := if c ∉ T w then (P w).toReal else 0
  have elem (J : Fin k → W) : (if c ∉ univ.biUnion (fun i ↦ T (J i)) then
      ((P.iidTuple k) J).toReal else 0) = ∏ i, g (J i) := by
    by_cases h : ∀ i, c ∉ T (J i)
    · have hh : c ∉ univ.biUnion (fun i ↦ T (J i)) := by simpa using h
      simp [hh, g, h, ENNReal.toReal_prod]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [ite_eq_right (not_not_intro (mem_biUnion.mpr ⟨i, mem_univ _, not_not.mp hi⟩)),
        prod_eq_zero (mem_univ i) (by simp [g, not_not.mp hi])]
  calc _ = ∑ J : Fin k → W, ∏ i, g (J i) := by
         rw [prob_sum]; refine sum_congr rfl fun J _ ↦ ?_
         by_cases h : c ∈ univ.biUnion (fun i ↦ T (J i)) <;> simpa [h] using elem J
       _ ≤ _ := ?_
  rw [← Fintype.sum_pow]
  have hg : ∑ w, g w = prob P (fun w ↦ c ∉ T w) := by
    rw [prob_sum]; refine sum_congr rfl fun w _ ↦ ?_; by_cases h : c ∈ T w <;> simp [g, h]
  rw [hg]; apply pow_le_pow_left₀ ENNReal.toReal_nonneg
  change prob P (fun w ↦ c ∉ T w) ≤ 1 - ε
  have hh : prob P (fun w ↦ c ∉ T w) + prob P (fun w ↦ c ∈ T w) = 1 := total_prob P _
  linarith

/-- **Bound on all eligible messages.** Let $P$ be a probability mass function on a finite trial
space. Each trial returns at most $L$ messages. If every member of a finite set $C$ appears with
probability at least $\varepsilon>0$, then $|C|\le L/\varepsilon$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, asks for a small list; the finite L/ε bound from per-candidate success ε>0 is proved here. -/
theorem candidate_count {W M : Type*} [Finite W] (P : PMF W) (T : W → Finset M) (C : Finset M)
    {ε : ℝ} (hε : 0 < ε) {L : ℕ} (cap : ∀ w, (T w).card ≤ L)
    (hit : ∀ c ∈ C, ε ≤ prob P (fun w ↦ c ∈ T w)) : (C.card : ℝ) ≤ L / ε := by
  classical
  let := Fintype.ofFinite W
  rw [le_div_iff₀ hε]
  calc _ = ∑ _c ∈ C, ε := by simp
       _ ≤ ∑ c ∈ C, prob P (fun w ↦ c ∈ T w) := sum_le_sum hit
       _ = ∑ w, (P w).toReal * ((C.filter fun c ↦ c ∈ T w).card : ℝ) := by
         simp only [prob_sum, sum_comm (s := C) (t := univ), ← sum_boole, mul_sum, mul_ite,
           mul_one, mul_zero]
         refine sum_congr rfl fun w _ ↦ sum_congr rfl fun c _ ↦ ?_
         by_cases h : c ∈ T w <;> simp [h]
       _ ≤ ∑ w, (P w).toReal * L := sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
         (by exact_mod_cast (card_le_card (show C.filter (fun c ↦ c ∈ T w) ⊆ T w from
           fun c hc ↦ (mem_filter.mp hc).2)).trans (cap w)) ENNReal.toReal_nonneg
       _ = _ := by rw [← sum_mul, mass_sum, one_mul]

/-- **Simultaneous completeness after independent outer calls.**
For finite trial law $P$, finite candidate set $C$, and list function $T$, suppose every
candidate is returned in one call with probability at least $\varepsilon$. After $k$ independent
calls the chance that their union omits any member of $C$ is at most $|C|(1-\varepsilon)^k$.
No independence between different messages' successes in the same call is required.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, suggests random rounding; the simultaneous miss bound for a finite candidate set is proved here. -/
theorem batch_incomplete {W M : Type*} [Fintype W] [DecidableEq M] (P : PMF W)
    (T : W → Finset M) (C : Finset M) {ε : ℝ} (hit : ∀ c ∈ C, ε ≤ prob P (fun w ↦ c ∈ T w))
    (k : ℕ) : prob (P.iidTuple k) (fun J ↦ ¬ C ⊆ univ.biUnion (fun i ↦ T (J i))) ≤
      C.card * (1 - ε) ^ k := by
  classical
  let Q := P.iidTuple k
  let U (J : Fin k → W) := univ.biUnion fun i ↦ T (J i)
  calc _ ≤ ∑ c ∈ C, prob Q (fun J ↦ c ∉ U J) := by
         simp only [prob_sum]; rw [sum_comm (s := C) (t := univ)]
         apply sum_le_sum; intro J _
         by_cases h : C ⊆ U J
         · rw [ite_eq_right (not_not_intro h)]; exact sum_nonneg fun _ _ ↦ by split <;> positivity
         · obtain ⟨c, hc, hu⟩ := Finset.not_subset.mp h
           rw [ite_eq_left h]
           let Z (v : M) := @ite ℝ (v ∉ U J) (Classical.propDecidable _) (Q J).toReal 0
           change (Q J).toReal ≤ ∑ v ∈ C, Z v
           calc _ = Z c := (ite_eq_left hu).symm
                _ ≤ _ := single_le_sum (f := Z) (fun _ _ ↦ by dsimp [Z]; split <;> positivity) hc
       _ ≤ ∑ _c ∈ C, (1 - ε) ^ k := sum_le_sum fun c hc ↦ repeated_miss P T c k (hit c hc)
       _ = _ := by simp

/-- **Size of the full binary-distance list.**
For finite message and outer symbol alphabets, take $N,m,\ell>0$ and $0<\alpha\le1/4$,
$\beta<\alpha/\ell$. Suppose the inner lists at radius $(1/2-\alpha)m$ have size at most
$\ell$ and the ordinary outer list at agreement $\beta N$ has size at most $L$. The total
number of messages within $(1/2-2\alpha)Nm$ bit errors of $y$ is bounded by $L/\varepsilon$,
where $\varepsilon=(\alpha/\ell-\beta)/(1-\beta)$. This count does not depend on the draws.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.2(1), p. 298, asks for efficient concatenated decoding; the oracle-based total list cap L(1−β)/(α/ℓ−β) is proved here, not running time. -/
theorem binary_list_size {A M : Type*} [Fintype A] [DecidableEq A] [Fintype M] {N m ℓ L : ℕ}
    (hN : 0 < N) (hm : 0 < m) (hℓ : 0 < ℓ) {α β : ℝ} (hα : 0 < α) (ha : α ≤ 1 / 4)
    (hb : β < α / ℓ) (E : M → Fin N → A) (I : A → Fin m → Bool) (y : Fin N → Fin m → Bool)
    (a₀ : A) (D : (Fin N → A) → Finset M) (hD : ∀ w, (D w).card ≤ L)
    (oracle : ∀ w c, β * N ≤ ((univ.filter fun i ↦ w i = E c i).card : ℝ) → c ∈ D w)
    (cap : ∀ i, (innerList I (y i) ((1 / 2 - α) * m)).card ≤ ℓ) :
    let R := (1 / 2 - 2 * α) * N * m
    let ε := (α / ℓ - β) / (1 - β)
    ((univ.filter fun c ↦ (errors I y (E c) : ℝ) ≤ R).card : ℝ) ≤ L / ε := by
  intro R ε
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hb1 : β < 1 := lt_trans hb (by apply (div_lt_iff₀ (by linarith)).mpr; linarith)
  apply candidate_count (rounded (fun i ↦ innerList I (y i) ((1 / 2 - α) * m)) a₀) (trial E I y R D)
    _ (div_pos (by linarith) (by linarith)) (fun w ↦
      (card_le_card (filter_subset _ _)).trans (hD w))
  intro c hc
  exact (binary_success hN hm hℓ hα ha hb E I y a₀ D oracle cap c (mem_filter.mp hc).2).2

end Cslib.CodingTheory.RoundedLists
