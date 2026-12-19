/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.FiniteStatisticalDistance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph tests for strong extraction and list decoding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.25, pp. 187–188;
The source gives both implications; here the forward list bound is strict and the general
converse gives 2(M−1)ε rather than the stated Mε. -/

public section

namespace InformationTheory.StrongListAgreement

open Finset

variable {X D Y : Type*} [Fintype X] [Fintype D] [Fintype Y] [DecidableEq Y]

/-- **Agreement of a label with a received word.**
For a table $E$ on labels and a nonempty finite coordinate domain, count equality with the
received word $r$ over uniform coordinates. Coincident codewords from distinct labels still
represent different list candidates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.25(1), p. 187;
The source regards a seed as a code coordinate; here agreement is the fraction of coordinates
matching a specified word. -/
@[expose] noncomputable def agreement (E : X → D → Y) (r : D → Y) (x : X) : ℝ :=
  ((univ.filter fun d ↦ E x d = r d).card : ℝ) / Fintype.card D

/-- **Agreement lists with a strict cutoff.**
For output size $M$, finite nonempty coordinate and output alphabets, include just the
labels with agreement greater than $1/M+e$. Equality at the cutoff does not qualify.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.25(1), p. 187;
The source uses list radius 1−1/M−ε; here lists count labels with agreement strictly above
1/M+ε, even for coincident codewords. -/
@[expose] noncomputable def candidates (E : X → D → Y) (e : ℝ) (r : D → Y) :=
  univ.filter fun x ↦ 1 / (Fintype.card Y : ℝ) + e < agreement E r x

/-- **Coordinate output masses.**
Given a nonnegative source mass table $w$ summing to one, the distribution at coordinate
$d$ assigns $y$ the sum of the masses of labels outputting $y$ at $d$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proof of Proposition 6.25(2), p. 187;
The proof fixes a seed and considers the output distribution; here each symbol mass is a finite
sum over its input fiber. -/
@[expose] noncomputable def mass (E : X → D → Y) (w : X → ℝ) (d : D) (y : Y) :=
  ∑ x, if E x d = y then w x else 0

/-- **Seed-retaining statistical distance.**
For label weights $w$ on a finite label type and nonempty finite types $D$ and $Y$, sample
$d$ uniformly from $D$ independently of the label. Form the joint mass of $(d,y)$ as
$1/|D|$ times the conditional mass of $y$ at $d$
(`sharedMass`). The distance is the half-$\ell_1$ distance `MarkovMixing.tvDist` between this
joint mass and the uniform mass $1/(|D|M)$ on $D\times Y$, where $M=|Y|$. When $w$ is
nonnegative and sums to one, both joint masses are probability laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.25(2), pp. 187–188;
The comparison retains the seed; here distance is half the absolute-mass sum on the seed–symbol
product. -/
@[expose] noncomputable def distance (E : X → D → Y) (w : X → ℝ) :=
  MathlibExt.Probability.MarkovMixing.tvDist
    (MathlibExt.Probability.FiniteStatisticalDistance.sharedMass
      (fun _ : D ↦ 1 / (Fintype.card D : ℝ)) (mass E w))
    (MathlibExt.Probability.FiniteStatisticalDistance.sharedMass
      (fun _ : D ↦ 1 / (Fintype.card D : ℝ)) (fun _ (_ : Y) ↦ 1 / (Fintype.card Y : ℝ)))

/-- **Strong extraction with a source cap.**
For every nonnegative source on the finite label type summing to one and assigning each
label at most $b$, the seed-retaining distance is at most $e$. The seed is independent and
uniform on a nonempty finite coordinate type, and the output alphabet is nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.25, p. 187;
The book assumes min-entropy k; here the strong guarantee quantifies over finite mass tables
with a real atom cap, 2⁻ᵏ in that setting. -/
abbrev Strong (E : X → D → Y) (b e : ℝ) := ∀ w : X → ℝ, (∀ x, 0 ≤ w x ∧ w x ≤ b) →
  ∑ x, w x = 1 → distance E w ≤ e

private noncomputable abbrev bias (E : X → D → Y) (w : X → ℝ) (d : D) (y : Y) :=
  mass E w d y - 1 / (Fintype.card Y : ℝ)

/-- **Strong distance as a mean of conditional distances.**
For nonempty finite $D,Y$ and any label weights $w$ (no sign or normalization assumption),
the seed-retaining distance equals the average over seeds $d$ of half the $\ell_1$ distance
between the conditional masses $y\mapsto$ `mass E w d y` and the constant $1/M$. The finite
sum formula also uses Lean's convention for division by zero on empty types.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proof of Proposition 6.25(2), p. 187;
The proof averages conditional distances over seeds; the identity is proved here as a finite
sum. -/
theorem distance_eq (E : X → D → Y) (w : X → ℝ) : distance E w =
    (∑ d, (∑ y, |mass E w d y - 1 / (Fintype.card Y : ℝ)|) / 2) / (Fintype.card D : ℝ) := by
  rw [distance, MathlibExt.Probability.FiniteStatisticalDistance.tvDist_sharedMass
    (fun _ ↦ by positivity), ← mul_sum, sum_div]
  simp only [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  rw [one_div_mul_eq_div, sum_div]

private lemma graph [Nonempty D] (E : X → D → Y) (w : X → ℝ) (r : D → Y) :
    ∑ x, w x * agreement E r x - 1 / (Fintype.card Y : ℝ) =
      (∑ d, bias E w d (r d)) / Fintype.card D := by
  have hd : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [agreement, ← mul_div_assoc, ← sum_div, bias, sum_sub_distrib, mass]
  rw [sum_comm (f := fun d (x : X) ↦ if E x d = r d then w x else 0)]
  simp only [← sum_filter, sum_const, nsmul_eq_mul, card_univ]
  rw [sub_div, mul_div_assoc (Fintype.card D : ℝ), mul_div_cancel_left₀ _ hd]
  congr 2; apply sum_congr rfl; intro x _; ring

/-- **Graph masses of a received word.**
For finite label, seed and symbol types, with the seed type $D$ nonempty, and any label weights
$w$, the graph of $r:D\to Y$ is the set of pairs $(d,r(d))$. Its total joint weight, the sum
over seeds of `mass E w d (r d)`$/|D|$, equals the weighted agreement
$\sum_x w(x)\,$`agreement E r x`; its mass under the uniform law on $D\times Y$ is $1/M$.
When $w$ is nonnegative and sums to one, the first quantity is the probability of the graph
under the extracted joint law; in general it is a weighted sum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proof of Proposition 6.25, pp. 187–188;
The word graph tests agreement; here its two masses are computed explicitly, with linearity in
unnormalized source weights on the extracted side. -/
theorem graph_masses [Nonempty D] (E : X → D → Y) (w : X → ℝ) (r : D → Y) :
    (∑ p : D × Y, if p.2 = r p.1 then mass E w p.1 p.2 / Fintype.card D else 0) =
      ∑ x, w x * agreement E r x ∧
    (∑ p : D × Y, if p.2 = r p.1 then (1 / (Fintype.card Y : ℝ)) / Fintype.card D else 0) =
      1 / (Fintype.card Y : ℝ) := by
  have hd : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := graph E w r
  simp only [bias, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hd, sub_left_inj] at h
  constructor
  · simpa only [Fintype.sum_prod_type, Fintype.sum_ite_eq', ← sum_div] using h.symm
  · simpa [Fintype.sum_prod_type] using
      (mul_div_cancel₀ (1 / (Fintype.card Y : ℝ)) hd)

omit [DecidableEq Y] in
private lemma half_eq {v : Y → ℝ} (h : ∑ y, v y = 0) : (∑ y, |v y|) / 2 = ∑ y, max (v y) 0 := by
  have he y : |v y| = 2 * max (v y) 0 - v y := by
    rcases le_total (v y) 0 with hl | hl
    · rw [abs_of_nonpos hl, max_eq_right hl]; ring
    · rw [abs_of_nonneg hl, max_eq_left hl]; ring
  simp_rw [he]; rw [sum_sub_distrib, h, sub_zero,← mul_sum]; ring

omit [DecidableEq Y] in
/-- **Conditional distance controlled by the most likely symbol.**
For a nonempty $M$-symbol alphabet and any mass vector $p$ of total mass one, choose a
symbol $z$ of greatest mass. Its excess over $1/M$ is at most the half-$\ell_1$ distance
from uniform, which in turn is at most $(M-1)$ times that excess. For $M=2$ the inequalities
coincide. Subtraction in the factor is real subtraction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proof of Proposition 6.25(2), pp. 187–188;
The proof compares distance with the largest atom excess; the two-sided comparison with upper
factor M−1 is proved here. -/
theorem coordinate_bound [Nonempty Y] (p : Y → ℝ) (hp : ∑ y, p y = 1) (z : Y)
    (hz : ∀ y, p y ≤ p z) :
    let v y := p y - 1 / (Fintype.card Y : ℝ)
    v z ≤ (∑ y, |v y|) / 2 ∧ (∑ y, |v y|) / 2 ≤ ((Fintype.card Y : ℝ) - 1) * v z := by
  classical
  intro v
  have hsum : ∑ y, v y = 0 := by simp [v, sum_sub_distrib, hp, Fintype.card_ne_zero]
  have hmax y : v y ≤ v z := sub_le_sub_right (hz y) _
  have hn : 0 ≤ v z := by
    by_contra! h
    have hh := sum_lt_sum_of_nonempty (s := (univ : Finset Y)) univ_nonempty
      (fun y _ ↦ (hmax y).trans_lt h)
    simp [hsum] at hh
  obtain ⟨l, hl⟩ : ∃ l, v l ≤ 0 := by
    by_contra! h; have hh := sum_pos (s := (univ : Finset Y)) (fun y _ ↦ h y) univ_nonempty
    linarith
  rw [half_eq hsum]
  refine ⟨(le_max_left ..).trans (single_le_sum (fun y _ ↦ le_max_right (v y) 0) (mem_univ z)), ?_⟩
  rw [← sum_erase_add _ _ (mem_univ l), max_eq_right hl, add_zero]
  have hh := sum_le_sum (s := univ.erase l) (fun y _ ↦ max_le (hmax y) hn)
  simpa [card_erase_of_mem (mem_univ l), Nat.cast_sub Fintype.card_pos] using hh

/-- **Graph advantage and strong extraction error.**
For nonempty finite seed and symbol types and label weights $w$ summing to one (no sign
assumption), every received word $r$ has weighted agreement $\sum_x w(x)\,$`agreement E r x`
at most $1/M$ plus `distance E w`, and some received word $r$ has `distance E w` at most
$(M-1)\cdot(\text{weighted agreement}-1/M)$. When $w$ is also nonnegative, these weighted
agreements are the probabilities of the graphs under the extracted joint law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proof of Proposition 6.25(2), pp. 187–188;
The proof chooses a most frequent symbol per seed; here all graph advantages are lower bounds
and a maximizing graph gives the M−1 comparison. -/
-- The proof takes `r d` to be a symbol of greatest mass at each seed `d`.
theorem graph_bounds [Nonempty D] [Nonempty Y] (E : X → D → Y) (w : X → ℝ) (hw : ∑ x, w x = 1) :
    (∀ r, ∑ x, w x * agreement E r x - 1 / (Fintype.card Y : ℝ) ≤ distance E w) ∧
    ∃ r, distance E w ≤ ((Fintype.card Y : ℝ) - 1) *
      (∑ x, w x * agreement E r x - 1 / (Fintype.card Y : ℝ)) := by
  classical
  choose z hz using (fun d ↦ exists_max_image (univ : Finset Y) (mass E w d) univ_nonempty)
  have hm d : ∑ y, mass E w d y = 1 := by unfold mass; rw [sum_comm]; simp [hw]
  have hc d := coordinate_bound (mass E w d) (hm d) (z d) (fun y ↦ (hz d).2 y (mem_univ y))
  constructor
  · intro r; rw [graph, distance_eq]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sum_le_sum fun d _ ↦ (sub_le_sub_right ((hz d).2 (r d) (mem_univ _)) _).trans (hc d).1
  · refine ⟨z, ?_⟩; rw [graph, distance_eq,← mul_div_assoc, mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun d _ ↦ (hc d).2) (Nat.cast_nonneg _)

/-- **Strict agreement and strict Hamming radius.**
For a nonempty finite coordinate set, a label lies in the agreement list exactly when its
relative Hamming distance to the received word is strictly less than $1-1/M-e$, where $M$
is the output size. This statement does not count a tie at the threshold.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.25(1), p. 187;
The source states a list radius; the equivalence between the strict radius and strict agreement
tests is proved here. -/
theorem mem_iff_distance [Nonempty D] (E : X → D → Y) (e : ℝ) (r : D → Y) (x : X) :
    x ∈ candidates E e r ↔
      (hammingDist (E x) r : ℝ) / Fintype.card D < 1 - 1 / (Fintype.card Y : ℝ) - e := by
  have hd : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := card_filter_add_card_filter_not (s := (univ : Finset D)) (fun d ↦ E x d = r d)
  have hc : ((univ.filter fun d ↦ E x d = r d).card : ℝ) + hammingDist (E x) r =
      Fintype.card D := by
    exact_mod_cast h
  have heq : agreement E r x + (hammingDist (E x) r : ℝ) / Fintype.card D = 1 := by
    rw [agreement, ← add_div, hc, div_self hd]
  rw [candidates, mem_filter]; simp only [mem_univ, true_and]; constructor <;> intro h <;> linarith

/-- **Strong extraction bounds every received-word list.**
Let $K>0$ and suppose the table is a strong extractor with source cap $1/K$ and error $e$,
with nonempty finite coordinates and output alphabet. For each received word, strictly fewer
than $K$ labels agree on more than a $1/M+e$ fraction of coordinates. Uniform mass on a
larger list would make its graph distinguish the joint law from uniform.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.25(1), p. 187;
The source concludes list size at most K; for a strict cutoff the uniform-on-list argument gives
fewer than K labels at cap 1/K. -/
theorem list_of_strong [Nonempty D] [Nonempty Y] (E : X → D → Y) {K : ℕ} (hK : 0 < K)
    {e : ℝ} (h : Strong E (1 / (K : ℝ)) e) (r : D → Y) : (candidates E e r).card < K := by
  classical
  let S := candidates E e r
  by_contra! hbig
  have hs : S.Nonempty := card_pos.mp (hK.trans_le hbig)
  have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  let w (x : X) : ℝ := if x ∈ S then 1 / S.card else 0
  have hw x : 0 ≤ w x ∧ w x ≤ 1 / (K : ℝ) := by
    dsimp [w]; split_ifs
    · exact ⟨by positivity, one_div_le_one_div_of_le (Nat.cast_pos.mpr hK) (by exact_mod_cast hbig)⟩
    · exact ⟨le_rfl, by positivity⟩
  have hn : ∑ x, w x = 1 := by simp [w, hpos.ne']
  have ht := ((graph_bounds E w hn).1 r).trans (h w hw hn)
  have hex : ∑ x, w x * agreement E r x = (∑ x ∈ S, agreement E r x) / S.card := by
    simp [w, ite_mul, div_eq_inv_mul, ← mul_sum]
  rw [hex] at ht
  have hlt := sum_lt_sum_of_nonempty hs (fun x hx ↦ (mem_filter.mp hx).2 :
    ∀ x ∈ S, 1 / (Fintype.card Y : ℝ) + e < agreement E r x)
  simp only [sum_const, nsmul_eq_mul] at hlt
  have hh := (lt_div_iff₀ hpos).mpr (by simpa only [mul_comm] using hlt :
    (1 / (Fintype.card Y : ℝ) + e) * S.card < ∑ x ∈ S, agreement E r x)
  linarith

omit [Fintype X] [Fintype Y] in
private lemma agree_le_one [Nonempty D] (E : X → D → Y) (r : D → Y) (x : X) :
    agreement E r x ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr; exact_mod_cast card_le_univ _

/-- **Strong error from a uniform list bound.**
Over nonempty finite seed and symbol types, suppose every received word has at most $K$ labels
with agreement strictly above $t=1/M+e$. Then for any cap $b\ge0$, every source that is
nonnegative, sums to one (a probability law) and gives each label mass at most $b$ has
distance at most $(M-1)(e+\max(0,1-t)bK)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.25(2), pp. 187–188;
The source states Mε at cap ε/K; here arbitrary cap b gives (M−1)(ε+max(0,1−1/M−ε)bK). -/
theorem strong_of_lists [Nonempty D] [Nonempty Y] (E : X → D → Y) {K : ℕ} {e b : ℝ} (hb : 0 ≤ b)
    (hl : ∀ r, (candidates E e r).card ≤ K) :
    Strong E b (((Fintype.card Y : ℝ) - 1) *
      (e + max 0 (1 - (1 / (Fintype.card Y : ℝ) + e)) * b * K)) := by
  classical
  intro w hw hn
  obtain ⟨r, hr⟩ := (graph_bounds E w hn).2
  apply hr.trans
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos))
  let S := candidates E e r
  let t := 1 / (Fintype.card Y : ℝ) + e
  let a := max 0 (1 - t)
  have hpos : 0 ≤ a := le_max_left ..
  have hrow x : agreement E r x ≤ t + (if x ∈ S then a else 0) := by
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]; linarith [agree_le_one E r x, show 1 - t ≤ a from le_max_right ..]
    · rw [ite_eq_right hx, add_zero]; apply le_of_not_gt
      exact fun hh ↦ hx (mem_filter.mpr ⟨mem_univ _, hh⟩)
  have hh := sum_le_sum (s := univ) fun x _ ↦ mul_le_mul_of_nonneg_left (hrow x) (hw x).1
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, ← sum_filter, ← sum_mul,
    hn, one_mul] at hh
  rw [show univ.filter (fun x ↦ x ∈ S) = S by ext x; simp] at hh
  have hm : ∑ x ∈ S, w x ≤ b * K := by
    have h := sum_le_sum (s := S) fun x _ ↦ (hw x).2
    simp only [sum_const, nsmul_eq_mul] at h
    exact h.trans (by rw [mul_comm b]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl r) hb)
  have hh' := mul_le_mul_of_nonneg_right hm hpos
  change _ ≤ e + a * b * K; dsimp [t] at hh; nlinarith only [hh, hh']

/-- **Converse at the shifted entropy cap.**
For $K>0$, $e\ge0$ and nonempty finite seed and symbol types, suppose every received word has
at most $K$ labels with agreement strictly above $1/M+e$. Then every source that is
nonnegative, sums to one (a probability law) and gives each label mass at most $e/K$ has
distance at most $2(M-1)e$. For $e>0$ the cap $e/K$ is the atom cap of min-entropy
$\log_2 K+\log_2(1/e)$; for $e=0$ the cap is $0$, no source summing to one meets it, and the
statement is vacuous.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.25(2), pp. 187–188;
The source states error Mε after adding log₂(1/ε) entropy bits; at the same cap ε/K the weaker
general error 2(M−1)ε is proved here. -/
theorem shifted_cap [Nonempty D] [Nonempty Y] (E : X → D → Y) {K : ℕ} (hK : 0 < K)
    {e : ℝ} (he : 0 ≤ e) (hl : ∀ r, (candidates E e r).card ≤ K) :
    Strong E (e / K) (2 * ((Fintype.card Y : ℝ) - 1) * e) := by
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have H := strong_of_lists E (b := e / K) (div_nonneg he hk.le) hl
  have ha : max 0 (1 - (1 / (Fintype.card Y : ℝ) + e)) ≤ 1 := max_le zero_le_one (by
    linarith [show (0 : ℝ) ≤ 1 / (Fintype.card Y : ℝ) by positivity])
  have hm : 0 ≤ (Fintype.card Y : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos)
  intro w hw hn; apply (H w hw hn).trans
  rw [mul_assoc _ (e / K), div_mul_cancel₀ _ hk.ne']
  nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha he) hm]

/-- **Exact binary graph advantage.**
For a nonempty finite seed type, binary outputs, and label weights $w$ summing to one (no sign
assumption), some received word $r$ has weighted agreement minus $1/2$ exactly equal to
`distance E w`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proof of Proposition 6.25(2), pp. 187–188;
The proof uses the graph of coordinatewise maximizers; here its advantage is shown to equal
strong distance for binary symbols. -/
theorem binary_exact [Nonempty D] (E : X → D → Bool) (w : X → ℝ) (hw : ∑ x, w x = 1) :
    ∃ r, distance E w = ∑ x, w x * agreement E r x - 1 / 2 := by
  obtain ⟨h, r, hr⟩ := graph_bounds E w hw
  refine ⟨r, le_antisymm ?_ ?_⟩
  · norm_num at hr ⊢; exact hr
  · simpa using h r

/-- **Binary converse with the bounded-agreement refinement.**
For finite label and seed types, the seed type nonempty, $0\le e\le1/2$ and $K>0$, suppose no
binary received word has more than $K$ labels of agreement strictly above $1/2+e$. Then every
source that is nonnegative, sums to one (a probability law) and gives each label mass at most
$e/K$ has distance at most $(3/2-e)e$. For $e>0$ the cap $e/K$ is the atom cap of min-entropy
$\log_2 K+\log_2(1/e)$; for $e=0$ no source summing to one meets the cap $0$ and the statement
is vacuous.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.25(2), pp. 187–188;
The stated error specializes to 2ε for binary symbols; here bounded agreement improves it to
(3/2−ε)ε when 0≤ε≤1/2. -/
theorem binary_converse [Nonempty D] (E : X → D → Bool) {K : ℕ} (hk : 0 < K)
    {e : ℝ} (he : e ∈ Set.Icc 0 (1 / 2)) (hl : ∀ r, (candidates E e r).card ≤ K) :
    Strong E (e / K) ((3 / 2 - e) * e) := by
  have hk' : 0 < (K : ℝ) := Nat.cast_pos.mpr hk
  have h := strong_of_lists E (b := e / K) (div_nonneg he.1 hk'.le) hl
  intro w hw hn; apply (h w hw hn).trans_eq
  rw [mul_assoc _ (e / K), div_mul_cancel₀ _ hk'.ne']
  norm_num only [Fintype.card_bool, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
  rw [max_eq_right (by linarith [he.2])]; ring

end InformationTheory.StrongListAgreement
