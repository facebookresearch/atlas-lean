/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A Johnson list bound for arbitrary symbol reliabilities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10, pp. 137–138.
Vadhan states an asymptotic Johnson bound for a hard received word, with separate large- and
binary-alphabet forms; his chapter notes (p. 164) point to V. Guruswami and M. Sudan, *Extensions to
the Johnson bound*, unpublished manuscript, February 2001. Their §2.4, Theorem 5(iii) and its proof
bound the list for non-negative weights using the overall mean and the overall variance term,
through the inner products of shifted one-hot codeword vectors. The declarations here centre each
row separately, so their energy is at most that variance term, and allow real scores of either
sign. -/

@[expose] public section

namespace InformationTheory.Reliability

open Finset
variable {J A I : Type*} [Fintype J] [Fintype A] [Nonempty A] [DecidableEq A]

/-- **Total reliability of a word.**
For a real score table and a word on its coordinate set, sum the entries indexed by that
word. This is an absolute score; no division by block length or row normalization is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10, pp. 137–138; the source measures hard agreement. Arbitrary real symbol scores are introduced here. -/
noncomputable def score (R : J → A → ℝ) (x : J → A) := ∑ j, R j (x j)

private noncomputable abbrev avg (g : A → ℝ) := (∑ a, g a) / Fintype.card A

/-- **Uninformative score baseline.**
Sum the uniform symbol mean in each row, even when different rows have different sums.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10, pp. 137–138; the rowwise baseline is part of the soft-score argument here. -/
noncomputable def baseline (R : J → A → ℝ) := ∑ j, (∑ a, R j a) / Fintype.card A

/-- **Centered score energy.**
For each coordinate subtract the mean of its symbol scores and sum the squared residuals
over all coordinate-symbol pairs. A row constant across symbols contributes nothing.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10, pp. 137–138.
V. Guruswami and M. Sudan, *Extensions to the Johnson bound*, unpublished manuscript,
February 2001, §2.4, Theorem 5(iii), use the energy about the single overall mean; this is the
energy about each row's mean, which is at most that term. -/
noncomputable def energy (R : J → A → ℝ) := ∑ j, ∑ a, (R j a - (∑ b, R j b) / Fintype.card A) ^ 2

private noncomputable abbrev ctr (R : J → A → ℝ) (p : J × A) := R p.1 p.2 - avg (R p.1)
private noncomputable abbrev hot (x : J → A) (j : J) (a : A) : ℝ := if a = x j then 1 else 0
private noncomputable abbrev vec (x : J → A) := ctr (hot x)
private noncomputable abbrev dot (u v : J × A → ℝ) := ∑ p, u p * v p
private noncomputable abbrev norm0 (J A : Type*) [Fintype J] [Fintype A] :=
  (Fintype.card J : ℝ) * (1 - 1 / (Fintype.card A : ℝ))

omit [DecidableEq A] in
private lemma row_zero (g : A → ℝ) : (∑ a, (g a - avg g)) = 0 := by
  simp [avg, sum_sub_distrib, nsmul_eq_mul]; field_simp; ring
omit [Fintype J] [Nonempty A] in
private lemma hot_avg (x : J → A) (j : J) : avg (hot x j) = 1 / Fintype.card A := by
  simp [avg, hot]
private lemma pairing (R : J → A → ℝ) (x : J → A) :
    dot (vec x) (ctr R) = score R x - baseline R := by
  unfold dot; rw [Fintype.sum_prod_type]; unfold score baseline; rw [← sum_sub_distrib]
  apply sum_congr rfl; intro j _
  simp only [vec, ctr, hot_avg, sub_mul, sum_sub_distrib, ← mul_sum]
  simp [hot, ite_mul]; simpa [sum_sub_distrib, nsmul_eq_mul] using row_zero (R j)
private lemma gram (x y : J → A) : dot (vec x) (vec y) = norm0 J A - hammingDist x y := by
  rw [pairing]; change (∑ j, hot y j (x j)) - (∑ j, avg (hot y j)) = _
  have eq (j : J) : hot y j (x j) = 1 - (if x j ≠ y j then (1 : ℝ) else 0) := by
    by_cases h : x j = y j <;> simp [hot, h]
  simp only [eq, sum_sub_distrib, sum_boole, hot_avg, sum_const, card_univ, nsmul_eq_mul]
  simp only [hammingDist, norm0]; ring

/-- **Distance-sensitive centered Cauchy bound.**
For an arbitrary list of labels $S$, sum their scores above the baseline (as signed
numbers). With $n$ coordinates and $q$ symbols, its square is at most the reliability energy
times $\sum_{i\in S}\sum_{k\in S}(n(1-1/q)-d(C_i,C_k))$, where $d$ is Hamming distance. Every
ordered pair is included, diagonal terms too; no minimum distance or threshold is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10(1)–(2), pp. 137–138;
the inner-product method for weighted scores is in V. Guruswami and M. Sudan, *Extensions to the
Johnson bound*, unpublished manuscript, February 2001, proof of Theorem 5 (§2.4), which computes the
pairwise inner products of shifted one-hot codeword vectors; here the vectors are centred row by
row. The book's proof of the first hard bound uses inclusion–exclusion. -/
theorem aggregate (C : I → J → A) (S : Finset I) (R : J → A → ℝ) :
    (∑ i ∈ S, (score R (C i) - baseline R)) ^ 2 ≤ energy R *
      ∑ i ∈ S, ∑ k ∈ S,
        ((Fintype.card J : ℝ) * (1 - 1 / (Fintype.card A : ℝ)) - hammingDist (C i) (C k)) := by
  let v (p : J × A) := ∑ i ∈ S, vec (C i) p
  have e : (∑ p, ctr R p ^ 2) = energy R := by rw [Fintype.sum_prod_type]; rfl
  have h : (∑ p, ctr R p * v p) = ∑ i ∈ S, (score R (C i) - baseline R) := by
    simp only [v, mul_sum]; rw [sum_comm]; simp_rw [mul_comm (ctr R _)]
    exact sum_congr rfl fun i _ ↦ pairing ..
  have v2 : (∑ p, v p ^ 2) = ∑ i ∈ S, ∑ j ∈ S, (norm0 J A - hammingDist (C i) (C j)) := by
    simp only [v, sq, sum_mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ gram ..
  simpa only [h, e, v2] using sum_mul_sq_le_sq_mul_sq univ (ctr R) v

/-- **Soft Johnson inequality and finite list cap.**
Let $n$ be the number of coordinates and $q\ge1$ the alphabet size. Take any list of labels
separated by at least $d$ mismatches, each with score at least $τ$. Write $θ=τ-B\ge0$ for the
excess over the row baseline, $E$ for the centered energy and $r=n(1-1/q)$. Then
$|S|[θ^2-E(r-d)]\le Ed$. A strictly positive denominator gives the displayed quotient bound; the
undivided inequality is valid even at equality or below.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10(1)–(2), pp. 137–138;
the source treats hard centers. V. Guruswami and M. Sudan, *Extensions to the Johnson bound*,
unpublished manuscript, February 2001, §2.4, Theorem 5(iii), bound the list for non-negative weights
using the overall mean $W_{tot}/q$ and the overall variance term; this declaration centres each row
separately, so its energy is at most that term, and allows real scores of either sign. -/
theorem johnson (C : I → J → A) (S : Finset I) (R : J → A → ℝ) (d : ℕ) {τ : ℝ}
    (sep : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → d ≤ hammingDist (C i) (C k))
    (ht : baseline R ≤ τ) (hi : ∀ i ∈ S, τ ≤ score R (C i)) :
    let E := energy R; let θ := τ - baseline R
    let r := (Fintype.card J : ℝ) * (1 - 1 / (Fintype.card A : ℝ))
    (S.card : ℝ) * (θ ^ 2 - E * (r - d)) ≤ E * d ∧
      (0 < θ ^ 2 - E * (r - d) → (S.card : ℝ) ≤ E * d / (θ ^ 2 - E * (r - d))) := by
  classical
  intro E θ r; have hE : 0 ≤ E := sum_nonneg fun j _ ↦ sum_nonneg fun a _ ↦ sq_nonneg _
  have H (i) (h : i ∈ S) : (∑ k ∈ S, (r - hammingDist (C i) (C k))) ≤ S.card * (r - d) + d := by
    have p (k) (hk : k ∈ S) : r - hammingDist (C i) (C k) ≤
        (if k = i then (d : ℝ) else 0) + (r - d) := by
      by_cases eq : k = i
      · simp [eq]
      · simp only [ite_eq_right eq, zero_add]; have := sep i h k hk (Ne.symm eq)
        exact sub_le_sub_left (by exact_mod_cast this) _
    apply (sum_le_sum p).trans_eq; simp [sum_add_distrib, h, nsmul_eq_mul, add_comm]; ring
  have big := (aggregate C S R).trans (mul_le_mul_of_nonneg_left (sum_le_sum H) hE)
  simp only [sum_const, nsmul_eq_mul] at big
  have lo : (S.card : ℝ) * θ ≤ ∑ i ∈ S, (score R (C i) - baseline R) := by
    simpa only [θ, sum_const, nsmul_eq_mul] using
      sum_le_sum (s := S) (fun i h ↦ sub_le_sub_right (hi i h) (baseline R))
  have sqlo := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ht)) lo 2
  suffices b : (S.card : ℝ) * (θ ^ 2 - E * (r - d)) ≤ E * d by
    exact ⟨b, fun h ↦ (le_div_iff₀ h).mpr b⟩
  by_cases hz : S.card = 0
  · simp [hz, mul_nonneg hE (Nat.cast_nonneg d)]
  · apply le_of_mul_le_mul_left (a := (S.card : ℝ)) _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
    linarith only [sqlo.trans big]

/-- **Inclusive list counted from the whole code.**
Return all labels in a given finite code whose soft score reaches $τ$. Let distinct labels
in the code be at distance at least $d$, let $E$ be the energy, $B$ the baseline and
$r=n(1-1/q)$ for $n$ coordinates and $q$ symbols. For a threshold $τ\ge B$ and a positive
Johnson denominator $D=(τ-B)^2-E(r-d)$, the list length is at most $\lfloor Ed/D\rfloor$.
The code may be indexed arbitrarily.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10, pp. 137–138; this is a finite inclusive soft-score list bound rather than the source's open hard-radius convention. -/
theorem list_size (C : I → J → A) (code : Finset I) (R : J → A → ℝ) (d : ℕ)
    (sep : ∀ i ∈ code, ∀ k ∈ code, i ≠ k → d ≤ hammingDist (C i) (C k)) {τ : ℝ}
    (ht : baseline R ≤ τ) : let r := (Fintype.card J : ℝ) * (1 - 1 / (Fintype.card A : ℝ))
    let D := (τ - baseline R) ^ 2 - energy R * (r - d)
    0 < D → (code.filter fun i ↦ τ ≤ score R (C i)).card ≤ ⌊energy R * d / D⌋₊ := by
  classical
  intro r D pos; let S := code.filter (fun i ↦ τ ≤ score R (C i))
  exact Nat.le_floor ((johnson C S R d
    (fun i h k g ↦ sep i (mem_filter.mp h).1 k (mem_filter.mp g).1)
    ht (fun _ h ↦ (mem_filter.mp h).2)).2 pos)

/-- **Strict-score boundary.**
For a nonempty separated list with all scores strictly above $τ\ge B$, the undivided
Johnson inequality is strict.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10, pp. 137–138; this endpoint distinction is proved for soft score tests here. -/
theorem strict (C : I → J → A) (S : Finset I) (R : J → A → ℝ) (d : ℕ)
    (sep : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → d ≤ hammingDist (C i) (C k)) (hs : S.Nonempty) {τ : ℝ}
    (ht : baseline R ≤ τ) (hi : ∀ i ∈ S, τ < score R (C i)) :
    let r := (Fintype.card J : ℝ) * (1 - 1 / (Fintype.card A : ℝ))
    (S.card : ℝ) * ((τ - baseline R) ^ 2 - energy R * (r - d)) < energy R * d := by
  classical
  intro r; obtain ⟨u, hu, small⟩ := exists_min_image S (fun i ↦ score R (C i)) hs
  have H := (johnson C S R d sep (ht.trans (hi u hu).le) small).1
  apply lt_of_lt_of_le _ H; apply mul_lt_mul_of_pos_left _ (Nat.cast_pos.mpr (card_pos.mpr hs))
  apply sub_lt_sub_right
  exact pow_lt_pow_left₀ (sub_lt_sub_right (hi u hu) _) (sub_nonneg.mpr ht) (by decide)

omit [DecidableEq A] [Nonempty A] in
/-- **Zero energy means every word ties.**
If the centered energy is zero, every word scores exactly the baseline. At that threshold the
inclusive list is the whole code and the strict list is empty, rather than either list being
controlled by a zero denominator.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10, pp. 137–138; this degeneracy has no hard-radius analogue required in the source and is handled here. -/
theorem zero_energy (R : J → A → ℝ) (C : I → J → A) (S : Finset I) (h : energy R = 0) :
    (∀ x, score R x = baseline R) ∧ (S.filter fun i ↦ baseline R ≤ score R (C i)) = S ∧
      (S.filter fun i ↦ baseline R < score R (C i)) = ∅ := by
  have row (j : J) := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sum_nonneg (fun a _ ↦
    sq_nonneg (R j a - avg (R j))))).mp h j (mem_univ _)
  have flat (x : J → A) : score R x = baseline R := by
    apply sum_congr rfl; intro j _
    have v := (sum_eq_zero_iff_of_nonneg (fun a _ ↦ sq_nonneg (R j a - avg (R j)))).mp
      (row j) (x j) (mem_univ _)
    exact sub_eq_zero.mp ((sq_eq_zero_iff).mp v)
  exact ⟨flat, by simp [flat], by simp [flat]⟩

/-- **Row subsets as reliability scores.**
Let $q\ge1$ be the alphabet size. Give score one to allowed symbols and zero to others. The score
counts coordinate hits. If row $j$ contains $l_j$ symbols, its baseline contribution is $l_j/q$
and its energy is $l_j(1-l_j/q)$. Empty and full rows are allowed and contribute no energy.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10, pp. 137–138; singleton rows give its hard-center setting. The heterogeneous allowed-symbol sets and energy formula are extensions here. -/
theorem subsets (T : J → Finset A) : let R := fun j a ↦ if a ∈ T j then (1 : ℝ) else 0
    baseline R = ∑ j, ((T j).card : ℝ) / Fintype.card A ∧
    energy R = ∑ j, (T j).card * (1 - ((T j).card : ℝ) / Fintype.card A) ∧
    ∀ x, score R x = ((univ.filter fun j ↦ x j ∈ T j).card : ℝ) := by
  intro R; have row (j : J) : (∑ a, R j a) = ((T j).card : ℝ) := by simp [R]
  refine ⟨by simp only [baseline, row], ?_, fun x ↦ by simp [score, R, sum_boole]⟩
  unfold energy; apply sum_congr rfl; intro j _; let u := ((T j).card : ℝ) / Fintype.card A
  have ex a : (R j a - u) ^ 2 = R j a * (1 - 2 * u) + u ^ 2 := by dsimp [R]; split_ifs <;> ring
  simp only [row]; change (∑ a, (R j a - u) ^ 2) = _
  simp only [ex, sum_add_distrib, ← sum_mul, row, sum_const, card_univ, nsmul_eq_mul]
  dsimp [u]; field_simp; ring

/-- **List recovery from coordinate-wise symbol sets.**
Let $n$ be the number of coordinates and $q\ge1$ the alphabet size. For a fixed separated code
and row sets of arbitrary sizes, keep words with at least $h$ hits. Write $b=\sum l_j/q$ and
$e=\sum l_j(1-l_j/q)$. The finite list cap uses these actual sizes, not a worst-case common list
width. It applies when $h\ge b$ and the reliability denominator is strictly positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10, pp. 137–138; the source bounds ordinary hard lists. This row-list recovery specialization is derived from the weighted inequality here. -/
theorem row_lists (C : I → J → A) (code : Finset I) (d h : ℕ) (T : J → Finset A)
    (sep : ∀ i ∈ code, ∀ k ∈ code, i ≠ k → d ≤ hammingDist (C i) (C k)) :
    let q : ℝ := Fintype.card A; let r := (Fintype.card J : ℝ) * (1 - 1 / q)
    let b := ∑ j, ((T j).card : ℝ) / q; let e := ∑ j, (T j).card * (1 - ((T j).card : ℝ) / q)
    let D := ((h : ℝ) - b) ^ 2 - e * (r - d)
    b ≤ h → 0 < D → (code.filter fun i ↦ h ≤ (univ.filter fun j ↦ C i j ∈ T j).card).card ≤
      ⌊e * d / D⌋₊ := by
  classical
  intro q r b e D hb pos; let R j a : ℝ := if a ∈ T j then 1 else 0
  obtain ⟨base, en, sc⟩ := subsets T
  change baseline R = b at base; change energy R = e at en
  change ∀ x, score R x = ((univ.filter fun j ↦ x j ∈ T j).card : ℝ) at sc
  have H := list_size C code R d sep (base ▸ hb) (by simpa only [base, en] using pos :
    0 < ((h : ℝ) - baseline R) ^ 2 - energy R * (r - d))
  simpa only [sc, Nat.cast_le, en, base, D, r, q] using H

/-- **Hard-center q-ary Johnson cap.**
Let $n$ be the number of coordinates and $q\ge1$ the alphabet size. For absolute radius $a\le
r=n(1-1/q)$ the list within distance $a$ of one received word has length at most $\lfloor
rd/((r-a)^2-r(r-d))\rfloor$ whenever the denominator is positive. The radius used here is
inclusive and the length and distance are not normalized.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10(1)–(2), pp. 137–138;
this explicit hard-center specialization recovers the finite Johnson form rather than claiming the
source states this particular cap. -/
theorem hard (C : I → J → A) (code : Finset I) (d a : ℕ) (y : J → A)
    (sep : ∀ i ∈ code, ∀ k ∈ code, i ≠ k → d ≤ hammingDist (C i) (C k)) :
    let r := (Fintype.card J : ℝ) * (1 - 1 / (Fintype.card A : ℝ))
    let D := (r - a) ^ 2 - r * (r - d)
    (a : ℝ) ≤ r → 0 < D → (code.filter fun i ↦ hammingDist (C i) y ≤ a).card ≤ ⌊r * d / D⌋₊ := by
  classical
  intro r D ha pos
  let S := code.filter fun i ↦ hammingDist (C i) y ≤ a
  have en : energy (hot y) = r := by
    obtain ⟨_, h, _⟩ := subsets (fun j ↦ {y j})
    simpa [r, energy, hot, nsmul_eq_mul, mul_sub] using h
  have diff (x : J → A) : score (hot y) x - baseline (hot y) = r - hammingDist x y :=
    (pairing (hot y) x).symm.trans (gram x y)
  let τ := baseline (hot y) + (r - a)
  have H := johnson C S (hot y) d
    (fun i hi k hk ↦ sep i (mem_filter.mp hi).1 k (mem_filter.mp hk).1)
    (τ := τ) (by dsimp [τ]; linarith) (fun i hi ↦ by
      have h : (hammingDist (C i) y : ℝ) ≤ a := by exact_mod_cast (mem_filter.mp hi).2
      dsimp [τ]; linarith [diff (C i)])
  have shift : τ - baseline (hot y) = r - a := by dsimp [τ]; ring
  exact Nat.le_floor (by simpa only [en, shift] using H.2 (by simpa only [en, shift] using pos))

omit [Nonempty A] [DecidableEq A] in
/-- **Row offsets cannot affect the centered score or the energy.**
Adding $c_j$ to every symbol in coordinate $j$ shifts all word scores and their baseline
by the same amount. Their difference and the centered energy are unchanged. The result is
stated for nonempty alphabets so that each row has a genuine uniform mean.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10, pp. 137–138; the row-offset invariance is an algebraic property of the soft formulation here, beyond the hard statement. -/
theorem offsets [Nonempty A] (R : J → A → ℝ) (c : J → ℝ) :
    let T := fun j a ↦ R j a + c j
    energy T = energy R ∧ ∀ x, score T x - baseline T = score R x - baseline R := by
  intro T; have hm j : avg (T j) = avg (R j) + c j := by
    simp only [T, avg, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; field_simp
  constructor
  · change (∑ j, ∑ a, (T j a - avg (T j)) ^ 2) = _; simp only [hm, T, add_sub_add_right_eq_sub]
    rfl
  · intro x; change (∑ j, T j (x j)) - (∑ j, avg (T j)) = _
    simp only [hm, T, sum_add_distrib, add_sub_add_right_eq_sub]; rfl

omit [DecidableEq A] in
/-- **Energy about arbitrary row reference levels.**
Let $q\ge1$ be the alphabet size. Subtracting arbitrary reference levels $c_j$ gives centered
energy plus the nonnegative penalty $q\sum_j(\bar R_j-c_j)^2$, where $\bar R_j$ is the mean of
row $j$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10, pp. 137–138; this exact decomposition is a local property of real reliability tables, not a claim in the source. -/
theorem least_energy (R : J → A → ℝ) (c : J → ℝ) :
    (∑ j, ∑ a, (R j a - c j) ^ 2) = energy R + (Fintype.card A : ℝ) *
      ∑ j, ((∑ a, R j a) / Fintype.card A - c j) ^ 2 := by
  rw [energy, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro j _
  let u := avg (R j)
  have ex a : (R j a - c j) ^ 2 =
      (R j a - u) ^ 2 + (R j a - u) * (2 * (u - c j)) + (u - c j) ^ 2 := by ring
  have hz : (∑ i, (R j i - u)) = 0 := row_zero _
  simp only [ex, sum_add_distrib, ← sum_mul, hz, sum_const, card_univ, nsmul_eq_mul,
    zero_mul, add_zero]; rfl

/-- **Explicit binary inverse-gap list bound.**
For length $n>0$, suppose distinct labels have distance at least $d\ge n(1/2-ε)$ with
$0<ε$ and $d\le n$. Let $a\le n/2$ be an integer radius with $(n/2-a)^2\ge εn^2$.
Then every closed hard ball of radius $a$ contains at most $\lfloor1/ε\rfloor$ labels.
These constants realize the square-root radius scale without a decoding algorithm.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10(2), pp. 137–138;
the source gives the binary asymptotic hard-list statement. The explicit constants here follow by
specializing the soft cap. -/
theorem binary {n : ℕ} (C : I → Fin n → Bool) (code : Finset I) (y : Fin n → Bool)
    (a d : ℕ) {ε : ℝ} (he : 0 < ε) (hn : 0 < n) (hd : d ≤ n) (hgap : n * (1 / 2 - ε) ≤ (d : ℝ))
    (sep : ∀ i ∈ code, ∀ k ∈ code, i ≠ k → d ≤ hammingDist (C i) (C k))
    (ha : (a : ℝ) ≤ (n : ℝ) / 2) (hm : ε * n ^ 2 ≤ ((n : ℝ) / 2 - a) ^ 2) :
    (code.filter fun i ↦ hammingDist (C i) y ≤ a).card ≤ ⌊1 / ε⌋₊ := by
  classical
  let r := (n : ℝ) / 2; let D := (r - a) ^ 2 - r * (r - d)
  have hr : (Fintype.card (Fin n) : ℝ) * (1 - 1 / (Fintype.card Bool : ℝ)) = r := by
    simp [r]; ring
  have hD : ε * n ^ 2 / 2 ≤ D := by
    dsimp [D, r]; nlinarith only [hm, mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α := ℝ) n)]
  have hp : 0 < D := lt_of_lt_of_le (by positivity) hD
  have H := hard C code d a y sep; rw [hr] at H
  apply (H ha hp).trans; apply Nat.floor_mono
  rw [div_le_div_iff₀ hp he]; dsimp [r]; rw [one_mul]
  exact (show (n : ℝ) / 2 * d * ε ≤ ε * n ^ 2 / 2 by
    nlinarith only [mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ n by exact_mod_cast hd)
      (show 0 ≤ ε * n by positivity)]).trans hD

end InformationTheory.Reliability
