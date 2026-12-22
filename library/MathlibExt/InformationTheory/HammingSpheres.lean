/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import MathlibExt.InformationTheory.HammingBall

/-!
# Intersections of Hamming spheres

Let `ι` be a finite set of `l` positions and `A` a finite alphabet of `α` letters. For words
`a c : ι → A` at Hamming distance `n` and radii `r m : ℕ`, this file counts the words at Hamming
distance `r` from `a` and `m` from `c`, that is, the points of
`Hamming.sphere a r ∩ Hamming.sphere c m`.

## Main results

* `Hamming.card_sphere_inter_sphere`: the number of such words is the sum, over the triples
  `(r₊, r₋, r₀)` of natural numbers with `r₊ + r₋ + r₀ = r` and `r₊ - r₋ = n - m` (in `ℤ`), of
  `n.choose r₊ * (n - r₊).choose r₀ * (α - 2) ^ r₀ * (l - n).choose r₋ * (α - 1) ^ r₋`.
* `Hamming.uniformOfFinset_sphere_apply_sphere`: when the singletons of `A` are measurable, the
  measure `Measure.uniformOfFinset (Hamming.sphere a r)` (the uniform probability measure on that
  sphere when it is nonempty, and the zero measure otherwise) gives `Hamming.sphere c m` a mass
  equal to the number of points of the intersection divided by `l.choose r * (α - 1) ^ r`, where
  `0 / 0 = 0`.

## Implementation notes

A word `b` is classified position by position against `a` and `c`: a position where `a` and `c`
differ is beneficial when `b` takes the letter of `c` there and neutral when `b` takes a third
letter; a position where `a` and `c` agree is deleterious when `b` takes another letter. The
numbers of these positions are `r₊`, `r₀` and `r₋`; the words with given sets of beneficial,
neutral and deleterious positions form a product of finite sets.

## References

* [R. V. Belavkin, A. Channon, E. Aston, J. Aston, R. Krašovec and C. G. Knight,
  *Monotonicity of fitness landscapes and mutation rate control*][belavkin2016monotonicity]
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace Hamming

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

section Substitutions

variable (a c : ι → A)

-- The positions where `a` and `c` differ and `b` takes the letter of `c`.
private def beneficial (b : ι → A) : Finset ι :=
  univ.filter fun i => a i ≠ c i ∧ b i = c i

-- The positions where `a` and `c` differ and `b` takes a third letter.
private def neutral (b : ι → A) : Finset ι :=
  univ.filter fun i => a i ≠ c i ∧ b i ≠ a i ∧ b i ≠ c i

-- The positions where `a` and `c` agree and `b` takes another letter.
private def deleterious (b : ι → A) : Finset ι :=
  univ.filter fun i => a i = c i ∧ b i ≠ a i

omit [DecidableEq ι] [Fintype A] in
private lemma hammingDist_eq_card_add (b : ι → A) :
    hammingDist a b =
      (beneficial a c b).card + (neutral a c b).card + (deleterious a c b).card := by
  rw [hammingDist_comm]
  simp only [hammingDist, beneficial, neutral, deleterious, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : a i = c i <;> by_cases h2 : b i = a i <;> by_cases h3 : b i = c i <;> simp_all

omit [DecidableEq ι] [Fintype A] in
private lemma hammingDist_add_card (b : ι → A) :
    hammingDist c b + (beneficial a c b).card = hammingDist a c + (deleterious a c b).card := by
  rw [hammingDist_comm c b]
  simp only [hammingDist, beneficial, deleterious, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : a i = c i <;> by_cases h2 : b i = a i <;> by_cases h3 : b i = c i <;> simp_all

-- The words with beneficial positions `P`, neutral positions `Z` and deleterious positions `M`.
private def fiber (P Z M : Finset ι) : Finset (ι → A) :=
  Fintype.piFinset fun i =>
    if i ∈ P then {c i} else if i ∈ Z then (univ.erase (a i)).erase (c i)
    else if i ∈ M then univ.erase (a i) else {a i}

private lemma mem_fiber {P Z M : Finset ι} (hP : ∀ i ∈ P, a i ≠ c i)
    (hZ : ∀ i ∈ Z, a i ≠ c i) (hM : ∀ i ∈ M, a i = c i) (hPZ : Disjoint P Z) {b : ι → A} :
    b ∈ fiber a c P Z M ↔
      beneficial a c b = P ∧ neutral a c b = Z ∧ deleterious a c b = M := by
  simp only [fiber, Fintype.mem_piFinset, Finset.ext_iff, beneficial, neutral, deleterious,
    mem_filter, mem_univ, true_and, ← forall_and]
  refine forall_congr' fun i => ?_
  by_cases hiP : i ∈ P
  · have hiZ : i ∉ Z := disjoint_left.mp hPZ hiP
    have hiM : i ∉ M := fun h => hP i hiP (hM i h)
    have hac := hP i hiP
    by_cases h3 : b i = c i <;> simp_all
  · by_cases hiZ : i ∈ Z
    · have hiM : i ∉ M := fun h => hZ i hiZ (hM i h)
      have hac := hZ i hiZ
      by_cases h2 : b i = a i <;> by_cases h3 : b i = c i <;> simp_all
    · by_cases hiM : i ∈ M
      · have hac := hM i hiM
        by_cases h2 : b i = a i <;> simp_all
      · by_cases h1 : a i = c i <;> by_cases h2 : b i = a i <;> by_cases h3 : b i = c i <;>
          simp_all

private lemma card_fiber {P Z M : Finset ι} (hZ : ∀ i ∈ Z, a i ≠ c i) (hPZ : Disjoint P Z)
    (hPM : Disjoint P M) (hZM : Disjoint Z M) :
    (fiber a c P Z M).card = (Fintype.card A - 2) ^ Z.card * (Fintype.card A - 1) ^ M.card := by
  rw [fiber, Fintype.card_piFinset]
  have hpos (i : ι) :
      (if i ∈ P then ({c i} : Finset A) else if i ∈ Z then (univ.erase (a i)).erase (c i)
        else if i ∈ M then univ.erase (a i) else {a i}).card =
        (if i ∈ Z then Fintype.card A - 2 else 1) * (if i ∈ M then Fintype.card A - 1 else 1) := by
    by_cases hiP : i ∈ P
    · have hiZ : i ∉ Z := disjoint_left.mp hPZ hiP
      have hiM : i ∉ M := disjoint_left.mp hPM hiP
      simp [hiP, hiZ, hiM]
    · by_cases hiZ : i ∈ Z
      · have hiM : i ∉ M := disjoint_left.mp hZM hiZ
        have hca : c i ∈ univ.erase (a i) := mem_erase.mpr ⟨(hZ i hiZ).symm, mem_univ _⟩
        rw [ite_eq_right hiP, ite_eq_left hiZ, ite_eq_left hiZ, ite_eq_right hiM,
          card_erase_of_mem hca, card_erase_of_mem (mem_univ _), card_univ]
        omega
      · by_cases hiM : i ∈ M
        · simp [hiP, hiZ, hiM, card_erase_of_mem]
        · simp [hiP, hiZ, hiM]
  simp only [hpos, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]

-- The positions where `a` and `c` differ, and those where they agree.
private def diffSet : Finset ι := univ.filter fun i => a i ≠ c i

private def agreeSet : Finset ι := univ.filter fun i => a i = c i

omit [DecidableEq ι] [Fintype A] in
private lemma card_agreeSet :
    (agreeSet a c).card = Fintype.card ι - (diffSet a c).card := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => a i = c i)
  rw [card_univ] at h
  exact Nat.eq_sub_of_add_eq h

-- The words with `p` beneficial, `q` deleterious and `z` neutral positions.
private def withCounts (p q z : ℕ) : Finset (ι → A) :=
  univ.filter fun b => (beneficial a c b).card = p ∧ (deleterious a c b).card = q ∧
    (neutral a c b).card = z

private lemma mem_withCounts {p q z : ℕ} {b : ι → A} :
    b ∈ withCounts a c p q z ↔ (beneficial a c b).card = p ∧ (deleterious a c b).card = q ∧
      (neutral a c b).card = z := by
  simp [withCounts]

private lemma card_withCounts (p q z : ℕ) :
    (withCounts a c p q z).card =
      (hammingDist a c).choose p * (hammingDist a c - p).choose z * (Fintype.card A - 2) ^ z *
        (Fintype.card ι - hammingDist a c).choose q * (Fintype.card A - 1) ^ q := by
  have hDcard : (diffSet a c).card = hammingDist a c := rfl
  have hEcard := card_agreeSet a c
  rw [hDcard] at hEcard
  have hbD (b : ι → A) : beneficial a c b ⊆ diffSet a c := fun i hi => by
    simp only [beneficial, diffSet, mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.1
  have hnD (b : ι → A) : neutral a c b ⊆ diffSet a c := fun i hi => by
    simp only [neutral, diffSet, mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.1
  have hdE (b : ι → A) : deleterious a c b ⊆ agreeSet a c := fun i hi => by
    simp only [deleterious, agreeSet, mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.1
  have hbn (b : ι → A) : Disjoint (beneficial a c b) (neutral a c b) := by
    rw [disjoint_left]
    intro i hi hi'
    simp only [beneficial, neutral, mem_filter, mem_univ, true_and] at hi hi'
    exact hi'.2.2 hi.2
  have hDE : Disjoint (diffSet a c) (agreeSet a c) := by
    rw [disjoint_left]
    intro i hi hi'
    simp only [diffSet, agreeSet, mem_filter, mem_univ, true_and] at hi hi'
    exact hi hi'
  -- Group the words by their set of beneficial positions.
  rw [card_eq_sum_card_fiberwise (f := beneficial a c) (t := powersetCard p (diffSet a c))
    (fun b hb => mem_powersetCard.mpr ⟨hbD b, ((mem_withCounts a c).mp hb).1⟩)]
  have hfib (P : Finset ι) (hP : P ∈ powersetCard p (diffSet a c)) :
      ((withCounts a c p q z).filter fun b => beneficial a c b = P).card =
        ((diffSet a c).card - p).choose z * (agreeSet a c).card.choose q *
          ((Fintype.card A - 2) ^ z * (Fintype.card A - 1) ^ q) := by
    obtain ⟨hPD, hPp⟩ := mem_powersetCard.mp hP
    -- Then by their sets of neutral and deleterious positions.
    rw [card_eq_sum_card_fiberwise (f := fun b => (neutral a c b, deleterious a c b))
      (t := powersetCard z (diffSet a c \ P) ×ˢ powersetCard q (agreeSet a c)) (fun b hb => by
        rw [mem_coe, mem_filter, mem_withCounts] at hb
        rw [mem_coe]
        obtain ⟨⟨-, hq, hz⟩, hbP⟩ := hb
        refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_, hz⟩, mem_powersetCard.mpr ⟨hdE b, hq⟩⟩
        rw [subset_sdiff, ← hbP]
        exact ⟨hnD b, (hbn b).symm⟩)]
    have hinner (t : Finset ι × Finset ι)
        (ht : t ∈ powersetCard z (diffSet a c \ P) ×ˢ powersetCard q (agreeSet a c)) :
        (((withCounts a c p q z).filter fun b => beneficial a c b = P).filter
            fun b => (neutral a c b, deleterious a c b) = t).card =
          (Fintype.card A - 2) ^ z * (Fintype.card A - 1) ^ q := by
      obtain ⟨Z, M⟩ := t
      obtain ⟨hZ, hM⟩ := mem_product.mp ht
      obtain ⟨hZDP, hZz⟩ := mem_powersetCard.mp hZ
      obtain ⟨hME, hMq⟩ := mem_powersetCard.mp hM
      obtain ⟨hZD, hPZ⟩ := subset_sdiff.mp hZDP
      have hPc : ∀ i ∈ P, a i ≠ c i := fun i hi => by
        simpa [diffSet] using hPD hi
      have hZc : ∀ i ∈ Z, a i ≠ c i := fun i hi => by
        simpa [diffSet] using hZD hi
      have hMc : ∀ i ∈ M, a i = c i := fun i hi => by
        simpa [agreeSet] using hME hi
      have hset : (((withCounts a c p q z).filter fun b => beneficial a c b = P).filter
          fun b => (neutral a c b, deleterious a c b) = (Z, M)) = fiber a c P Z M := by
        ext b
        rw [mem_fiber a c hPc hZc hMc hPZ.symm, mem_filter, mem_filter, mem_withCounts,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨-, hbP⟩, hbZ, hbM⟩
          exact ⟨hbP, hbZ, hbM⟩
        · rintro ⟨hbP, hbZ, hbM⟩
          exact ⟨⟨⟨hbP ▸ hPp, hbM ▸ hMq, hbZ ▸ hZz⟩, hbP⟩, hbZ, hbM⟩
      rw [hset, card_fiber a c hZc hPZ.symm
        (disjoint_of_subset_left hPD (disjoint_of_subset_right hME hDE))
        (disjoint_of_subset_left hZD (disjoint_of_subset_right hME hDE)), hZz, hMq]
    rw [sum_congr rfl hinner, sum_const, card_product, card_powersetCard, card_powersetCard,
      card_sdiff_of_subset hPD, hPp, smul_eq_mul]
  rw [sum_congr rfl hfib, sum_const, card_powersetCard, smul_eq_mul, hDcard, hEcard]
  ring

end Substitutions

/-- **Number of points in the intersection of two Hamming spheres.** Let $\iota$ be a finite set
of $l$ positions, let $A$ be a finite alphabet of $\alpha$ letters, and for a word
$x : \iota \to A$ and $k \in \mathbb{N}$ let $S(x, k)$ be the set of words $y : \iota \to A$ at
Hamming distance exactly $k$ from $x$. Let $a, c : \iota \to A$ be words at Hamming distance $n$
and let $r, m \in \mathbb{N}$. Then

$$
|S(a, r) \cap S(c, m)| = \sum_{(r_+, r_-, r_0)} \binom{n}{r_+} \binom{n - r_+}{r_0}
(\alpha - 2)^{r_0} \binom{l - n}{r_-} (\alpha - 1)^{r_-},
$$

where the sum runs over the triples $(r_+, r_-, r_0)$ of natural numbers with
$r_+ + r_- + r_0 = r$ and $r_+ - r_- = n - m$ (an equation between integers), and where
$n - r_+$, $l - n$, $\alpha - 1$ and $\alpha - 2$ are differences of natural numbers, truncated
at $0$.

Source: [R. V. Belavkin, A. Channon, E. Aston, J. Aston, R. Krašovec and C. G. Knight,
*Monotonicity of fitness landscapes and mutation rate control* (Appendix 1, Proposition 1,
Eq. (9))][belavkin2016monotonicity], which states it for words in $\{1, \dots, \alpha\}^l$: as
the same sum when $r \le m$ (with index bounds that these constraints imply), and with $r$ and
$m$ exchanged in the constraints when $r > m$; the form above for $r > m$ is derived here. -/
theorem card_sphere_inter_sphere (a c : ι → A) {n : ℕ} (hn : hammingDist a c = n) (r m : ℕ) :
    (sphere a r ∩ sphere c m).card =
      ∑ t ∈ (range (r + 1) ×ˢ range (r + 1) ×ˢ range (r + 1)).filter
          (fun t => t.1 + t.2.1 + t.2.2 = r ∧ (t.1 : ℤ) - t.2.1 = n - m),
        n.choose t.1 * (n - t.1).choose t.2.2 * (Fintype.card A - 2) ^ t.2.2 *
          (Fintype.card ι - n).choose t.2.1 * (Fintype.card A - 1) ^ t.2.1 := by
  subst hn
  have hset : sphere a r ∩ sphere c m =
      univ.filter fun b : ι → A => hammingDist a b = r ∧ hammingDist c b = m := by
    ext b
    simp
  -- Group the points of the intersection by their numbers of beneficial, deleterious and
  -- neutral positions.
  rw [hset, card_eq_sum_card_fiberwise (f := fun b => ((beneficial a c b).card,
      (deleterious a c b).card, (neutral a c b).card))
    (t := (range (r + 1) ×ˢ range (r + 1) ×ˢ range (r + 1)).filter
      (fun t => t.1 + t.2.1 + t.2.2 = r ∧ (t.1 : ℤ) - t.2.1 = hammingDist a c - m))
    (fun b hb => by
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hb
      have h1 := hammingDist_eq_card_add a c b
      have h2 := hammingDist_add_card a c b
      simp only [mem_coe, mem_filter, mem_product, mem_range]
      omega)]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨p, q, z⟩ := t
  simp only [mem_filter] at ht
  rw [← card_withCounts a c p q z]
  congr 1
  ext b
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, mem_withCounts]
  have h1 := hammingDist_eq_card_add a c b
  have h2 := hammingDist_add_card a c b
  constructor
  · exact fun h => h.2
  · rintro ⟨hp, hq, hz⟩
    refine ⟨⟨?_, ?_⟩, hp, hq, hz⟩ <;> omega

/-- **Probability that a uniform point of one Hamming sphere lies on another.** Let $\iota$ be a
finite set of $l$ positions, let $A$ be a finite alphabet of $\alpha$ letters with a σ-algebra
containing every singleton, and for a word $x : \iota \to A$ and $k \in \mathbb{N}$ let $S(x, k)$
be the set of words at Hamming distance exactly $k$ from $x$. Let $a, c : \iota \to A$ and
$r, m \in \mathbb{N}$, and let $\mu$ be the measure on words that gives mass $1 / |S(a, r)|$ to
each word of $S(a, r)$ and none to the others: the uniform probability measure on $S(a, r)$ when
$S(a, r)$ is nonempty, and the zero measure otherwise. Then

$$
\mu(S(c, m)) = \frac{|S(a, r) \cap S(c, m)|}{\binom{l}{r} (\alpha - 1)^r},
$$

where $\alpha - 1$ is read as $0$ when $A$ is empty and $0 / 0$ is read as $0$.

Source: [R. V. Belavkin, A. Channon, E. Aston, J. Aston, R. Krašovec and C. G. Knight,
*Monotonicity of fitness landscapes and mutation rate control* (section "Probability of adaptation
in a Hamming space", Eqs. (1) and (3))][belavkin2016monotonicity], which states it for words in
$\{1, \dots, \alpha\}^l$ drawn with equal probabilities from $S(a, r)$. -/
theorem uniformOfFinset_sphere_apply_sphere [MeasurableSpace A] [MeasurableSingletonClass A]
    (a c : ι → A) (r m : ℕ) :
    Measure.uniformOfFinset (sphere a r) (sphere c m : Set (ι → A)) =
      ((sphere a r ∩ sphere c m).card : ℝ≥0∞) /
        ((Fintype.card ι).choose r * (Fintype.card A - 1) ^ r : ℕ) := by
  rw [Measure.uniformOfFinset_apply, card_sphere]
  congr 3
  ext b
  simp

end Hamming
