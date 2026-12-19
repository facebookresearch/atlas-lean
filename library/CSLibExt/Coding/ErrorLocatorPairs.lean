/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode

/-!
# Correctness of decoding with error-locator pairs

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.12(1), (3)–(5), pp. 268–269. The book sets up a
coordinatewise locator equation and asks for its correctness; here the existence and uniqueness
arguments are proved, not the runtime requested separately in part (2).
-/

public section

namespace Cslib.CodingTheory.LinearCode

open Finset

variable {F ι : Type*} [Field F] [Fintype ι]

omit [Fintype ι] in
private lemma exists_vanishing_word [Finite ι] (E : LinearCode F ι) (S : Finset ι)
    (hS : S.card < Module.finrank F E) : ∃ a ∈ E, a ≠ 0 ∧ ∀ i ∈ S, a i = 0 := by
  let L := (LinearMap.funLeft F F (Subtype.val : S → ι)).domRestrict E
  have hdim : Module.finrank F (S → F) < Module.finrank F E := by simpa using hS
  obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := L) hdim)
  exact ⟨a, a.2, fun h ↦ hne (Subtype.ext h), fun i hi ↦ congrFun (LinearMap.mem_ker.mp ha) ⟨i, hi⟩⟩

variable [DecidableEq F]

private lemma eq_of_agree_off_locator {C E : LinearCode F ι}
    (hd : (Fintype.card ι : ℕ∞) - E.minDist < C.minDist) {a u c : ι → F}
    (ha : a ∈ E) (ha₀ : a ≠ 0) (hu : u ∈ C) (hc : c ∈ C) (h : ∀ i, a i ≠ 0 → u i = c i) :
    u = c := by
  have hcount := card_filter_add_card_filter_not (s := univ) (fun i ↦ a i = 0)
  change #{i | a i = 0} + hammingNorm a = univ.card at hcount
  rw [card_univ] at hcount
  have hdist : hammingDist u c ≤ #{i | a i = 0} := card_le_card <|
    monotone_filter_right univ fun i _ hne ↦ by_contra fun hai ↦ hne (h i hai)
  have hwt : E.minDist ≤ hammingNorm a := by
    simpa only [hammingDist_zero_right] using minDist_le ha E.zero_mem ha₀
  by_contra hne
  have hle := minDist_le hu hc hne
  apply (not_le_of_gt hd) (hle.trans ?_)
  calc (hammingDist u c : ℕ∞) ≤ ↑(Fintype.card ι - hammingNorm a) := by exact_mod_cast (by omega :
         hammingDist u c ≤ Fintype.card ι - hammingNorm a)
       _ ≤ _ := ENat.natCast_sub _ _ ▸ tsub_le_tsub_left hwt _

/-- **Decoding by error-locator pairs.** Let $E,C,N$ be length-$n$ linear codes over a field,
with every coordinatewise product of an $E$-word and a $C$-word in $N$. Suppose
$e<\dim E$, $e<d(N)$ and $n-d(E)<d(C)$. If $r$ differs from $c\in C$ in at most $e$
positions, the equation $a r=b$ has a solution with $0\ne a\in E$ and $b\in N$. Every such
solution satisfies $a c=b$. The unique word of $C$ giving that product is $c$; equivalently,
$c$ is the unique word agreeing with $r$ wherever $a$ is nonzero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.12(1), (3)–(5), pp. 268–269. The exercise asks
to justify the two-stage locator and erasure procedure. Here the four algebraic hypotheses give
a nonzero locator and show that every valid locator uniquely identifies the nearby codeword on
its nonzero positions; no computational cost is proved. -/
theorem errorLocatorPairs_correct (E C N : LinearCode F ι) {e : ℕ}
    (hprod : ∀ a ∈ E, ∀ u ∈ C, a * u ∈ N) (hdim : e < Module.finrank F E)
    (hN : (e : ℕ∞) < N.minDist) (hC : (Fintype.card ι : ℕ∞) - E.minDist < C.minDist)
    {c r : ι → F} (hc : c ∈ C) (hr : hammingDist r c ≤ e) :
    (∃ a ∈ E, a ≠ 0 ∧ ∃ b ∈ N, a * r = b) ∧
      ∀ a ∈ E, a ≠ 0 → ∀ b ∈ N, a * r = b →
        a * c = b ∧ ∀ u ∈ C, (a * u = b ↔ u = c) ∧ ((∀ i, a i ≠ 0 → u i = r i) ↔ u = c) := by
  constructor
  · obtain ⟨a, ha, ha₀, hz⟩ := exists_vanishing_word E {i | r i ≠ c i} (hr.trans_lt hdim)
    refine ⟨a, ha, ha₀, a * c, hprod a ha c hc, funext fun i ↦ ?_⟩
    by_cases hi : r i = c i
    · simp [Pi.mul_apply, hi]
    · simp [Pi.mul_apply, hz i (by simpa using hi)]
  · intro a ha ha₀ b hb hab
    have hac : a * c = b := by
      by_contra hne
      have hd := minDist_le hb (hprod a ha c hc) (Ne.symm hne)
      rw [← hab] at hd
      have hdist : hammingDist (a * r) (a * c) ≤ e :=
        (hammingDist_comp_le_hammingDist (fun i x ↦ a i * x)).trans hr
      exact (not_le_of_gt hN) (hd.trans (by exact_mod_cast hdist))
    have hmatch (u : ι → F) : a * u = b ↔ ∀ i, a i ≠ 0 → u i = r i := by
      rw [← hab]
      constructor
      · exact fun h i hi ↦ mul_left_cancel₀ hi (congrFun h i)
      · intro h
        ext i
        by_cases hi : a i = 0 <;> simp [Pi.mul_apply, hi, h]
    refine ⟨hac, fun u hu ↦ ?_⟩
    have hm : (∀ i, a i ≠ 0 → u i = r i) ↔ u = c :=
      ⟨fun h ↦ eq_of_agree_off_locator hC ha ha₀ hu hc fun i hi ↦
         (h i hi).trans ((hmatch c).1 hac i hi).symm,
       fun h ↦ h ▸ (hmatch c).1 hac⟩
    exact ⟨(hmatch u).trans hm, hm⟩

end Cslib.CodingTheory.LinearCode
