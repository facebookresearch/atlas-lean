/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
public import MathlibExt.Combinatorics.Words.PrimitiveWord
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# A counterexample to the unbridged triple-repeat likelihood claim

Bresler, Bresler and Tse, *Optimal assembly for high throughput shotgun sequencing*,
BMC Bioinformatics 14 (Suppl 5) (2013), S18, Theorem 1 and Figure 5,
<https://doi.org/10.1186/1471-2105-14-S5-S18>, state that an unbridged repeat configuration
implies a different sequence of the same length with the same likelihood for the observed
reads. Here we refute the equal-likelihood conclusion for the triple-repeat case in the
linear model of uniform, independent, noiseless reads (`readLikelihood`). The witness is
primitive, meeting the standing restriction against concatenated copies of a shorter word
in [arXiv:1301.0068v3](https://arxiv.org/abs/1301.0068v3), Appendix C.1 (p. 19); the claim
appears in Appendix B (p. 18). The same restriction and statement appear in M. Bresler's
[2014 thesis](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2014/EECS-2014-125.html),
Remark 7 and Appendix B.2, respectively.

Take the word `000100010`, with length-four reads starting at zero-based positions `4` and
`5`. The singleton `0` has a maximal triple repeat at positions `1`, `2`, and `4`, none
bridged by those reads. A read starting at `0` would bridge the copy at `1`; the hypothesis
is about the actual starts, not all placements of the observed words. The observation has
likelihood `1/9`, and no other length-nine word over the natural numbers has that likelihood.

Having the same reads at some start positions is a different claim: it requires positive
likelihood, not equality of likelihood. The counterexample does not refute that claim.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)
open Cslib.Bioinformatics.Indexing.MaximalRepeats (rightChar)
open MetaMathlibExt (IsPrimitiveWord)

private def reference : List ℕ := [0, 0, 0, 1, 0, 0, 0, 1, 0]
private def firstRead : List ℕ := [0, 0, 0, 1]
private def secondRead : List ℕ := [0, 0, 1, 0]

private theorem reference_primitive : IsPrimitiveWord reference := by
  refine ⟨by decide, fun v n h => ?_⟩
  have hlen (k : ℕ) : (List.replicate k v).flatten.length = k * v.length := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm]
  have hcount (k : ℕ) : (List.replicate k v).flatten.count 1 = k * v.count 1 := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm]
  have hdlen : n ∣ 9 := ⟨v.length, by simpa [h, reference] using hlen n⟩
  have hdcount : n ∣ 2 := ⟨v.count 1, by simpa [h, reference] using hcount n⟩
  have hd := Nat.dvd_gcd hdlen hdcount
  exact Nat.dvd_one.mp hd

-- Starts of `0001` differ by at least four, and starts of `0010` by at least three.
-- There are six possible starts in a length-nine word, so each count is at most two.
private theorem first_count_le (a b c d e f g h i : ℕ) :
    (kmers 4 [a, b, c, d, e, f, g, h, i]).count firstRead ≤ 2 := by
  change ([[a, b, c, d], [b, c, d, e], [c, d, e, f], [d, e, f, g], [e, f, g, h],
    [f, g, h, i]] : List (List ℕ)).count firstRead ≤ 2
  simp only [List.count_cons, List.count_nil, beq_iff_eq, firstRead, List.cons.injEq, and_true]
  split_ifs <;> omega

private theorem second_count_le (a b c d e f g h i : ℕ) :
    (kmers 4 [a, b, c, d, e, f, g, h, i]).count secondRead ≤ 2 := by
  change ([[a, b, c, d], [b, c, d, e], [c, d, e, f], [d, e, f, g], [e, f, g, h],
    [f, g, h, i]] : List (List ℕ)).count secondRead ≤ 2
  simp only [List.count_cons, List.count_nil, beq_iff_eq, secondRead, List.cons.injEq, and_true]
  split_ifs <;> omega

-- With two occurrences of `0001`, their starts can only be (0,4), (0,5), or (1,5).
-- Requiring two occurrences of `0010` then forces the entire word.
private theorem eq_reference_of_two_counts (a b c d e f g h i : ℕ)
    (hp : (kmers 4 [a, b, c, d, e, f, g, h, i]).count firstRead = 2)
    (hq : (kmers 4 [a, b, c, d, e, f, g, h, i]).count secondRead = 2) :
    [a, b, c, d, e, f, g, h, i] = reference := by
  let windows : List (List ℕ) :=
    [[a, b, c, d], [b, c, d, e], [c, d, e, f], [d, e, f, g], [e, f, g, h], [f, g, h, i]]
  change windows.count firstRead = 2 at hp
  change windows.count secondRead = 2 at hq
  simp only [windows, List.count_cons, List.count_nil, beq_iff_eq, firstRead, secondRead,
    List.cons.injEq, and_true] at hp hq
  split_ifs at hp <;> try omega
  all_goals simp_all [reference]
  split at hq <;> omega

private theorem eq_reference_of_product (w : List ℕ) (hlen : w.length = 9)
    (hmul : (kmers 4 w).count firstRead * (kmers 4 w).count secondRead = 4) : w = reference := by
  rcases w with _ | ⟨a, w⟩ <;> [simp at hlen; skip]
  rcases w with _ | ⟨b, w⟩ <;> [simp at hlen; skip]
  rcases w with _ | ⟨c, w⟩ <;> [simp at hlen; skip]
  rcases w with _ | ⟨d, w⟩ <;> [simp at hlen; skip]
  rcases w with _ | ⟨e, w⟩ <;> [simp at hlen; skip]
  rcases w with _ | ⟨f, w⟩ <;> [simp at hlen; skip]
  rcases w with _ | ⟨g, w⟩ <;> [simp at hlen; skip]
  rcases w with _ | ⟨h, w⟩ <;> [simp at hlen; skip]
  rcases w with _ | ⟨i, w⟩ <;> [simp at hlen; skip]
  simp only [List.length_cons] at hlen
  obtain rfl := List.length_eq_zero_iff.mp (show w.length = 0 by omega)
  have h₁ := first_count_le a b c d e f g h i
  have h₂ := second_count_le a b c d e f g h i
  generalize ha : (kmers 4 [a, b, c, d, e, f, g, h, i]).count firstRead = p at h₁ hmul
  generalize hb : (kmers 4 [a, b, c, d, e, f, g, h, i]).count secondRead = q at h₂ hmul
  have hcounts : p = 2 ∧ q = 2 := by
    interval_cases p <;> interval_cases q <;> simp_all
  exact eq_reference_of_two_counts a b c d e f g h i (ha.trans hcounts.1) (hb.trans hcounts.2)

private theorem likelihood_reference :
    readLikelihood 4 reference [firstRead, secondRead] = 1 / 9 := by
  have h₁ : (kmers 4 reference).count firstRead = 2 := by decide
  have h₂ : (kmers 4 reference).count secondRead = 2 := by decide
  change (↑((kmers 4 reference).count firstRead) : ℝ) / ↑(reference.length + 1 - 4) *
    (↑((kmers 4 reference).count secondRead) / ↑(reference.length + 1 - 4) * 1) = 1 / 9
  rw [h₁, h₂]
  norm_num [reference]

private theorem eq_reference_of_likelihood (w : List ℕ) (hlen : w.length = 9)
    (h : readLikelihood 4 w [firstRead, secondRead] = 1 / 9) : w = reference := by
  change (↑((kmers 4 w).count firstRead) : ℝ) / ↑(w.length + 1 - 4) *
    (↑((kmers 4 w).count secondRead) / ↑(w.length + 1 - 4) * 1) = 1 / 9 at h
  rw [hlen] at h
  have hmul : ((kmers 4 w).count firstRead : ℝ) * ((kmers 4 w).count secondRead : ℝ) = 4 := by
    norm_num at h
    linarith only [show (↑((kmers 4 w).count firstRead) : ℝ) / 6 *
          (↑((kmers 4 w).count secondRead) / 6) =
        (↑((kmers 4 w).count firstRead) : ℝ) * ↑((kmers 4 w).count secondRead) / 36 by ring, h]
  exact eq_reference_of_product w hlen (by exact_mod_cast hmul)

/-- **An unbridged triple repeat need not admit an equal-likelihood alternative.** Let `s` be
`000100010` over the natural numbers, and sample length-four reads at positions `4` and `5`
(zero-based). The word `s` is primitive, meaning it is not a concatenation of several copies
of a shorter word. There are three disjoint copies of `0` at positions `1`, `2` and `4` with
interior flanks not all equal on either side, and the right flanks of copies at `1` and `2`
differ. Neither sampled read bridges any of these copies (covers that copy and a symbol on
each side), though a read at `0` would bridge the copy at `1`. The two observed words are
`0001` and `0010`. Under uniform independent draws among the six possible starts, the
likelihood of the ordered observation is `1/9`. Every length-nine list of natural numbers
with that likelihood for the same observation equals `s`.

This refutes the equal-likelihood conclusion of the triple-repeat case of Theorem 1 in
Bresler, Bresler and Tse (2013), <https://doi.org/10.1186/1471-2105-14-S5-S18>, in the linear
model. See [arXiv:1301.0068v3](https://arxiv.org/abs/1301.0068v3), Appendix B and C.1, for the
statement and the non-power assumption. -/
theorem unbridged_tripleRepeat_likelihood_counterexample :
    let s : List ℕ := [0, 0, 0, 1, 0, 0, 0, 1, 0]
    let T : List ℕ := [4, 5]
    let R : List (List ℕ) := [[0, 0, 0, 1], [0, 0, 1, 0]]
    IsPrimitiveWord s ∧ IsTripleRepeat s [0] 1 2 4 ∧ 4 + 1 < s.length ∧
      rightChar s [0] 1 ≠ rightChar s [0] 2 ∧
      (∀ t ∈ T, t + 4 ≤ s.length) ∧ T.map (fun t => (s.drop t).take 4) = R ∧
      ¬ IsBridged 4 T 1 1 ∧ ¬ IsBridged 4 T 2 1 ∧ ¬ IsBridged 4 T 4 1 ∧
      IsBridged 4 [0] 1 1 ∧ readLikelihood 4 s R = 1 / 9 ∧
      ∀ w : List ℕ, w.length = s.length → readLikelihood 4 w R = readLikelihood 4 s R → w = s := by
  refine ⟨reference_primitive, by decide +kernel, by decide, by decide, ?_, by decide,
    ?_, ?_, ?_, ?_, likelihood_reference,
    fun w hlen h => eq_reference_of_likelihood w hlen (h.trans likelihood_reference)⟩
  · decide +kernel
  all_goals (unfold IsBridged; decide +kernel)

end Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
