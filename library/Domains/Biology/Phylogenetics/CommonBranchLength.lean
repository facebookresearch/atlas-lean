/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Common branch length and its expectation under random tip samples

For a finite rooted tree with positive real edge weights and two nonempty samples `A` and `B` of
its tips (leaves), the common branch length `commonBranchLength` is the total weight of the arcs
that both samples span: an arc lies in the spanning set `sampleEdges T R` of a sample `R` when at
least one tip of `R` lies below it and at least one does not.

## Main results

* `commonBranchLength`: the common branch length, as its defining sum.
* `Domains.Biology.Phylogenetics.CommonBranchLength.expected_commonBranchLength`: for
  `1 ≤ a, b ≤ s`, with `s` the number of tips, the average of the common branch length over all
  pairs of an `a`-element and a `b`-element set of tips, the expectation for two independent
  uniformly random samples of those sizes, is `∑ₑ wₑ pₑ(a) pₑ(b)`, where
  `pₑ(r) = 1 - (C(s(e), r) + C(s - s(e), r)) / C(s, r)` and `s(e)` counts the tips below `e`.

## Implementation notes

The definitions keep the names, the namespace and the docstrings they had as wanted statements.
The expectation is the average `𝔼` over the finitely many equally likely pairs of samples. The
proof follows the source's proof of Theorem 3 and uses neither the tree structure nor the signs of
the weights: each arc `e` contributes `wₑ` times the fractions of the `a`-element and of the
`b`-element samples that span it, and a sample of `r ≥ 1` tips fails to span `e` exactly when it
lies entirely below `e` or entirely outside it, which happens for `C(s(e), r)` and for
`C(s - s(e), r)` of the `C(s, r)` samples.

## References

* C. Tsirogiannis and B. Sandel, "Fast computations for measures of phylogenetic beta
  diversity", PLoS ONE 11(4) (2016), e0151167, "Terminology and Notation" (p. 3), "The Common
  Branch Length" and Theorem 3 (p. 7), https://doi.org/10.1371/journal.pone.0151167.
-/

@[expose] public section

namespace WantedExt.Biology.CommonBranchLengthWanted

/-- The arcs `u → v` of `T` such that some vertex of `R` is reachable from `v` (`v` itself included)
and some vertex of `R` is not. -/
noncomputable def sampleEdges {V : Type*} [Fintype V] (T : Digraph V)
    (R : Finset V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => T.Adj e.1 e.2 ∧
    (∃ x ∈ R, Relation.ReflTransGen T.Adj e.2 x) ∧
    (∃ x ∈ R, ¬ Relation.ReflTransGen T.Adj e.2 x)

-- The value is the defining sum; the hypotheses on the tree, the weights and the samples are
-- the definition's domain and are not needed to write it down.
set_option linter.unusedVariables false in
/-- **Common branch length** of nonempty tip samples `A` and `B` in a finite rooted
tree with positive real edge weights: the total weight of the edges shared by their
smallest spanning subtrees. The tip set is `T.leaves`; a tip lies below an edge when
it is reachable from its child endpoint, including that endpoint itself. Singleton
samples are allowed and have no spanning edges. This is a similarity measure,
related to PhyloSor and UniFrac.

Source: C. Tsirogiannis and B. Sandel, "Fast computations for measures of phylogenetic
beta diversity", PLoS ONE 11(4) (2016), e0151167, "The Common Branch Length", Eq. (8)
(p. 7), the proof of Theorem 4 (p. 8), and "Computing the value of CBL for a given pair
of samples" (p. 11). https://doi.org/10.1371/journal.pone.0151167 -/
noncomputable def commonBranchLength {V : Type*} [Fintype V] [DecidableEq V]
    (T : Digraph V) [DecidableRel T.Adj] (root : V) (hT : T.IsRootedTree root)
    (w : V × V → ℝ) (hw : ∀ u v, T.Adj u v → 0 < w (u, v))
    (A B : Finset V) (hA : A ⊆ T.leaves) (hB : B ⊆ T.leaves)
    (hA_nonempty : A.Nonempty) (hB_nonempty : B.Nonempty) :
    {c : ℝ // c = ∑ e ∈ sampleEdges T A ∩ sampleEdges T B, w e} :=
  ⟨∑ e ∈ sampleEdges T A ∩ sampleEdges T B, w e, rfl⟩

end WantedExt.Biology.CommonBranchLengthWanted

namespace Domains.Biology.Phylogenetics.CommonBranchLength

open WantedExt.Biology.CommonBranchLengthWanted
open scoped BigOperators

section Proof

variable {V : Type*} [Fintype V]

-- Membership in the spanning set of a sample.
private theorem mem_sampleEdges {T : Digraph V} {R : Finset V} {e : V × V} :
    e ∈ sampleEdges T R ↔ T.Adj e.1 e.2 ∧
      (∃ x ∈ R, Relation.ReflTransGen T.Adj e.2 x) ∧
      (∃ x ∈ R, ¬ Relation.ReflTransGen T.Adj e.2 x) := by
  unfold sampleEdges
  simp

omit [Fintype V] in
-- The `r`-element subsets of `S` that are contained in `U` are the `r`-element subsets of
-- `S ∩ U`.
private theorem filter_powersetCard_subset [DecidableEq V] {S U : Finset V} (r : ℕ) :
    (S.powersetCard r).filter (· ⊆ U) = (S ∩ U).powersetCard r := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
  tauto

omit [Fintype V] in
-- An expectation over the attached sets of samples is the expectation over the samples.
private theorem expect_attach_attach (P Q : Finset (Finset V)) (F : Finset V → Finset V → ℝ) :
    𝔼 A ∈ P.attach, 𝔼 B ∈ Q.attach, F A B = 𝔼 A ∈ P, 𝔼 B ∈ Q, F A B := by
  have hinner : ∀ A : Finset V, 𝔼 B ∈ Q.attach, F A B = 𝔼 B ∈ Q, F A B := fun A => by
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_attach,
      Finset.sum_attach Q (F A)]
  simp only [hinner]
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_attach,
    Finset.sum_attach P (fun A => 𝔼 B ∈ Q, F A B)]

-- The common branch length as a sum over all arcs of products of indicators.
private theorem sum_inter_sampleEdges [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj]
    (w : V × V → ℝ) (A B : Finset V) :
    ∑ e ∈ sampleEdges T A ∩ sampleEdges T B, w e =
      ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
        (if e ∈ sampleEdges T A then (1 : ℝ) else 0) *
          (if e ∈ sampleEdges T B then (1 : ℝ) else 0) * w e := by
  have hset : sampleEdges T A ∩ sampleEdges T B =
      (Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2)).filter
        (fun e => e ∈ sampleEdges T A ∧ e ∈ sampleEdges T B) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hA, hB⟩
      exact ⟨(mem_sampleEdges.1 hA).1, hA, hB⟩
    · rintro ⟨_, hA, hB⟩
      exact ⟨hA, hB⟩
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hA : e ∈ sampleEdges T A <;> by_cases hB : e ∈ sampleEdges T B <;> simp [hA, hB]

open Classical in
-- **Counting the samples that span an arc.** Of the `C(s, r)` samples of `r ≥ 1` elements of a
-- set `S` of `s` vertices, those that do not span the arc `e` lie entirely below `e` or entirely
-- outside it, and there are `C(s(e), r)` and `C(s - s(e), r)` of them, where `s(e)` counts the
-- elements of `S` below `e`.
private theorem card_filter_mem_sampleEdges [DecidableEq V] {T : Digraph V} (S : Finset V)
    {e : V × V} (he : T.Adj e.1 e.2)
    {r : ℕ} (hr : 0 < r) :
    ((S.powersetCard r).filter fun A => e ∈ sampleEdges T A).card +
        ((S.filter (Relation.ReflTransGen T.Adj e.2)).card.choose r +
          (S.card - (S.filter (Relation.ReflTransGen T.Adj e.2)).card).choose r) =
      S.card.choose r := by
  have hcard_out : (S.filter fun x => ¬ Relation.ReflTransGen T.Adj e.2 x).card =
      S.card - (S.filter (Relation.ReflTransGen T.Adj e.2)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (Relation.ReflTransGen T.Adj e.2)
    omega
  have hnot : (S.powersetCard r).filter (fun A => ¬ e ∈ sampleEdges T A) =
      (S.powersetCard r).filter (· ⊆ S.filter (Relation.ReflTransGen T.Adj e.2)) ∪
        (S.powersetCard r).filter (· ⊆ S.filter fun x => ¬ Relation.ReflTransGen T.Adj e.2 x) := by
    ext A
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      mem_sampleEdges]
    constructor
    · rintro ⟨hA, h⟩
      by_cases hall : ∀ x ∈ A, Relation.ReflTransGen T.Adj e.2 x
      · exact Or.inl ⟨hA, fun x hx =>
          Finset.mem_filter.2 ⟨(Finset.mem_powersetCard.1 hA).1 hx, hall x hx⟩⟩
      · push Not at hall
        obtain ⟨y, hyA, hy⟩ := hall
        exact Or.inr ⟨hA, fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_powersetCard.1 hA).1 hx,
          fun hx' => h ⟨he, ⟨x, hx, hx'⟩, ⟨y, hyA, hy⟩⟩⟩⟩
    · rintro (⟨hA, h⟩ | ⟨hA, h⟩)
      · exact ⟨hA, fun ⟨_, _, ⟨y, hy, hy'⟩⟩ => hy' (Finset.mem_filter.1 (h hy)).2⟩
      · exact ⟨hA, fun ⟨_, ⟨x, hx, hx'⟩, _⟩ => (Finset.mem_filter.1 (h hx)).2 hx'⟩
  have hdisj : Disjoint
      ((S.powersetCard r).filter (· ⊆ S.filter (Relation.ReflTransGen T.Adj e.2)))
      ((S.powersetCard r).filter (· ⊆ S.filter fun x => ¬ Relation.ReflTransGen T.Adj e.2 x)) := by
    rw [Finset.disjoint_left]
    intro A hA hA'
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hA hA'
    obtain ⟨x, hx⟩ : A.Nonempty := Finset.card_pos.1 (hA.1.2 ▸ hr)
    exact (Finset.mem_filter.1 (hA'.2 hx)).2 (Finset.mem_filter.1 (hA.2 hx)).2
  have htotal := Finset.card_filter_add_card_filter_not (s := S.powersetCard r)
    (fun A => e ∈ sampleEdges T A)
  rw [hnot, Finset.card_union_of_disjoint hdisj, filter_powersetCard_subset,
    filter_powersetCard_subset, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.inter_eq_right.2 (Finset.filter_subset _ _),
    Finset.inter_eq_right.2 (Finset.filter_subset _ _), hcard_out] at htotal
  exact htotal

end Proof

open Classical in
/-- **Expected common branch length of two random tip samples.** Let $T$ be a finite rooted tree
with positive real edge weights $w_e$ and tip (leaf) set $S$ of $s$ tips. For an arc $e$ let $s(e)$
be the number of tips below $e$, those reachable from its child endpoint, that endpoint included,
and for $1 \le r \le s$ put

$$p_e(r) = 1 - \frac{\binom{s(e)}{r} + \binom{s - s(e)}{r}}{\binom{s}{r}},$$

with $\binom{m}{r} = 0$ for $r > m$. Then for $1 \le a, b \le s$ the average of the common branch
length $\mathrm{CBL}(T, A, B)$ over all pairs of an $a$-element set $A$ and a $b$-element set $B$
of tips, that is, its expectation when $A$ and $B$ are independent and uniformly distributed on the
$a$-element and on the $b$-element sets of tips, is

$$\mathbb{E}\,\mathrm{CBL}(T, A, B) = \sum_e w_e\, p_e(a)\, p_e(b),$$

the sum over the arcs $e$ of $T$.

Source: C. Tsirogiannis and B. Sandel, "Fast computations for measures of phylogenetic beta
diversity", PLoS ONE 11(4) (2016), e0151167, https://doi.org/10.1371/journal.pone.0151167:
Theorem 3 and its proof (p. 7), with the notation of "Terminology and Notation" (p. 3). -/
theorem expected_commonBranchLength {V : Type*} [Fintype V] [DecidableEq V]
    (T : Digraph V) [DecidableRel T.Adj] (root : V) (hT : T.IsRootedTree root)
    (w : V × V → ℝ) (hw : ∀ u v, T.Adj u v → 0 < w (u, v)) {a b : ℕ}
    (ha : 0 < a) (has : a ≤ T.leaves.card) (hb : 0 < b) (hbs : b ≤ T.leaves.card) :
    (𝔼 A ∈ (T.leaves.powersetCard a).attach, 𝔼 B ∈ (T.leaves.powersetCard b).attach,
        (commonBranchLength T root hT w hw A B (Finset.mem_powersetCard.1 A.2).1
          (Finset.mem_powersetCard.1 B.2).1
          (Finset.card_pos.1 (Nat.lt_of_lt_of_eq ha (Finset.mem_powersetCard.1 A.2).2.symm))
          (Finset.card_pos.1 (Nat.lt_of_lt_of_eq hb (Finset.mem_powersetCard.1 B.2).2.symm))).val) =
      ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
        w e *
          (1 - ((T.leaves.filter (Relation.ReflTransGen T.Adj e.2)).card.choose a +
              (T.leaves.card - (T.leaves.filter (Relation.ReflTransGen T.Adj e.2)).card).choose a :
                ℕ) / (T.leaves.card.choose a : ℝ)) *
          (1 - ((T.leaves.filter (Relation.ReflTransGen T.Adj e.2)).card.choose b +
              (T.leaves.card - (T.leaves.filter (Relation.ReflTransGen T.Adj e.2)).card).choose b :
                ℕ) / (T.leaves.card.choose b : ℝ)) := by
  set s := T.leaves.card with hs
  have hval : ∀ (A B : Finset V) (hA : A ⊆ T.leaves) (hB : B ⊆ T.leaves) (hAn : A.Nonempty)
      (hBn : B.Nonempty), (commonBranchLength T root hT w hw A B hA hB hAn hBn).val =
        ∑ e ∈ sampleEdges T A ∩ sampleEdges T B, w e :=
    fun A B hA hB hAn hBn => (commonBranchLength T root hT w hw A B hA hB hAn hBn).2
  simp only [hval]
  refine (expect_attach_attach _ _
    (fun A B => ∑ e ∈ sampleEdges T A ∩ sampleEdges T B, w e)).trans ?_
  simp only [sum_inter_sampleEdges T w]
  -- exchange the expectations with the sum over the arcs
  rw [Finset.expect_congr rfl fun A _ => Finset.expect_sum_comm _ _ _, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' : T.Adj e.1 e.2 := (Finset.mem_filter.1 he).2
  -- the fraction of the samples of size `r` that span `e`
  have hfrac : ∀ {r : ℕ}, 0 < r → r ≤ s →
      𝔼 A ∈ T.leaves.powersetCard r, (if e ∈ sampleEdges T A then (1 : ℝ) else 0) =
        1 - ((T.leaves.filter (Relation.ReflTransGen T.Adj e.2)).card.choose r +
          (s - (T.leaves.filter (Relation.ReflTransGen T.Adj e.2)).card).choose r : ℕ) /
            (s.choose r : ℝ) := by
    intro r hr hrs
    have hcount := card_filter_mem_sampleEdges (T := T) T.leaves he' hr
    have hpos : (0 : ℝ) < (s.choose r : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hrs)
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_powersetCard]
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpos.ne']
    exact_mod_cast hcount
  calc 𝔼 A ∈ T.leaves.powersetCard a, 𝔼 B ∈ T.leaves.powersetCard b,
        (if e ∈ sampleEdges T A then (1 : ℝ) else 0) *
          (if e ∈ sampleEdges T B then (1 : ℝ) else 0) * w e
      = ((𝔼 A ∈ T.leaves.powersetCard a, (if e ∈ sampleEdges T A then (1 : ℝ) else 0)) *
          𝔼 B ∈ T.leaves.powersetCard b, (if e ∈ sampleEdges T B then (1 : ℝ) else 0)) * w e := by
        rw [Finset.expect_mul_expect, Finset.expect_mul]
        refine Finset.expect_congr rfl fun A _ => ?_
        rw [Finset.expect_mul]
    _ = _ := by
        rw [hfrac ha has, hfrac hb hbs]
        ring

end Domains.Biology.Phylogenetics.CommonBranchLength
