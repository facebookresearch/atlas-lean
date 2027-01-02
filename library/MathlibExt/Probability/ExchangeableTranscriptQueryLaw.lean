/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Testing exchangeable inputs with distinct adaptive probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25; §7.1.1, Definition 7.1, p.
214. Vadhan treats bounded-query oracle averages and computational tests. The finite exchangeable
transcript law below describes a query-limited model, not a computational pseudorandomness
theorem.
-/

@[expose] public section
namespace MathlibExt.Probability.ExchangeableTranscriptQueryLaw
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}

/-- **Signed mass of one ordered answer transcript.** Given real weights $w_k$, one for each
support size $k$, an injective list `path` of $r$ coordinates and a set $b$ of positions
$j<r$ (the positions answered one), `prob w path b` is the sum of $w_{|S|}$ over all sets $S$ of
coordinates such that, for every $j<r$, the $j$-th queried coordinate lies in $S$ exactly when
$j\in b$. For arbitrary real weights this is a signed weight. It is the probability of the
transcript under a coordinate-exchangeable law on $N$ sites, with $w_k$ the probability of each
single support of size $k$, when the weights are nonnegative and
$\sum_{k=0}^{N}\binom Nk w_k=1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25; §7.1.1, Definition 7.1, p.
214. Vadhan gives a query model for estimating an oracle average. This transcript probability is
specialized to exchangeable Boolean populations. -/
noncomputable def prob (w : ℕ → ℝ) (path : Fin r ↪ I) (b : Finset (Fin r)) :=
  ∑ S : Finset I with ∀ j, (path j ∈ S ↔ j ∈ b),w S.card

/-- **A transcript's mass depends only on its number of ones.** Let $N$ be the number of
coordinates. For any real weights $w$, any injective list `path` of $r$ coordinates and any
answer set $b$ with $m$ elements, `prob w path b` equals
$\sum_{k=0}^{N-r}\binom{N-r}{k}\,w_{m+k}$: for $0\le k\le N-r$ there are $\binom{N-r}{k}$
consistent supports with $k$ ones among the uninspected coordinates, each of size $m+k$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25; §7.1.1, Definition 7.1, p.
214. The source studies oracle queries but does not give this hypergeometric transcript
comparison. Here the assumption is exchangeability and no repeated sites. -/
theorem leaf (w : ℕ → ℝ) (path : Fin r ↪ I) (b : Finset (Fin r)) :
    prob w path b =
      ∑ k ∈ range (Fintype.card I-r+1),((Fintype.card I-r).choose k : ℝ)*w (b.card+k) := by
  classical
  let U := univ.image path; let B := b.image path
  have sub : B ⊆ U := image_subset_image (subset_univ _)
  have ub : U.card=r := by simp [U,card_image_of_injective _ path.injective]
  have bs : B.card=b.card := card_image_of_injective _ path.injective
  let C := univ.filter (fun S : Finset I ↦ ∀ j, (path j ∈ S ↔ j ∈ b))
  have compatible S : S ∈ C ↔ S ∩ U=B := by
    simp only [C,mem_filter,mem_univ,true_and]; constructor
    · intro ok; ext i; constructor
      · intro h; obtain ⟨j,_,e⟩ := mem_image.mp (mem_inter.mp h).2; subst i
        exact mem_image.mpr ⟨j,(ok j).mp (mem_inter.mp h).1,rfl⟩
      · intro h; obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_inter.mpr ⟨(ok j).mpr hj,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
    · intro eq j; have z := Finset.ext_iff.mp eq (path j); simpa [U,B,path.injective.eq_iff] using z
  have images : C=Uᶜ.powerset.image (B ∪ ·) := by
    ext S; rw [compatible,mem_image]; constructor
    · intro h
      refine ⟨S \ U,mem_powerset.mpr (fun i hi ↦ mem_compl.mpr (mem_sdiff.mp hi).2),?_⟩
      ext i; have e := Finset.ext_iff.mp h i; simp only [mem_union,mem_sdiff,mem_inter] at *; tauto
    · rintro ⟨T,ht,rfl⟩; ext i; have dis := mem_powerset.mp ht; simp only [mem_inter,mem_union]
      have a : i ∈ B → i ∈ U := fun h ↦ sub h
      have d : i ∈ T → i ∉ U := fun h ↦ mem_compl.mp (dis h); tauto
  have sizeT : Uᶜ.card=Fintype.card I-r := by rw [card_compl,ub]
  have dis T (ht : T ∈ Uᶜ.powerset) : Disjoint B T := disjoint_left.mpr fun i hb hi ↦
     (mem_compl.mp (mem_powerset.mp ht hi)) (sub hb)
  have inj : Set.InjOn (B ∪ ·) (Uᶜ.powerset : Set (Finset I)) := by
    intro T ht V hv e; ext i; have eq := Finset.ext_iff.mp e i; simp only [mem_union] at eq
    by_cases h : i ∈ B
    · have n := disjoint_left.mp (dis T ht) h; have m := disjoint_left.mp (dis V hv) h; simp [n,m]
    · simpa [h] using eq
  change (∑ S ∈ C,w S.card)=_; rw [images,sum_image inj]
  have maps : Set.MapsTo Finset.card (Uᶜ.powerset : Set (Finset I))
      ↑(range (Fintype.card I-r+1)) := by
    intro T ht; apply mem_range.mpr; have e := card_le_card (mem_powerset.mp ht); omega
  rw [← sum_fiberwise_of_maps_to maps]; apply sum_congr rfl; intro k hk
  have sets : Uᶜ.powerset.filter (fun T ↦ T.card=k) = Uᶜ.powersetCard k := by ext; simp
  rw [sets]; have eq := sum_eq_card_nsmul (s := Uᶜ.powersetCard k) (f := fun T ↦ w (B ∪ T).card)
    (b := w (b.card+k)) (by
      intro T ht; obtain ⟨s,c⟩ := mem_powersetCard.mp ht
      rw [card_union_of_disjoint (dis T (mem_powerset.mpr s)),bs,c])
  simpa [card_powersetCard,sizeT,nsmul_eq_mul] using eq

/-- **Replacing each leaf's queries by one fixed list keeps the transcript distance.** Let
$p,q$ be real weight tables. Suppose that each answer set $b$ of positions $j<r$ comes with an
injective list `paths b` of exactly $r$ distinct coordinates (as at the leaves of a query tree
that makes exactly $r$ distinct queries on every path), and let `fixed` be one injective list of
$r$ coordinates. Then half the sum over all $b$ of
$|\mathrm{prob}\ p\ (\mathrm{paths}\ b)\ b-\mathrm{prob}\ q\ (\mathrm{paths}\ b)\ b|$ equals
the same expression with `fixed` in place of every `paths b`. For the probabilistic reading both
weight tables must be nonnegative and normalized.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25; §7.1.1, Definition 7.1, p.
214. Vadhan defines computational indistinguishability by tests. This is an exact distributional
comparison for distinct-query access to exchangeable inputs only. -/
theorem invariant (p q : ℕ → ℝ) (paths : Finset (Fin r) → Fin r ↪ I) (fixed : Fin r ↪ I) :
    (∑ b : Finset (Fin r),|prob p (paths b) b-prob q (paths b) b|)/2 =
      (∑ b : Finset (Fin r),|prob p fixed b-prob q fixed b|)/2 := by simp_rw [leaf]

end MathlibExt.Probability.ExchangeableTranscriptQueryLaw
