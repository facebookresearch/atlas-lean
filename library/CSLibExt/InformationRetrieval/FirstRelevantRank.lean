/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Perm
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Basic.Real.Basic
import MathlibExt.Probability.Statistics.KruskalWallisRankSumMoments
import Mathlib.Tactic

/-!
# Where the first relevant document falls in a random ranking

A judge or a search engine ranks $N$ documents, $m$ of them relevant. If the ranking is drawn
uniformly among all $N!$ orders, at which rank does the first relevant document come on average, and
what is the mean of the reciprocal of this rank, the reciprocal rank? These are the scores of a
ranking that knows nothing, to which a real ranking is compared. The first relevant document comes
at the rank $(N + 1)/(m + 1)$ on average, and with one relevant document the mean reciprocal rank is
$H_N/N$, with the harmonic number $H_N = 1 + 1/2 + \dots + 1/N$.

* `firstRelevantRank`: for a ranked list of documents and a set of relevant documents, the rank of
  the first relevant document, one more than the length of the list when it holds none.
* `expect_firstRelevantRank`: for a ranking drawn uniformly among all orders of $N$ documents, $m$
  of them relevant, the mean rank of the first relevant document is $(N + 1)/(m + 1)$; for $m = 0$
  the rank is $N + 1$.
* `expect_inv_firstRelevantRank`: for a ranking drawn uniformly among all orders of $N$ documents,
  one of them relevant, the mean reciprocal rank is $H_N/N$.

**Reading.** In a shuffled deck of $52$ cards, the first ace comes at the position $53/5 = 10.6$ on
average. With one relevant document, a random ranking has the mean reciprocal rank $3/4$ for $N = 2$
and $7381/25200 \approx 0.29$ for $N = 10$ (tests).

## References

* E. M. Voorhees, *The TREC-8 Question Answering Track Report*, Proceedings of the Eighth Text
  REtrieval Conference (TREC-8), NIST Special Publication 500-246, 1999.
-/

@[expose] public section

namespace Cslib.InformationRetrieval

open Finset
open scoped BigOperators

/-- **The rank of the first relevant document of a ranked list.** Let $N$ documents be numbered
$0, \dots, N - 1$, let some of them be relevant, and let a ranked list put the documents
$d_1, \dots, d_k$ at the ranks $1, \dots, k$. The rank of the first relevant document is one more
than the number of ranks $i$ such that none of $d_1, \dots, d_i$ is relevant: it is the least $i$
with $d_i$ relevant when the list holds a relevant document, and $k + 1$ otherwise. In particular,
for a full ranking of the $N$ documents with at least one relevant document, it is the least rank
that holds a relevant document.

Source: introduced here, as notation. -/
def firstRelevantRank {N k : ℕ} (rel : Fin N → Prop) [DecidablePred rel] (r : Fin k → Fin N) :
    ℕ :=
  #{i | ∀ j ≤ i, ¬ rel (r j)} + 1

-- The documents ranked before every relevant document, read through the ranks.
private lemma card_leading_eq {N : ℕ} (rel : Fin N → Prop) [DecidablePred rel]
    (π : Equiv.Perm (Fin N)) :
    #{i | ∀ j ≤ i, ¬ rel (π j)} = #{d | ¬ rel d ∧ ∀ e, rel e → π.symm d < π.symm e} := by
  refine Finset.card_bij (fun i _ => π i) ?_ (fun i _ j _ h => π.injective h) ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    refine ⟨hi i le_rfl, fun e he => ?_⟩
    rw [Equiv.symm_apply_apply]
    by_contra hle
    rw [not_lt] at hle
    exact hi _ hle (by simpa using he)
  · intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd
    refine ⟨π.symm d, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    intro j hj hrel
    have := hd.2 (π j) hrel
    rw [Equiv.symm_apply_apply] at this
    exact absurd (this.trans_le hj) (lt_irrefl _)

-- A non-relevant document comes before every relevant one in exactly `N!/(m + 1)` orders: the
-- `m + 1` documents of `T` are exchanged by transpositions.
private lemma card_first_mul {N : ℕ} (rel : Fin N → Prop) [DecidablePred rel] {d : Fin N}
    (hd : ¬ rel d) :
    #({π : Equiv.Perm (Fin N) | ∀ e, rel e → π.symm d < π.symm e} :
      Finset (Equiv.Perm (Fin N))) * (#{e | rel e} + 1) = N.factorial := by
  set T : Finset (Fin N) := insert d ({e | rel e} : Finset (Fin N)) with hT
  have hdT : d ∉ ({e | rel e} : Finset (Fin N)) := by simpa using hd
  have hcardT : #T = #{e | rel e} + 1 := card_insert_of_notMem hdT
  -- the orders in which `t` comes first among the documents of `T`
  let A : Fin N → Finset (Equiv.Perm (Fin N)) :=
    fun t => {π | ∀ u ∈ T, u ≠ t → π.symm t < π.symm u}
  have hAd : A d = ({π : Equiv.Perm (Fin N) | ∀ e, rel e → π.symm d < π.symm e} :
      Finset (Equiv.Perm (Fin N))) := by
    ext π
    simp only [A, T, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h e he
      exact h e (Or.inr he) (fun h' => hd (h' ▸ he))
    · rintro h u (rfl | hu) hne
      · exact absurd rfl hne
      · exact h u hu
  have hA : ∀ t ∈ T, #(A t) = #(A d) := by
    intro t ht
    set σ := Equiv.swap t d
    have hσ : ∀ u, σ (σ u) = u := Equiv.swap_apply_self t d
    have hmem : ∀ u ∈ T, σ u ∈ T := by
      intro u hu
      simp only [σ, Equiv.swap_apply_def]
      split_ifs
      · exact mem_insert_self d _
      · exact ht
      · exact hu
    refine Finset.card_nbij' (fun π => π.trans σ) (fun π => π.trans σ) ?_ ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_coe, mem_filter] at hπ ⊢
      refine ⟨mem_univ _, fun u hu hne => ?_⟩
      replace hπ := hπ.2
      have h1 := hπ (σ u) (hmem u hu) (by
        intro h
        apply hne
        rw [← hσ u, h]
        simp [σ])
      simpa [Equiv.symm_trans_apply, σ, Equiv.swap_apply_left, Equiv.symm_swap] using h1
    · intro π hπ
      rw [Finset.mem_coe, mem_filter] at hπ ⊢
      refine ⟨mem_univ _, fun u hu hne => ?_⟩
      replace hπ := hπ.2
      have h1 := hπ (σ u) (hmem u hu) (by
        intro h
        apply hne
        rw [← hσ u, h]
        simp [σ])
      simpa [Equiv.symm_trans_apply, σ, Equiv.swap_apply_right, Equiv.symm_swap] using h1
    · intro π _
      ext i
      simp [hσ]
    · intro π _
      ext i
      simp [hσ]
  -- the events partition the orders
  have hunion : (Finset.univ : Finset (Equiv.Perm (Fin N))) = T.biUnion A := by
    ext π
    simp only [mem_univ, mem_biUnion, true_iff]
    obtain ⟨t, ht, hmin⟩ := T.exists_min_image (fun u => π.symm u) ⟨d, mem_insert_self d _⟩
    refine ⟨t, ht, ?_⟩
    simp only [A, mem_filter, mem_univ, true_and]
    intro u hu hne
    exact lt_of_le_of_ne (hmin u hu) (fun h => hne (π.symm.injective h).symm)
  have hdisj : (T : Set (Fin N)).PairwiseDisjoint A := by
    intro t _ t' _ htt'
    rw [Function.onFun, Finset.disjoint_left]
    intro π h1 h2
    simp only [A, mem_filter, mem_univ, true_and] at h1 h2
    exact lt_asymm (h1 t' ‹_› (Ne.symm htt')) (h2 t ‹_› htt')
  have htot : ∑ t ∈ T, #(A t) = N.factorial := by
    rw [← card_biUnion hdisj, ← hunion, card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [sum_congr rfl hA, sum_const, smul_eq_mul, hcardT, hAd] at htot
  rw [← htot, mul_comm]

/-- **For a ranking drawn uniformly among all orders of $N$ documents, $m$ of them relevant, the
mean rank of the first relevant document is $(N + 1)/(m + 1)$.** Let $N$ documents be numbered
$0, \dots, N - 1$, $m$ of them relevant, and let a ranking $\pi$ put the document $\pi(i)$ at the
rank $i + 1$, each of the $N!$ orders with the probability $1/N!$. Then the rank $R$ of the first
relevant document has the mean $(N + 1)/(m + 1)$. For $m = 0$ the rank is $N + 1$ in every order,
the value of the formula.

Source: derived here; for the first ace of a deck of $52$ cards, $N = 52$ and $m = 4$. -/
theorem expect_firstRelevantRank {N : ℕ} (rel : Fin N → Prop) [DecidablePred rel] :
    𝔼 π : Equiv.Perm (Fin N), (firstRelevantRank rel π : ℝ) = (N + 1) / (#{d | rel d} + 1) := by
  set m := #{d | rel d} with hmdef
  have hfact : (N.factorial : ℝ) ≠ 0 := by positivity
  have hsum : ∑ π : Equiv.Perm (Fin N), (#{d | ¬ rel d ∧ ∀ e, rel e → π.symm d < π.symm e} : ℝ) =
      (#{d | ¬ rel d} : ℝ) * (N.factorial / (m + 1)) := by
    have : ∀ π : Equiv.Perm (Fin N), (#{d | ¬ rel d ∧ ∀ e, rel e → π.symm d < π.symm e} : ℝ) =
        ∑ d ∈ ({d | ¬ rel d} : Finset (Fin N)),
          if ∀ e, rel e → π.symm d < π.symm e then (1 : ℝ) else 0 := by
      intro π
      rw [sum_boole, filter_filter]
    simp_rw [this]
    rw [sum_comm]
    have hd' : ∀ d ∈ ({d | ¬ rel d} : Finset (Fin N)),
        (∑ π : Equiv.Perm (Fin N), if ∀ e, rel e → π.symm d < π.symm e then (1 : ℝ) else 0) =
          N.factorial / (m + 1) := by
      intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      rw [sum_boole]
      have h := card_first_mul rel hd
      rw [← hmdef] at h
      rw [eq_div_iff (by positivity)]
      exact_mod_cast h
    rw [sum_congr rfl hd', sum_const, nsmul_eq_mul]
  have hcompl : (#{d | ¬ rel d} : ℝ) = N - m := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) rel
    rw [card_univ, Fintype.card_fin] at this
    rw [hmdef]
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast this
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_perm, Fintype.card_fin]
  simp only [firstRelevantRank, card_leading_eq, Nat.cast_add, Nat.cast_one, sum_add_distrib,
    sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum,
    hcompl]
  have hm' : (0 : ℝ) < m + 1 := by positivity
  field_simp
  ring

/-- **For a ranking drawn uniformly among all orders of $N$ documents, one of them relevant, the
mean reciprocal rank is $H_N/N$.** Let $N$ documents be numbered $0, \dots, N - 1$, let the document
$d$ be the only relevant one, and let a ranking $\pi$ put the document $\pi(i)$ at the rank $i + 1$,
each of the $N!$ orders with the probability $1/N!$. Then the reciprocal $1/R$ of the rank of $d$
has the mean $H_N/N$, with $H_N = 1 + 1/2 + \dots + 1/N$. The existence of $d$ implies $N \ge 1$.

Source: derived here; the mean reciprocal rank is the measure of E. M. Voorhees, *The TREC-8
Question Answering Track Report*, Proceedings of the Eighth Text REtrieval Conference (TREC-8), NIST
Special Publication 500-246, 1999. -/
theorem expect_inv_firstRelevantRank {N : ℕ} (d : Fin N) :
    𝔼 π : Equiv.Perm (Fin N), 1 / (firstRelevantRank (· = d) π : ℝ) = harmonic N / N := by
  have hrank : ∀ π : Equiv.Perm (Fin N), firstRelevantRank (· = d) π = (π.symm d : ℕ) + 1 := by
    intro π
    simp only [firstRelevantRank]
    congr 1
    have : ({i | ∀ j ≤ i, ¬ π j = d} : Finset (Fin N)) = Iio (π.symm d) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Iio]
      constructor
      · intro h
        by_contra hle
        rw [not_lt] at hle
        exact h _ hle (by simp)
      · intro h j hj hjd
        rw [← hjd, Equiv.symm_apply_apply] at h
        exact absurd (hj.trans_lt h) (lt_irrefl _)
    rw [this, Fin.card_Iio]
  simp_rw [hrank]
  push_cast
  rw [Fintype.expect_equiv (Equiv.inv (Equiv.Perm (Fin N)))
    (fun π : Equiv.Perm (Fin N) => 1 / (((π.symm d : ℕ) : ℝ) + 1))
    (fun π : Equiv.Perm (Fin N) => 1 / (((π d : ℕ) : ℝ) + 1)) (fun π => by simp)]
  have h := MathlibExt.Probability.Statistics.KruskalWallis.permAverage_apply
    (fun a : Fin N => 1 / (((a : ℕ) : ℝ) + 1)) d
  rw [MathlibExt.Probability.Statistics.KruskalWallis.permAverage] at h
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_perm, Fintype.card_fin, h]
  congr 1
  rw [harmonic, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  simp

end Cslib.InformationRetrieval
