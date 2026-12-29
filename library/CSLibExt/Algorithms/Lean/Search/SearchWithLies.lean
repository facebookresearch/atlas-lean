/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.SortingNetworks.Bitonic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Search with lies

A responder thinks of one of $n$ numbers and answers $q$ yes-or-no questions, chosen one after the
other from the earlier answers, but may lie up to $k$ times. Can such adaptive questions beat the
Hamming bound of error-correcting codes? No: finding the number needs
$n \sum_{i \le k} \binom{q}{i} \le 2^q$, the same bound as for codes.

**Setting.** A questioning asks at each step a question, given as a map from the numbers to the
answers, chosen from the earlier answers, and guesses a number after $q$ answers. A responder who
thinks of $x$ and lies at the steps of a set $L$ gives the true answers for $x$, flipped at the
steps of $L$.

* `Questioning`, `Questioning.answers`, `Questioning.Finds`: questionings, the answers of a
  responder who lies at given steps, and finding the number despite up to $k$ lies.
* `Questioning.card_mul_sum_choose_le`: a questioning that finds one of $n$ numbers with $q$
  questions despite up to $k$ lies has $n \sum_{i \le k} \binom{q}{i} \le 2^q$.
* `ofCode`, `finds_ofCode`: a code with $n \ge 1$ words of length $q$ at distance at least $2k + 1$
  gives a questioning, whose questions do not depend on the answers, that finds the number despite
  up to $k$ lies.

**Reading.** Choosing the questions from the earlier answers does not beat the volume bound of
codes. A code that meets the bound with equality reaches it without adaptivity: the Hamming $(7, 4)$
code finds one of $16$ numbers with $7$ questions and one lie, and $16 \cdot 8 = 2^7$. With one lie,
one million numbers need at least $25$ questions.

## References

* S. M. Ulam, *Adventures of a Mathematician*, Scribner (1976).
* E. R. Berlekamp, *Block coding for the binary symmetric channel with noiseless, delayless
  feedback*, in H. B. Mann (ed.), *Error Correcting Codes*, Wiley (1968).
* R. W. Hamming, *Error Detecting and Error Correcting Codes*, Bell System Technical Journal 29
  (1950).
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.SearchWithLies

/-- **A questioning with $n$ numbers and $q$ yes-or-no questions.** At each step $t$ it asks a
question, given as the map that sends each of the $n$ numbers to its true answer, and chosen from
the answers of the steps before $t$; after the answers of the first $q$ steps it guesses a number.

Source: the game of S. M. Ulam, *Adventures of a Mathematician*, Scribner (1976); written here with
questions as maps from the numbers to the answers. -/
structure Questioning (n q : ℕ) where
  /-- The question of step $t$, chosen from the answers of the earlier steps.

  Source: introduced here as notation. -/
  ask : (t : ℕ) → (Fin t → Bool) → Fin n → Bool
  /-- The guess, from the answers of the first $q$ steps.

  Source: introduced here as notation. -/
  guess : (Fin q → Bool) → Fin n

namespace Questioning

variable {n q : ℕ}

/-- **The answers of a responder who thinks of $x$ and lies at the steps of $L$.** The answer at
step $t$ is the true answer for $x$ to the question of step $t$, which is chosen from the answers
before $t$, flipped when $t \in L$.

Source: the answers in the game of S. M. Ulam, *Adventures of a Mathematician*, Scribner (1976);
written here with the set $L$ of the steps at which the responder lies. -/
def answers (S : Questioning n q) (x : Fin n) (L : Finset ℕ) (t : ℕ) : Bool :=
  xor (S.ask t (fun s => S.answers x L s) x) (decide (t ∈ L))
termination_by t
decreasing_by exact s.isLt

/-- **The questioning finds the number despite up to $k$ lies.** For every number $x$ and every set
$L$ of at most $k$ of the first $q$ steps, the guess after the answers of a responder who thinks of
$x$ and lies exactly at the steps of $L$ is $x$.

Source: the game of S. M. Ulam, *Adventures of a Mathematician*, Scribner (1976), with up to $k$
lies; written here with the sets of lies. -/
def Finds (S : Questioning n q) (k : ℕ) : Prop :=
  ∀ x (L : Finset (Fin q)), #L ≤ k →
    S.guess (fun t => S.answers x (L.map Fin.valEmbedding) t) = x

/-- **For every questioning that finds one of $n$ numbers with $q$ yes-or-no questions despite up to
$k$ lies, with questions chosen from the earlier answers or not,
$n \sum_{i \le k} \binom{q}{i} \le 2^q$.** Let a questioning ask $q$ questions, each chosen from the
answers before it, and guess one of $n$ numbers, and suppose that it finds the number for every
responder who lies at most $k$ times. Then
$$n \sum_{i=0}^{k} \binom{q}{i} \le 2^q.$$
For $k = 0$ this is $n \le 2^q$.

Source: in substance, the volume bound of E. R. Berlekamp, *Block coding for the binary symmetric
channel with noiseless, delayless feedback*, in H. B. Mann (ed.), *Error Correcting Codes*, Wiley
(1968). Derived here: this form and its proof. -/
theorem card_mul_sum_choose_le {S : Questioning n q} {k : ℕ} (h : S.Finds k) :
    n * ∑ i ∈ range (k + 1), q.choose i ≤ 2 ^ q := by
  classical
  -- The sets of at most `k` lies, counted by their sizes.
  set T : Finset (Finset (Fin q)) := univ.filter fun L => #L ≤ k with hTdef
  have hT : #T = ∑ i ∈ range (k + 1), q.choose i := by
    rw [hTdef, card_filter, ← powerset_univ,
      sum_powerset_apply_card (f := fun m => if m ≤ k then 1 else 0), card_univ,
      Fintype.card_fin]
    calc ∑ m ∈ range (q + 1), q.choose m • (if m ≤ k then 1 else 0)
        = ∑ m ∈ range (q + k + 1), q.choose m • (if m ≤ k then 1 else 0) :=
          sum_subset (range_subset_range.2 (by omega)) fun m hm hnot => by
            rw [mem_range] at hm hnot
            rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
      _ = ∑ m ∈ range (k + 1), q.choose m • (if m ≤ k then 1 else 0) :=
          (sum_subset (range_subset_range.2 (by omega)) fun m hm hnot => by
            rw [mem_range] at hm hnot
            rw [ite_eq_right (by omega), smul_zero]).symm
      _ = ∑ m ∈ range (k + 1), q.choose m :=
          sum_congr rfl fun m hm => by
            rw [mem_range] at hm
            rw [ite_eq_left (by omega), smul_eq_mul, mul_one]
  -- The words of answers of a number and a set of lies.
  set w : Fin n × Finset (Fin q) → Fin q → Bool :=
    fun p t => S.answers p.1 (p.2.map Fin.valEmbedding) t with hw
  -- Distinct numbers, or distinct sets of lies, give distinct words.
  have hinj : Set.InjOn w ↑((univ : Finset (Fin n)) ×ˢ T) := by
    rintro ⟨x, L⟩ hp ⟨x', L'⟩ hp' heq
    simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, mem_coe, hTdef,
      mem_filter] at hp hp'
    have hx : x = x' := by
      rw [← h x L hp.2, ← h x' L' hp'.2]
      exact congrArg S.guess heq
    subst hx
    refine Prod.ext rfl ?_
    by_contra hne
    obtain ⟨t, ht⟩ : ∃ t, ¬ (t ∈ L ↔ t ∈ L') := by
      by_contra hall
      push Not at hall
      exact hne (Finset.ext hall)
    -- Before step `t` the answers agree, so the questions of step `t` agree.
    have hpre : (fun s : Fin (t : ℕ) => S.answers x (L.map Fin.valEmbedding) s) =
        fun s : Fin (t : ℕ) => S.answers x (L'.map Fin.valEmbedding) s := by
      funext s
      exact congrFun heq ⟨s, s.isLt.trans t.isLt⟩
    have hat := congrFun heq t
    simp only [hw] at hat
    rw [answers, answers, hpre, Bool.xor_right_inj] at hat
    -- Exactly one of the two lies at step `t`.
    have e : ∀ M : Finset (Fin q), ((t : ℕ) ∈ M.map Fin.valEmbedding ↔ t ∈ M) := fun M =>
      Finset.mem_map' Fin.valEmbedding
    rw [decide_eq_decide, e, e] at hat
    exact ht hat
  have hcard := Finset.card_le_card_of_injOn w (t := univ) (by intro p _; exact mem_univ _) hinj
  rw [card_product, card_univ, Fintype.card_fin, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, hT] at hcard
  exact hcard

end Questioning

variable {n q : ℕ}

/-- **The questioning of a code: ask the letters of the codeword, guess a nearest codeword.** For
$n \ge 1$ numbers and a code $C$ that gives each number a word of $q$ letters in
$\{\mathrm{false}, \mathrm{true}\}$, the question of step $t < q$ asks letter $t$ of the codeword,
whatever the earlier answers, and the questions of the steps $t \ge q$ are never used; the guess
after $q$ answers is a number whose codeword is nearest to the answers in Hamming distance, chosen
among the nearest ones.

Source: the decoding of a code by a nearest codeword, as in R. W. Hamming, *Error Detecting and
Error Correcting Codes*, Bell System Technical Journal 29 (1950); written here as a questioning
whose questions do not depend on the earlier answers. -/
noncomputable def ofCode [NeZero n] (C : Fin n → Fin q → Bool) : Questioning n q where
  ask t _ x := SortingNetworks.Bitonic.extendFalse (C x) t
  guess w := Classical.choose (Finset.exists_min_image univ (fun x => hammingDist (C x) w)
    univ_nonempty)

/-- **A code with $n \ge 1$ words of length $q$, any two at Hamming distance at least $2k + 1$,
finds the number with $q$ questions despite up to $k$ lies, with questions that do not depend on the
earlier answers.** Let $n \ge 1$ and let $C$ give each of $n$ numbers a word of $q$ letters in
$\{\mathrm{false}, \mathrm{true}\}$, such that the words of distinct numbers differ in at least
$2k + 1$ letters. Then the questioning that asks the letters of the codeword and guesses a nearest
codeword finds the number for every responder who lies at most $k$ times.

Source: the correction of $k$ errors by a code whose words are at distance at least $2k + 1$, from
R. W. Hamming, *Error Detecting and Error Correcting Codes*, Bell System Technical Journal 29
(1950). Derived here: this form, for the questioning of the code. -/
theorem finds_ofCode [NeZero n] {C : Fin n → Fin q → Bool} {k : ℕ}
    (hC : ∀ x y, x ≠ y → 2 * k + 1 ≤ hammingDist (C x) (C y)) : (ofCode C).Finds k := by
  classical
  intro x L hL
  -- The answers are the codeword of `x`, flipped at the lies.
  set w : Fin q → Bool := fun t => (ofCode C).answers x (L.map Fin.valEmbedding) t with hw
  have hwt : ∀ t : Fin q, w t = xor (C x t) (decide (t ∈ L)) := by
    intro t
    simp only [hw]
    rw [Questioning.answers]
    simp only [ofCode, SortingNetworks.Bitonic.extendFalse, t.isLt, ↓reduceDIte, Fin.eta]
    have e : (t : ℕ) ∈ L.map Fin.valEmbedding ↔ t ∈ L := Finset.mem_map' Fin.valEmbedding
    simp only [e]
  have hdist : hammingDist (C x) w = #L := by
    unfold hammingDist
    congr 1
    ext t
    rw [mem_filter, hwt]
    cases C x t <;> by_cases ht : t ∈ L <;> simp [ht]
  -- The guess is a nearest codeword, at distance at most `k`, hence `x`.
  obtain ⟨-, hmin⟩ := Classical.choose_spec
    (Finset.exists_min_image univ (fun y => hammingDist (C y) w) univ_nonempty)
  change ∀ y ∈ univ, hammingDist (C ((ofCode C).guess w)) w ≤ hammingDist (C y) w at hmin
  set g := (ofCode C).guess w
  have hg : hammingDist (C g) w ≤ k := (hmin x (mem_univ x)).trans (hdist ▸ hL)
  by_contra hne
  have h1 := hC g x hne
  have h2 := hammingDist_triangle (C g) w (C x)
  rw [hammingDist_comm w (C x), hdist] at h2
  omega

end Cslib.Algorithms.Lean.SearchWithLies
