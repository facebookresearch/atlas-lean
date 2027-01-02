/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace MathlibExt.GameTheory.RandomLeader

open Finset

/-- **Expected mistakes when following a uniformly random leader.**
For a finite set $L$ of current leaders and a list of binary rounds, each round giving every
expert's prediction $v$ and the outcome $b$, the value is $0$ on the empty list. On a round
$(v,b)$ followed by a list $T$, with $K$ the members $i$ of $L$ such that $v_i=b$, it is
$(|L|-|K|)/|L|$ plus the value for $K$ on $T$. When the leader set is nonempty before every
round, for instance when some member of $L$ is right at every round, this is the expected
number of mistakes made by predicting, at each round, as a uniformly random current leader
does. A round that takes a nonempty leader set to the empty set costs $1$. Each round
starting with the empty set costs $0$ by the convention that division by zero gives zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §18.1, Example 18.1.1, p. 312, describes choosing a surviving expert uniformly
for binary advice with a perfect expert. The recursive rational expression for each fixed
finite list of rounds is the formulation used here. -/
def expectedMistakes {E : Type*} (L : Finset E) : List ((E → Bool) × Bool) → ℚ
  | [] => 0
  | (v, b) :: tail =>
    let K := L.filter fun i => v i = b
    (L.card - K.card : ℕ) / (L.card : ℚ) + expectedMistakes K tail

private theorem charge (s d : ℕ) (hs : 0 < s) :
    (d : ℚ) / (s + d) + harmonic s ≤ harmonic (s + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpos : (0 : ℚ) < s + d := by positivity
    have hle : (s : ℚ) + d ≤ s + (d + 1) := by linarith
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℚ) ≤ d) hpos hle
    rw [← Nat.add_assoc, harmonic_succ]
    push_cast
    rw [add_div]; simp only [one_div] at *
    have eq : (s : ℚ) + (d + 1) = s + d + 1 := by ring
    calc
      _ = ((d : ℚ) / (s + (d + 1)) + harmonic s) + ((s : ℚ) + d + 1)⁻¹ := by rw [eq]; ring
      _ ≤ _ := add_le_add ((add_le_add hdiv (le_refl (harmonic s))).trans ih) le_rfl

private theorem bound {E : Type*} (L : Finset E) (rs : List ((E → Bool) × Bool))
    (perf : ∃ e ∈ L, ∀ r ∈ rs, r.1 e = r.2) : expectedMistakes L rs ≤ harmonic L.card - 1 := by
  induction rs generalizing L with
  | nil =>
    obtain ⟨e, he, _⟩ := perf
    have h := charge 1 (L.card - 1) (by decide)
    have card : 1 + (L.card - 1) = L.card := by have := card_pos.mpr ⟨e, he⟩; omega
    rw [card] at h; norm_num [harmonic_succ] at h
    have hn : (0 : ℚ) ≤ (L.card - 1 : ℕ) / ((1 : ℚ) + ↑(L.card - 1)) := by positivity
    change 0 ≤ _; linarith
  | cons r rs ih =>
    obtain ⟨e, he, hall⟩ := perf
    let K := L.filter fun i => r.1 i = r.2
    have hk : e ∈ K := mem_filter.mpr ⟨he, hall r (List.mem_cons_self ..)⟩
    have hl : K.card ≤ L.card := card_le_card (filter_subset ..)
    have cc : K.card + (L.card - K.card) = L.card := by omega
    have h := charge K.card (L.card - K.card) (card_pos.mpr ⟨e, hk⟩)
    rw [← Nat.cast_add, cc] at h
    have htail := ih K ⟨e, hk, fun r hr => hall r (List.mem_cons_of_mem _ hr)⟩
    change (↑(L.card - K.card) : ℚ) / L.card + expectedMistakes K rs ≤ _
    linarith

private theorem sharp {E : Type*} (L : Finset E) (e : E) (he : e ∈ L) :
    ∃ rs : List ((E → Bool) × Bool), rs.length + 1 = L.card ∧ (∀ r ∈ rs, r.1 e = r.2) ∧
      expectedMistakes L rs = harmonic L.card - 1 := by
  classical
  by_cases hx : ∃ v ∈ L, v ≠ e
  · obtain ⟨v, hv, hve⟩ := hx
    let K := L.erase v
    obtain ⟨rs, len, ok, hcost⟩ := sharp K e (mem_erase.mpr ⟨hve.symm, he⟩)
    let vote := fun i : E => decide (i ≠ v)
    have keep : (L.filter fun i => vote i = true) = K := by ext i; simp [vote, K, and_comm]
    have card : K.card + 1 = L.card := by
      dsimp [K]; rw [card_erase_of_mem hv]; have := card_pos.mpr ⟨v, hv⟩; omega
    refine ⟨(vote, true) :: rs, by simp [len, card.symm], ?_, ?_⟩
    · intro r hr; rcases List.mem_cons.mp hr with rfl | hr
      · simpa [vote] using hve.symm
      · exact ok r hr
    · change (↑(L.card - (L.filter fun i => vote i = true).card) : ℚ) / L.card + _ = _
      rw [keep, ← card, hcost, harmonic_succ]; push_cast; simp [one_div]; ring
  · have singleton : L = {e} := by
      ext v; simp only [mem_singleton]
      exact ⟨fun h => by_contra fun ne => hx ⟨v, h, ne⟩, fun eq => eq ▸ he⟩
    refine ⟨[], by simp [singleton], by simp, by simp [expectedMistakes, singleton, harmonic_succ]⟩
termination_by L.card
decreasing_by classical exact card_erase_lt_of_mem hv

/-- **Sharp harmonic mistake bound for following a random leader.**
With $n>0$ experts,
including one correct throughout, the mistake count has expectation no larger than $H_n-1$
on every finite sequence. For each $n$ a sequence of $n-1$ rounds attains the bound.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §18.1, Example 18.1.1, pp. 312–313, gives the expectation bound $H_n-1$ for
binary prediction with a perfect expert and states tightness for $T\ge n$. Attainment with
exactly $n-1$ rounds, including the empty run when $n=1$, is proved here. -/
theorem harmonic_mistake_bound (n : ℕ) (hn : 0 < n) :
    (∀ rs : List ((Fin n → Bool) × Bool), (∃ e, ∀ r ∈ rs, r.1 e = r.2) →
      expectedMistakes univ rs ≤ harmonic n - 1) ∧
    ∃ rs : List ((Fin n → Bool) × Bool), rs.length + 1 = n ∧ (∃ e, ∀ r ∈ rs, r.1 e = r.2) ∧
      expectedMistakes univ rs = harmonic n - 1 := by
  constructor
  · rintro rs ⟨e, he⟩; simpa using bound univ rs ⟨e, mem_univ e, he⟩
  · let e : Fin n := ⟨0, hn⟩
    obtain ⟨rs, len, ok, eq⟩ := sharp univ e (mem_univ _)
    exact ⟨rs, by simpa using len, ⟨e, ok⟩, by simpa using eq⟩

end MathlibExt.GameTheory.RandomLeader
