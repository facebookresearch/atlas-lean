/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Lemmas
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Best-first search by the ratio of prefix count to positive prefix probability

A language model (a policy) gives a probability to each next step, and an answer `y` (a proof, a
program) is sought that a checker accepts. Here the steps form a finite type `A`, and a policy gives
numbers `π(p, a) ≥ 0` with `∑_a π(p, a) ≤ 1` after every prefix `p`. The probability `π(p)` of a
prefix (`seqProb`) is the product of the probabilities of its steps, with `π(∅) = 1`. Its key
(`key`) is `(|p| + 1)/π(p)`, read as zero when `π(p) = 0`; `|p| + 1` counts the prefixes of `p`, the
empty one and `p` included. Best-first search (`IsBestFirstRun`) visits, at each step, an open
prefix of positive probability with the least key, where a prefix is open (`IsOpen`) if it was not
visited and is the empty prefix or a child of a visited prefix; ties are broken in any way.

* `card_le_of_key_le`: for every `C ≥ 0`, at most `C` prefixes `p`, of any length, have
  `|p| + 1 ≤ C π(p)`, that is, `π(p) > 0` and `(|p| + 1)/π(p) ≤ C`; the set of these prefixes is
  finite for every real `C`.
* `visits_le`: if `π(y) > 0`, a run of best-first search that has not visited `y` after `N`
  visits has `N + 1 ≤ (|y| + 1)/π(y)`, and it can always make one more visit; so every run with
  `⌊(|y| + 1)/π(y)⌋` visits visits `y` among them, whatever the breaking of ties.

For integers `d ≥ 1`, the stronger statement that `|p| + d ≤ C π(p)` on a nonempty finite set of
prefixes allows at most `C - d + 1` of them is proved by induction on the length. After removing the
first step `a`, each nonempty group satisfies the hypothesis for the policy after `a`, with `C π(∅,
a)` and `d + 1`. Before `y` is visited its shortest unvisited prefix is open, with a key at most
that of `y`, so the visited prefixes and `y` satisfy the count with `C = (|y| + 1)/π(y)`.

## References

* L. Orseau, L. H. S. Lelis, T. Lattimore and T. Weber, *Single-Agent Policy Tree Search with
  Guarantees*, NeurIPS 2018 (arXiv:1811.10928) (not read; unverified)
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.PolicyGuidedSearch

variable {A : Type*} [Fintype A]

/-! ### Probabilities and keys of prefixes -/

/-- **Product of step weights along a prefix.** Let $A$ be a set of steps and $\pi$ give a real
number $\pi(p, a)$ for every prefix $p$, a finite sequence of steps, and every step $a$. Put
$\pi(\emptyset) = 1$ and $\pi(a_1 \dots a_n) = \prod_{k=1}^{n} \pi(a_1 \dots a_{k-1}, a_k)$. This
product is a prefix probability when the step weights are nonnegative and sum to at most $1$ at
every prefix.

Source: The prefix probabilities in L. Orseau, L. H. S. Lelis, T. Lattimore and T. Weber,
*Single-Agent Policy Tree Search with Guarantees*, NeurIPS 2018 (not read; unverified), multiply
successive conditional probabilities. Here the product is defined for arbitrary real step
weights. -/
noncomputable def seqProb : (List A → A → ℝ) → List A → ℝ
  | _, [] => 1
  | π, a :: q => π [] a * seqProb (fun p b ↦ π (a :: p) b) q

/-- **The key of a prefix for best-first search.** Let $A$ be a set of steps, with real weights
$\pi(p,a)$ for every prefix $p$ and next step $a$. Write $\pi(p)$ for the product of the successive
step weights along $p$, with empty product $1$. The key of a prefix $p$ with $|p|$ steps is $(|p| +
1)/\pi(p)$, read as $0$ when $\pi(p) = 0$.

Source: the cost $d_0(n)/\pi(n)$ of Levin tree search, with $d_0(n)$ the depth of $n$ plus one, in
L. Orseau, L. H. S. Lelis, T. Lattimore and T. Weber, *Single-Agent Policy Tree Search with
Guarantees*, NeurIPS 2018, p. 2 (not read; unverified); here $d_0(p) = |p| + 1$. -/
noncomputable def key (π : List A → A → ℝ) (p : List A) : ℝ :=
  (p.length + 1) / seqProb π p

omit [Fintype A] in
-- The probability of a prefix followed by one step.
private theorem seqProb_append_singleton (π : List A → A → ℝ) (p : List A) (a : A) :
    seqProb π (p ++ [a]) = seqProb π p * π p a := by
  induction p generalizing π with
  | nil => simp [seqProb]
  | cons b p ih => simp only [List.cons_append, seqProb, ih]; ring

-- A step has probability at most `1`.
private theorem le_one_of_policy {π : List A → A → ℝ} (hπ0 : ∀ p a, 0 ≤ π p a)
    (hπ1 : ∀ p, ∑ a, π p a ≤ 1) (p : List A) (a : A) : π p a ≤ 1 :=
  (single_le_sum (fun b _ ↦ hπ0 p b) (mem_univ a)).trans (hπ1 p)

omit [Fintype A] in
-- Probabilities of prefixes are nonnegative.
private theorem seqProb_nonneg {π : List A → A → ℝ} (hπ0 : ∀ p a, 0 ≤ π p a) (p : List A) :
    0 ≤ seqProb π p := by
  induction p generalizing π with
  | nil => simp [seqProb]
  | cons a q ih => exact mul_nonneg (hπ0 [] a) (ih fun p b ↦ hπ0 _ b)

-- Extending a prefix does not increase its probability.
private theorem seqProb_append_le {π : List A → A → ℝ} (hπ0 : ∀ p a, 0 ≤ π p a)
    (hπ1 : ∀ p, ∑ a, π p a ≤ 1) (p r : List A) : seqProb π (p ++ r) ≤ seqProb π p := by
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r a ih =>
    rw [← List.append_assoc, seqProb_append_singleton]
    exact (mul_le_of_le_one_right (seqProb_nonneg hπ0 _) (le_one_of_policy hπ0 hπ1 _ a)).trans ih

/-! ### Counting the prefixes of small key -/

-- If `|p| + d ≤ C π(p)` on a nonempty finite set `T` of prefixes of length at most `n`, then
-- `|T| ≤ C - d + 1`.
private theorem card_le_aux : ∀ (n : ℕ) (π : List A → A → ℝ), (∀ p a, 0 ≤ π p a) →
    (∀ p, ∑ a, π p a ≤ 1) → ∀ (C : ℝ) (d : ℕ) (T : Finset (List A)), (∀ p ∈ T, p.length ≤ n) →
      (∀ p ∈ T, (p.length + d : ℝ) ≤ C * seqProb π p) → T.Nonempty → (T.card : ℝ) ≤ C - d + 1 := by
  classical
  intro n
  induction n with
  | zero =>
    intro π _ _ C d T hlen hT hne
    -- Only the empty prefix has length `0`.
    have hsub : T ⊆ {[]} := fun p hp ↦ by
      rw [mem_singleton, ← List.length_eq_zero_iff]; exact Nat.le_zero.1 (hlen p hp)
    obtain ⟨p, hp⟩ := hne
    have hp0 : p = [] := mem_singleton.1 (hsub hp)
    have h1 := hT p hp
    rw [hp0] at h1
    simp only [List.length_nil, Nat.cast_zero, zero_add, seqProb, mul_one] at h1
    have : (T.card : ℝ) ≤ 1 := by exact_mod_cast (card_le_card hsub).trans (card_singleton _).le
    linarith
  | succ n ih =>
    intro π hπ0 hπ1 C d T hlen hT hne
    -- The subtrees: `T_a = {q | a :: q ∈ T}`.
    set S : A → Finset (List A) := fun a ↦ (T.filter fun p ↦ p.head? = some a).image List.tail
    have hcardS : ∀ a, (S a).card = (T.filter fun p ↦ p.head? = some a).card := by
      intro a
      refine card_image_of_injOn fun p hp q hq hpq ↦ ?_
      simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
      obtain ⟨-, hp⟩ := hp
      obtain ⟨-, hq⟩ := hq
      rw [← List.cons_head?_tail hp, ← List.cons_head?_tail hq, hpq]
    have hmemS : ∀ a q, q ∈ S a ↔ a :: q ∈ T := by
      intro a q
      simp only [S, mem_image, mem_filter]
      constructor
      · rintro ⟨p, ⟨hp, hpa⟩, rfl⟩
        rwa [List.cons_head?_tail hpa]
      · intro h
        exact ⟨a :: q, ⟨h, rfl⟩, rfl⟩
    -- The card of `T` splits by the first step.
    have hsplit : T.card = (T.filter fun p ↦ p = []).card + ∑ a, (S a).card := by
      rw [card_eq_sum_card_fiberwise (f := List.head?) (t := univ) (fun _ _ ↦ mem_univ _),
        Fintype.sum_option]
      simp only [hcardS, List.head?_eq_none_iff]
    -- Bounds on the subtrees.
    have hS : ∀ a, (S a).Nonempty → ((S a).card : ℝ) ≤ C * π [] a - d := by
      intro a hne'
      have := ih (fun p b ↦ π (a :: p) b) (fun p b ↦ hπ0 _ b) (fun p ↦ hπ1 _) (C * π [] a) (d + 1)
        (S a) (fun q hq ↦ by
          have := hlen _ ((hmemS a q).1 hq)
          simp only [List.length_cons] at this; omega)
        (fun q hq ↦ by
          have h1 := hT _ ((hmemS a q).1 hq)
          simp only [List.length_cons, seqProb] at h1
          push_cast at h1 ⊢
          linarith) hne'
      push_cast at this
      linarith
    -- `C ≥ 0`.
    have hC : 0 ≤ C := by
      obtain ⟨p, hp⟩ := hne
      have h1 := hT p hp
      by_contra hneg
      push Not at hneg
      have := mul_nonpos_of_nonpos_of_nonneg hneg.le (seqProb_nonneg hπ0 p)
      rcases Nat.eq_zero_or_pos (p.length + d) with h0 | hpos
      · obtain ⟨hl, rfl⟩ : p.length = 0 ∧ d = 0 := by omega
        rw [List.length_eq_zero_iff.1 hl] at h1
        simp [seqProb] at h1
        linarith
      · have : (0 : ℝ) < p.length + d := by exact_mod_cast hpos
        linarith
    -- Sum over the nonempty subtrees.
    set U := univ.filter fun a ↦ (S a).Nonempty
    have hU' : (∑ a, ((S a).card : ℝ)) = ∑ a ∈ U, ((S a).card : ℝ) := by
      rw [← sum_filter_add_sum_filter_not univ fun a ↦ (S a).Nonempty]
      have h0 : ∑ a ∈ univ.filter (fun a ↦ ¬ (S a).Nonempty), ((S a).card : ℝ) = 0 :=
        sum_eq_zero fun a ha ↦ by
          rw [mem_filter, not_nonempty_iff_eq_empty] at ha; simp [ha.2]
      rw [h0, add_zero]
    have hsum : (∑ a, ((S a).card : ℝ)) ≤ C - d * U.card := by
      rw [hU']
      calc ∑ a ∈ U, ((S a).card : ℝ) ≤ ∑ a ∈ U, (C * π [] a - d) :=
            sum_le_sum fun a ha ↦ hS a (mem_filter.1 ha).2
        _ = C * ∑ a ∈ U, π [] a - d * U.card := by
            rw [sum_sub_distrib, mul_sum, sum_const, nsmul_eq_mul]; ring
        _ ≤ C * 1 - d * U.card := by
            gcongr
            exact (sum_le_sum_of_subset_of_nonneg (subset_univ U)
              fun a _ _ ↦ hπ0 [] a).trans (hπ1 [])
        _ = C - d * U.card := by ring
    have hcast : (T.card : ℝ) = (T.filter fun p ↦ p = []).card + ∑ a, ((S a).card : ℝ) := by
      rw [hsplit]; push_cast; rfl
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    by_cases hnil : [] ∈ T
    · -- The root is in `T`, so `d ≤ C`.
      have h1 := hT [] hnil
      simp only [List.length_nil, Nat.cast_zero, zero_add, seqProb, mul_one] at h1
      have hf : (T.filter fun p ↦ p = []).card = 1 := by
        rw [card_eq_one]
        refine ⟨[], ?_⟩
        ext p
        simp only [mem_filter, mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hnil, h⟩⟩
      rw [hcast, hf]
      push_cast
      rcases U.eq_empty_or_nonempty with hU | hU
      · rw [hU', hU, sum_empty]; linarith
      · have : (1 : ℝ) ≤ U.card := by exact_mod_cast card_pos.2 hU
        nlinarith
    · have hf : (T.filter fun p ↦ p = []).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro p hp h; exact hnil (h ▸ hp)
      -- Some subtree is nonempty.
      have hU : U.Nonempty := by
        obtain ⟨p, hp⟩ := hne
        obtain ⟨a, q, rfl⟩ : ∃ a q, p = a :: q := by
          cases p with
          | nil => exact absurd hp hnil
          | cons a q => exact ⟨a, q, rfl⟩
        exact ⟨a, mem_filter.2 ⟨mem_univ _, ⟨q, (hmemS a q).2 hp⟩⟩⟩
      have : (1 : ℝ) ≤ U.card := by exact_mod_cast card_pos.2 hU
      rw [hcast, hf]
      push_cast
      nlinarith

/-- **Counting positive-probability prefixes below a key threshold for a policy on a finite
alphabet.** Let $A$ be a finite set of steps and $\pi$ a policy: numbers $\pi(p, a) \ge 0$ for every
prefix $p$ (a finite sequence of steps) and step $a$, with $\sum_a \pi(p, a) \le 1$ for every $p$.
The probability $\pi(p)$ of a prefix is the product of the probabilities of its steps, each given
the prefix before it, with $\pi(\emptyset) = 1$; $|p|$ is the number of steps of $p$. Let $C$ be
real.

1. If $C \ge 0$, every finite set of prefixes $p$ with $|p| + 1 \le C \pi(p)$ (that is, with
   $\pi(p) > 0$ and $(|p| + 1)/\pi(p) \le C$) has at most $C$ elements.
2. The set of all prefixes $p$ with $|p| + 1 \le C \pi(p)$ is finite.
3. If $C \ge 0$, this set has at most $C$ elements.

Source: derived here. The bound on the number of expansions of Levin tree search before a target,
Theorem 3, p. 4, of L. Orseau, L. H. S. Lelis, T. Lattimore and T. Weber, *Single-Agent Policy Tree
Search with Guarantees*, NeurIPS 2018 (not read; unverified), is a bound of the same kind. -/
theorem card_le_of_key_le {π : List A → A → ℝ} (hπ0 : ∀ p a, 0 ≤ π p a) (hπ1 : ∀ p, ∑ a, π p a ≤ 1)
    (C : ℝ) :
    (0 ≤ C → ∀ T : Finset (List A), (∀ p ∈ T, (p.length + 1 : ℝ) ≤ C * seqProb π p) →
      (T.card : ℝ) ≤ C) ∧
    {p : List A | (p.length + 1 : ℝ) ≤ C * seqProb π p}.Finite ∧
    (0 ≤ C → ({p : List A | (p.length + 1 : ℝ) ≤ C * seqProb π p}.ncard : ℝ) ≤ C) := by
  have h1 : 0 ≤ C → ∀ T : Finset (List A), (∀ p ∈ T, (p.length + 1 : ℝ) ≤ C * seqProb π p) →
      (T.card : ℝ) ≤ C := by
    intro hC T hT
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simpa using hC
    · have := card_le_aux (T.sup List.length) π hπ0 hπ1 C 1 T (fun p hp ↦ le_sup hp)
        (fun p hp ↦ by exact_mod_cast hT p hp) hne
      push_cast at this
      linarith
  -- Probabilities of prefixes are at most `1`, so the lengths are at most `C`.
  have hfin : {p : List A | (p.length + 1 : ℝ) ≤ C * seqProb π p}.Finite := by
    refine (List.finite_length_le A ⌊C⌋₊).subset fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq] at hp ⊢
    have hle : seqProb π p ≤ 1 := by
      simpa [seqProb] using seqProb_append_le hπ0 hπ1 [] p
    have h0 := seqProb_nonneg hπ0 p
    have hCp : 0 ≤ C := by
      by_contra h
      push Not at h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h.le h0]
    refine Nat.le_floor ?_
    nlinarith
  refine ⟨h1, hfin, fun hC ↦ ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact h1 hC _ fun p hp ↦ by simpa using hp

/-! ### Best-first search -/

/-- **An open prefix after some visits of a tree search.** Let $A$ be a set of steps and $v_0, v_1,
\dots$ prefixes, finite sequences of steps. A prefix $q$ is open after the visits $v_0, \dots,
v_{i-1}$ if it is none of them and it is either the empty prefix or $v_j$ followed by one step, for
some $j < i$.

Source: introduced here. -/
def IsOpen (v : ℕ → List A) (i : ℕ) (q : List A) : Prop :=
  (∀ j < i, v j ≠ q) ∧ (q = [] ∨ ∃ j < i, ∃ a, q = v j ++ [a])

/-- **A run of best-first search in the order of the keys.** Let $A$ be a finite set of steps with
real weights $\pi(p,a)$ for prefix $p$ and next step $a$. Let $\pi(p)$ be the product of successive
weights along $p$, with empty product $1$. Its key is $(|p|+1)/\pi(p)$, with $|p|$ the length and
division by zero read as zero. A run of $N$ visits chooses at each visit an unvisited prefix that is
empty or a child of a previously visited prefix, minimizing the key among such prefixes with
strictly positive product. The chosen prefix must itself have strictly positive product; ties are
arbitrary.

Source: The least-cost expansion rule of Levin tree search in L. Orseau, L. H. S. Lelis, T.
Lattimore and T. Weber, *Single-Agent Policy Tree Search with Guarantees*, NeurIPS 2018 (not read;
unverified). Here a finite sequence of visits specifies a run with arbitrary tie breaking. -/
def IsBestFirstRun (π : List A → A → ℝ) (v : ℕ → List A) (N : ℕ) : Prop :=
  ∀ i < N, IsOpen v i (v i) ∧ 0 < seqProb π (v i) ∧
    ∀ q, IsOpen v i q → 0 < seqProb π q → key π (v i) ≤ key π q

omit [Fintype A] in
-- Openness after `i` visits depends only on these visits.
private theorem isOpen_congr {v w : ℕ → List A} {i : ℕ} (h : ∀ j < i, w j = v j) (q : List A) :
    IsOpen w i q ↔ IsOpen v i q := by
  unfold IsOpen
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj ↦ h j hj ▸ h1 j hj, ?_⟩
    rcases h2 with h2 | ⟨j, hj, a, rfl⟩
    · exact Or.inl h2
    · exact Or.inr ⟨j, hj, a, by rw [h j hj]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj ↦ (h j hj).symm ▸ h1 j hj, ?_⟩
    rcases h2 with h2 | ⟨j, hj, a, rfl⟩
    · exact Or.inl h2
    · exact Or.inr ⟨j, hj, a, by rw [h j hj]⟩

omit [Fintype A] in
-- If `y` was not visited, its shortest unvisited prefix is open.
private theorem exists_isOpen_take (v : ℕ → List A) (i : ℕ) {y : List A}
    (hy : ∀ j < i, v j ≠ y) : ∃ m ≤ y.length, IsOpen v i (y.take m) := by
  classical
  have hex : ∃ m, ∀ j < i, v j ≠ y.take m := ⟨y.length, by rwa [List.take_length]⟩
  set m := Nat.find hex
  have hm : ∀ j < i, v j ≠ y.take m := Nat.find_spec hex
  have hmle : m ≤ y.length := Nat.find_min' hex (by rwa [List.take_length])
  refine ⟨m, hmle, hm, ?_⟩
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · exact Or.inl (by rw [h0, List.take_zero])
  · obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hnot : ¬ ∀ j < i, v j ≠ y.take m' := Nat.find_min hex (by omega)
    push Not at hnot
    obtain ⟨j, hj, hvj⟩ := hnot
    refine Or.inr ⟨j, hj, y[m']'(by omega), ?_⟩
    rw [hm', hvj, List.take_succ_eq_append_getElem]

-- A prefix of `y` has a key at most that of `y`.
private theorem key_take_le {π : List A → A → ℝ} (hπ0 : ∀ p a, 0 ≤ π p a)
    (hπ1 : ∀ p, ∑ a, π p a ≤ 1) {y : List A} (hy : 0 < seqProb π y) (m : ℕ) :
    0 < seqProb π (y.take m) ∧ key π (y.take m) ≤ key π y := by
  have hle : seqProb π y ≤ seqProb π (y.take m) := by
    simpa using seqProb_append_le hπ0 hπ1 (y.take m) (y.drop m)
  refine ⟨hy.trans_le hle, ?_⟩
  unfold key
  refine div_le_div₀ (by positivity) ?_ hy hle
  have : (y.take m).length ≤ y.length := List.length_take_le' _ _
  exact_mod_cast Nat.add_le_add_right this 1

/-- **Visit bound for best-first search among positive-probability prefixes of a policy on a finite
alphabet.** Let $A$ be a finite set of steps and $\pi$ a policy: numbers $\pi(p, a) \ge 0$ for every
prefix $p$ (a finite sequence of steps) and step $a$, with $\sum_a \pi(p, a) \le 1$ for every $p$.
The probability $\pi(p)$ of a prefix is the product of the probabilities of its steps, each given
the prefix before it, with $\pi(\emptyset) = 1$; $|p|$ is the number of steps of $p$. A prefix is
open after some visits if it was not visited and it is the empty prefix or a child of a visited
prefix. A run of $N$ visits of best-first search is a sequence $v_0, \dots, v_{N-1}$ of prefixes
such that each $v_i$ is open after $v_0, \dots, v_{i-1}$, has $\pi(v_i) > 0$, and has $(|v_i| +
1)/\pi(v_i) \le (|q| + 1)/\pi(q)$ for every prefix $q$ open after $v_0, \dots, v_{i-1}$ with
$\pi(q) > 0$; ties are broken in any way. Let $y$ be a prefix with $\pi(y) > 0$.

1. Every run of $N$ visits none of which is $y$ has $N + 1 \le (|y| + 1)/\pi(y)$.
2. Every such run is the beginning of a run of $N + 1$ visits.
3. Every run of $\lfloor (|y| + 1)/\pi(y) \rfloor$ visits visits $y$.

Source: for one target and no cuts of states, items 1 and 3 are Theorem 3, p. 4, with Theorem 2 and
its proof, of L. Orseau, L. H. S. Lelis, T. Lattimore and T. Weber, *Single-Agent Policy Tree Search
with Guarantees*, NeurIPS 2018 (arXiv:1811.10928) (not read; unverified): tree search that expands
the frontier in the order of $d_0(n)/\pi(n)$, with $d_0(n)$ the depth of $n$ plus one (p. 2),
reaches a target within $\min_n d_0(n)/\pi(n)$ expansions. Derived here: item 2, with its proof. -/
theorem visits_le {π : List A → A → ℝ} (hπ0 : ∀ p a, 0 ≤ π p a) (hπ1 : ∀ p, ∑ a, π p a ≤ 1)
    {y : List A} (hy : 0 < seqProb π y) :
    (∀ (v : ℕ → List A) (N : ℕ), IsBestFirstRun π v N → (∀ i < N, v i ≠ y) →
      (N + 1 : ℝ) ≤ (y.length + 1) / seqProb π y) ∧
    (∀ (v : ℕ → List A) (N : ℕ), IsBestFirstRun π v N → (∀ i < N, v i ≠ y) →
      ∃ w : ℕ → List A, IsBestFirstRun π w (N + 1) ∧ ∀ i < N, w i = v i) ∧
    ∀ v : ℕ → List A, IsBestFirstRun π v ⌊(y.length + 1) / seqProb π y⌋₊ →
      ∃ i < ⌊(y.length + 1) / seqProb π y⌋₊, v i = y := by
  classical
  have hκ0 : 0 ≤ key π y := by unfold key; positivity
  have part1 : ∀ (v : ℕ → List A) (N : ℕ), IsBestFirstRun π v N → (∀ i < N, v i ≠ y) →
      (N + 1 : ℝ) ≤ key π y := by
    intro v N hv hyv
    -- Every visit has a key at most that of `y`.
    have hkey : ∀ i < N, key π (v i) ≤ key π y := by
      intro i hi
      obtain ⟨m, -, hm⟩ := exists_isOpen_take v i fun j hj ↦ hyv j (by omega)
      obtain ⟨hpos, hle⟩ := key_take_le hπ0 hπ1 hy m
      exact ((hv i hi).2.2 _ hm hpos).trans hle
    -- The visited prefixes and `y` are `N + 1` prefixes of key at most that of `y`.
    have hinj : Set.InjOn v ↑(range N) := by
      intro i hi j hj hij
      simp only [coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hv j hj).1.1 i h hij
      · exact (hv i hi).1.1 j h hij.symm
    set T := insert y ((range N).image v)
    have hyT : y ∉ (range N).image v := by
      rw [mem_image]; rintro ⟨i, hi, hiy⟩; exact hyv i (mem_range.1 hi) hiy
    have hcard : T.card = N + 1 := by
      rw [card_insert_of_notMem hyT, card_image_of_injOn hinj, card_range]
    have hT : ∀ p ∈ T, (p.length + 1 : ℝ) ≤ key π y * seqProb π p := by
      intro p hp
      have hcond : 0 < seqProb π p ∧ key π p ≤ key π y := by
        rcases mem_insert.1 hp with rfl | hp
        · exact ⟨hy, le_rfl⟩
        · obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
          exact ⟨(hv i (mem_range.1 hi)).2.1, hkey i (mem_range.1 hi)⟩
      have := hcond.2
      unfold key at this
      rwa [div_le_iff₀ hcond.1] at this
    have := (card_le_of_key_le hπ0 hπ1 (key π y)).1 hκ0 T hT
    rw [hcard] at this
    exact_mod_cast this
  refine ⟨part1, fun v N hv hyv ↦ ?_, fun v hv ↦ ?_⟩
  · -- The next visit: an open prefix of positive probability with the least key.
    set O := (insert [] (((range N).image v).biUnion fun p ↦ univ.image fun a ↦ p ++ [a])).filter
      fun q ↦ IsOpen v N q ∧ 0 < seqProb π q
    have hmemO : ∀ q, IsOpen v N q → 0 < seqProb π q → q ∈ O := by
      intro q hq hpos
      refine mem_filter.2 ⟨?_, hq, hpos⟩
      rcases hq.2 with rfl | ⟨j, hj, a, rfl⟩
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_biUnion.2 ⟨v j, mem_image_of_mem _ (mem_range.2 hj),
          mem_image.2 ⟨a, mem_univ _, rfl⟩⟩)
    obtain ⟨m, -, hm⟩ := exists_isOpen_take v N hyv
    have hne : O.Nonempty := ⟨_, hmemO _ hm (key_take_le hπ0 hπ1 hy m).1⟩
    obtain ⟨q, hqO, hqmin⟩ := exists_min_image O (key π) hne
    obtain ⟨hqopen, hqpos⟩ := (mem_filter.1 hqO).2
    set w : ℕ → List A := fun i ↦ if i < N then v i else q
    have hwv : ∀ i < N, w i = v i := fun i hi ↦ by simp [w, hi]
    refine ⟨w, fun i hi ↦ ?_, hwv⟩
    have hcongr : ∀ q', IsOpen w i q' ↔ IsOpen v i q' :=
      isOpen_congr fun j hj ↦ hwv j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hiN
    · rw [hwv i hi, hcongr]
      refine ⟨(hv i hi).1, (hv i hi).2.1, fun q' hq' hpos ↦ ?_⟩
      exact (hv i hi).2.2 q' ((hcongr q').1 hq') hpos
    · subst hiN
      have hwN : w i = q := by simp [w]
      rw [hwN, hcongr]
      exact ⟨hqopen, hqpos, fun q' hq' hpos ↦ hqmin q' (hmemO q' ((hcongr q').1 hq') hpos)⟩
  · by_contra h
    push Not at h
    have h1 := part1 v ⌊(y.length + 1) / seqProb π y⌋₊ hv h
    have h2 := Nat.lt_floor_add_one ((y.length + 1) / seqProb π y)
    unfold key at h1
    linarith

end Cslib.MachineLearning.PolicyGuidedSearch
