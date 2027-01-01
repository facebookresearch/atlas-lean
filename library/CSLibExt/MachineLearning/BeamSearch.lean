/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # How wide must a beam be? As wide as the number of near-optimal prefixes

An answer is built token by token (or a proof step by step). A value model estimates how good the
best completion of a prefix is, and beam search keeps, at every length, the `k` prefixes with the
largest estimates. Here the tokens form a finite nonempty type `A`, a sequence of `H` tokens has a
score `f`, the value `V(p)` of a prefix `p` (`prefixValue`) is the largest score of a sequence of
`H` tokens that begins with `p`, and `V* = V(∅)` is the best score. The estimates `V̂` are any
numbers within `ε` of the values on the nonempty prefixes of at most `H` tokens: the output of a
value model or the average of rollouts. A run of beam search (`IsBeamRun`) starts from the empty
prefix and keeps, at each length `t < H`, `min(k, number of children)` children of the prefixes
kept at length `t`, so that no child left out has a larger estimate than a child kept; ties are
broken in any way. `N_t` (`nearOptimalCount`) is the number of prefixes of length `t` with
`V ≥ V* - 2ε`: it counts these prefixes only, not the `|A|^t` prefixes of length `t` in all.

* `prefixValue_spec`: the value of a prefix is the largest score of its completions, and the beam
  at length `t` consists of prefixes of length `t`.
* `exists_mem_beam_ge`: for `k ≥ 1`, every run keeps at each length `t ≤ H` a prefix with
  `V ≥ V* - 2εt`, so a beam of width `1` already ends within `2εH` of the best score.
* `exists_mem_beam_eq`: if `N_t ≤ k` for `1 ≤ t ≤ H`, every run keeps at each length a prefix with
  `V = V*` and ends with a best sequence: a beam as wide as the largest number of prefixes of one
  length whose value is within `2ε` of the best keeps a best sequence.
* `exists_beam_lt`: for `ε ≥ 0` and `1 ≤ t ≤ H`, if `k` is at most the number of prefixes of length
  `t` with `V* - 2ε ≤ V < V*`, or if only one sequence has the best score and `k < N_t`, there are
  estimates within `ε` and a run that keeps no prefix with `V = V*` at length `t` and no best
  sequence at the end. In particular, when the best sequence is unique, a beam narrower than `N_t`
  for some `t` can lose it.

So a beam of width `max_t N_t` is enough, whatever the number `|A|^t` of prefixes. The proofs
follow one prefix with the best value: it has a child with the same value, and that child can be
left out only when every kept child has an estimate at least its own, hence a value at least
`V* - 2ε`.

## References

* B. T. Lowerre, *The Harpy Speech Recognition System*, PhD thesis, Carnegie Mellon University,
  1976 (not read; unverified)
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.BeamSearch

variable {A : Type*} [Fintype A] [Nonempty A]

/-! ### Values of prefixes -/

-- The largest score of a completion of `p` by `m` more tokens.
@[nolint docBlame]
noncomputable def value (f : List A → ℝ) : ℕ → List A → ℝ
  | 0, p => f p
  | m + 1, p => univ.sup' univ_nonempty fun a ↦ value f m (p ++ [a])

-- The value of a prefix `p` of a sequence of length `H`: the largest score of its completions.
@[nolint docBlame]
noncomputable def prefixValue (f : List A → ℝ) (H : ℕ) (p : List A) : ℝ :=
  value f (H - p.length) p

-- The largest score of the completions by `m` tokens dominates them and is attained.
private theorem value_spec (f : List A → ℝ) (m : ℕ) (p : List A) :
    (∀ q : List A, q.length = m → f (p ++ q) ≤ value f m p) ∧
      ∃ q : List A, q.length = m ∧ f (p ++ q) = value f m p := by
  induction m generalizing p with
  | zero =>
    refine ⟨fun q hq ↦ ?_, [], rfl, by simp [value]⟩
    rw [List.length_eq_zero_iff.1 hq]; simp [value]
  | succ m ih =>
    refine ⟨fun q hq ↦ ?_, ?_⟩
    · obtain ⟨a, r, rfl⟩ : ∃ a r, q = a :: r := by
        cases q with
        | nil => simp at hq
        | cons a r => exact ⟨a, r, rfl⟩
      have h1 := (ih (p ++ [a])).1 r (by simpa using hq)
      simp only [List.append_assoc, List.singleton_append] at h1
      exact h1.trans (le_sup' (fun a ↦ value f m (p ++ [a])) (mem_univ a))
    · obtain ⟨a, -, ha⟩ := exists_mem_eq_sup' univ_nonempty fun a ↦ value f m (p ++ [a])
      obtain ⟨r, hr, hfr⟩ := (ih (p ++ [a])).2
      refine ⟨a :: r, by simp [hr], ?_⟩
      simp only [value, ha]
      simpa using hfr

-- A prefix shorter than `H` has a child with the same value, and no child with a larger one.
private theorem prefixValue_children (f : List A → ℝ) {H : ℕ} {p : List A} (hp : p.length < H) :
    (∀ a, prefixValue f H (p ++ [a]) ≤ prefixValue f H p) ∧
      ∃ a, prefixValue f H (p ++ [a]) = prefixValue f H p := by
  have e : ∀ a : A, H - p.length = (H - (p ++ [a]).length) + 1 := fun a ↦ by
    simp only [List.length_append, List.length_singleton]; omega
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hv : prefixValue f H p =
      univ.sup' univ_nonempty fun a ↦ prefixValue f H (p ++ [a]) := by
    simp only [prefixValue, e a₀, value]
    congr 1; funext a
    have : H - (p ++ [a]).length = H - (p ++ [a₀]).length := by simp
    rw [this]
  refine ⟨fun a ↦ hv ▸ le_sup' (fun a ↦ prefixValue f H (p ++ [a])) (mem_univ a), ?_⟩
  obtain ⟨a, -, ha⟩ := exists_mem_eq_sup' univ_nonempty fun a ↦ prefixValue f H (p ++ [a])
  exact ⟨a, by rw [hv, ha]⟩


-- Extending a prefix does not increase its value.
private theorem prefixValue_append_le (f : List A → ℝ) {H : ℕ} (p r : List A)
    (h : (p ++ r).length ≤ H) : prefixValue f H (p ++ r) ≤ prefixValue f H p := by
  induction r generalizing p with
  | nil => simp
  | cons a r ih =>
    have h1 := ih (p ++ [a]) (by simpa using h)
    simp only [List.append_assoc, List.singleton_append] at h1
    refine h1.trans ((prefixValue_children f ?_).1 a)
    simp only [List.length_append, List.length_cons] at h; omega


/-! ### Beam search -/

variable [DecidableEq A]

-- The children of a set of prefixes: each prefix followed by one more token.
@[nolint docBlame]
def children (S : Finset (List A)) : Finset (List A) :=
  S.biUnion fun p ↦ univ.image fun a ↦ p ++ [a]

-- The prefixes of length `t`.
@[nolint docBlame]
def prefixes : ℕ → Finset (List A)
  | 0 => {[]}
  | t + 1 => children (prefixes t)

-- One step of beam search with width `k` and estimates `Vh`: `S'` is a set of children of `S` with
-- `min k (number of children)` elements, and no child left out has a larger estimate than a child
-- kept.
@[nolint docBlame]
def IsBeamStep (k : ℕ) (Vh : List A → ℝ) (S S' : Finset (List A)) : Prop :=
  S' ⊆ children S ∧ S'.card = min k (children S).card ∧
    ∀ c ∈ children S, c ∉ S' → ∀ b ∈ S', Vh c ≤ Vh b

-- A run of beam search up to length `H`: `B t` is the beam at length `t`.
@[nolint docBlame]
def IsBeamRun (k : ℕ) (Vh : List A → ℝ) (H : ℕ) (B : ℕ → Finset (List A)) : Prop :=
  B 0 = {[]} ∧ ∀ t < H, IsBeamStep k Vh (B t) (B (t + 1))

-- The number of prefixes of length `t` whose value is within `2ε` of the best score.
@[nolint docBlame]
noncomputable def nearOptimalCount (f : List A → ℝ) (H : ℕ) (ε : ℝ) (t : ℕ) : ℕ :=
  ((prefixes t).filter fun p ↦ prefixValue f H [] - 2 * ε ≤ prefixValue f H p).card

/-! ### Basic facts -/

omit [Nonempty A] in
-- Membership in the children.
private theorem mem_children {S : Finset (List A)} {c : List A} :
    c ∈ children S ↔ ∃ p ∈ S, ∃ a, c = p ++ [a] := by
  simp only [children, mem_biUnion, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, a, rfl⟩; exact ⟨p, hp, a, rfl⟩
  · rintro ⟨p, hp, a, rfl⟩; exact ⟨p, hp, a, rfl⟩

omit [Nonempty A] in
-- The prefixes of length `t` are the lists of length `t`.
private theorem mem_prefixes {t : ℕ} {p : List A} : p ∈ prefixes t ↔ p.length = t := by
  induction t generalizing p with
  | zero => simp [prefixes, List.length_eq_zero_iff]
  | succ t ih =>
    rw [prefixes, mem_children]
    constructor
    · rintro ⟨q, hq, a, rfl⟩; simp [ih.1 hq]
    · intro hp
      have hne : p ≠ [] := by rintro rfl; simp at hp
      refine ⟨p.dropLast, ih.2 (by simp [hp]), p.getLast hne, ?_⟩
      exact (List.dropLast_append_getLast hne).symm

omit [Nonempty A] in
-- The beam at length `t` consists of prefixes of length `t`.
private theorem length_of_mem_beam {k : ℕ} {Vh : List A → ℝ} {H : ℕ} {B : ℕ → Finset (List A)}
    (hB : IsBeamRun k Vh H B) : ∀ t ≤ H, ∀ p ∈ B t, p.length = t := by
  intro t
  induction t with
  | zero => intro _ p hp; rw [hB.1, mem_singleton] at hp; simp [hp]
  | succ t ih =>
    intro ht p hp
    obtain ⟨q, hq, a, rfl⟩ := mem_children.1 ((hB.2 t (by omega)).1 hp)
    simp [ih (by omega) q hq]

-- Among the elements of `D`, `m ≤ |D|` of them can be chosen so that no element left out has a
-- larger value of `g` than an element chosen.
private theorem exists_top {α : Type*} (D : Finset α) (g : α → ℝ) :
    ∀ m ≤ D.card, ∃ T ⊆ D, T.card = m ∧ ∀ x ∈ D, x ∉ T → ∀ y ∈ T, g x ≤ g y := by
  classical
  intro m
  induction m with
  | zero => intro _; exact ⟨∅, empty_subset _, rfl, fun _ _ _ _ h ↦ absurd h (notMem_empty _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨T, hTD, hTc, hTtop⟩ := ih (by omega)
    have hne : (D \ T).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hTD]; omega
    obtain ⟨x₀, hx₀, hmax⟩ := exists_max_image (D \ T) g hne
    rw [mem_sdiff] at hx₀
    refine ⟨insert x₀ T, insert_subset hx₀.1 hTD, by rw [card_insert_of_notMem hx₀.2, hTc], ?_⟩
    intro x hx hxT y hy
    rw [mem_insert, not_or] at hxT
    rcases mem_insert.1 hy with rfl | hy
    · exact hmax x (mem_sdiff.2 ⟨hx, hxT.2⟩)
    · exact hTtop x hx hxT.2 y hy

omit [Nonempty A] in
-- A step of beam search exists, and it keeps a set `F` of at most `k` children whenever no child
-- outside `F` has a larger estimate than a child in `F`.
private theorem exists_beamStep (k : ℕ) (Vh : List A → ℝ) (S F : Finset (List A)) :
    ∃ S', IsBeamStep k Vh S S' ∧ (F ⊆ children S → F.card ≤ k →
      (∀ x ∈ F, ∀ y ∈ children S, y ∉ F → Vh y ≤ Vh x) → F ⊆ S') := by
  -- The construction for a set `F` satisfying the three conditions.
  have build : ∀ F : Finset (List A), F ⊆ children S → F.card ≤ k →
      (∀ x ∈ F, ∀ y ∈ children S, y ∉ F → Vh y ≤ Vh x) →
      ∃ S', IsBeamStep k Vh S S' ∧ F ⊆ S' := by
    intro F hF hFk hFtop
    set C := children S
    have hFC : F.card ≤ C.card := card_le_card hF
    have hDc : (C \ F).card = C.card - F.card := card_sdiff_of_subset hF
    obtain ⟨T, hTD, hTc, hTtop⟩ :=
      exists_top (C \ F) Vh (min k C.card - F.card) (by rw [hDc]; omega)
    have hdisj : Disjoint F T := disjoint_left.2 fun x hx hxT ↦ (mem_sdiff.1 (hTD hxT)).2 hx
    refine ⟨F ∪ T, ⟨union_subset hF fun x hx ↦ (mem_sdiff.1 (hTD hx)).1, ?_, ?_⟩,
      subset_union_left⟩
    · rw [card_union_of_disjoint hdisj, hTc]
      exact Nat.add_sub_cancel' (le_min hFk hFC)
    · intro c hc hcS b hb
      rw [mem_union, not_or] at hcS
      rcases mem_union.1 hb with hb | hb
      · exact hFtop b hb c hc hcS.1
      · exact hTtop c (mem_sdiff.2 ⟨hc, hcS.1⟩) hcS.2 b hb
  by_cases h : F ⊆ children S ∧ F.card ≤ k ∧ ∀ x ∈ F, ∀ y ∈ children S, y ∉ F → Vh y ≤ Vh x
  · obtain ⟨S', hS', hFS'⟩ := build F h.1 h.2.1 h.2.2
    exact ⟨S', hS', fun _ _ _ ↦ hFS'⟩
  · obtain ⟨S', hS', -⟩ := build ∅ (empty_subset _) (by simp) (by simp)
    exact ⟨S', hS', fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ h⟩


omit [Nonempty A] in
-- The prefix of length `t` of a prefix kept at a later length was kept at length `t`.
private theorem take_mem_beam {k : ℕ} {Vh : List A → ℝ} {H : ℕ} {B : ℕ → Finset (List A)}
    (hB : IsBeamRun k Vh H B) {t : ℕ} : ∀ s, t ≤ s → s ≤ H → ∀ p ∈ B s, p.take t ∈ B t := by
  intro s
  induction s with
  | zero =>
    intro hts _ p _
    obtain rfl : t = 0 := by omega
    rw [List.take_zero, hB.1]
    exact mem_singleton_self _
  | succ s ih =>
    intro hts hsH p hp
    rcases Nat.eq_or_lt_of_le hts with rfl | hlt
    · have hpl := length_of_mem_beam hB _ hsH p hp
      rwa [List.take_of_length_le hpl.le]
    · obtain ⟨q, hq, a, rfl⟩ := mem_children.1 ((hB.2 s (by omega)).1 hp)
      have hql := length_of_mem_beam hB s (by omega) q hq
      rw [List.take_append_of_le_length (by omega)]
      exact ih (by omega) (by omega) q hq

/-! ### Theorems -/

/-- **The value of a prefix, the prefixes of a given length, and the beams.** Let $A$ be a finite
nonempty set of tokens, $H$ a length and $f$ a real score of the sequences of tokens. Let
$V(p) = f(p)$ for a sequence $p$ of at least $H$ tokens and $V(p) = \max_{a \in A} V(pa)$ for a
shorter one. A run of beam search with width $k$ and estimates $\hat V$ is a sequence of sets of
prefixes with $B_0 = \{\emptyset\}$ and, for every $t < H$, $B_{t+1}$ a set of children of $B_t$
(the prefixes $pa$ with $p \in B_t$ and $a \in A$) with $\min(k, c_t)$ elements, where $c_t$ is the
number of children, such that no child left out has a larger estimate than a child kept; ties are
broken in any way.

1. For every sequence $p$ of at most $H$ tokens, $f(pq) \le V(p)$ for every sequence $q$ such that
   $pq$ has $H$ tokens, with equality for some such $q$.
2. For every $t$, the prefixes obtained from the empty one by taking children $t$ times are exactly
   the sequences of $t$ tokens.
3. For every $k$, every family of estimates and every run, every element of $B_t$ with $t \le H$ is
   a sequence of $t$ tokens.

Source: derived here. Background: B. T. Lowerre, *The Harpy Speech Recognition System*, PhD thesis,
Carnegie Mellon University, 1976 (not read; unverified). -/
theorem prefixValue_spec (f : List A → ℝ) (H : ℕ) :
    (∀ p : List A, p.length ≤ H →
      (∀ q : List A, (p ++ q).length = H → f (p ++ q) ≤ prefixValue f H p) ∧
        ∃ q : List A, (p ++ q).length = H ∧ f (p ++ q) = prefixValue f H p) ∧
    (∀ t (p : List A), p ∈ prefixes t ↔ p.length = t) ∧
    ∀ (k : ℕ) (Vh : List A → ℝ) (B : ℕ → Finset (List A)), IsBeamRun k Vh H B →
      ∀ t ≤ H, ∀ p ∈ B t, p.length = t := by
  refine ⟨fun p hp ↦ ⟨fun q hq ↦ ?_, ?_⟩, fun t p ↦ mem_prefixes, fun k Vh B hB ↦
    length_of_mem_beam hB⟩
  · exact (value_spec f _ p).1 q (by simp only [List.length_append] at hq; omega)
  · obtain ⟨q, hq, hfq⟩ := (value_spec f (H - p.length) p).2
    exact ⟨q, by simp only [List.length_append]; omega, hfq⟩

/-- **A beam of width 1 already ends within 2εH of the best score.** Let $A$ be a finite nonempty
set of tokens, $H$ a length and $f$ a real score of the sequences of tokens; the sequences of $H$
tokens are the complete ones. For a prefix $p$, a sequence of at most $H$ tokens, let $V(p)$ be the
largest score of a sequence of $H$ tokens that begins with $p$, and let $V^* = V(\emptyset)$ be the
best score. A run of beam search with width $k$ and estimates $\hat V$ is a sequence of sets of
prefixes with $B_0 = \{\emptyset\}$ and, for every $t < H$, $B_{t+1}$ a set of children of $B_t$
(the prefixes $pa$ with $p \in B_t$ and $a \in A$) with $\min(k, c_t)$ elements, where $c_t$ is the
number of children, such that no child left out has a larger estimate than a child kept; ties are
broken in any way. Assume $|\hat V(p) - V(p)| \le \varepsilon$ for every nonempty prefix $p$ of at
most $H$ tokens. Let $k \ge 1$. Then, for every run, whatever the breaking of ties:

1. for every $t \le H$, some prefix $p \in B_t$ has $V(p) \ge V^* - 2\varepsilon t$;
2. some sequence $p \in B_H$ has $H$ tokens and $f(p) \ge V^* - 2\varepsilon H$.

Source: derived here. Background: B. T. Lowerre, *The Harpy Speech Recognition System*, PhD thesis,
Carnegie Mellon University, 1976 (not read; unverified). -/
theorem exists_mem_beam_ge {f : List A → ℝ} {H k : ℕ} {ε : ℝ} {Vh : List A → ℝ}
    {B : ℕ → Finset (List A)} (hk : 1 ≤ k) (hB : IsBeamRun k Vh H B)
    (hVh : ∀ p : List A, p ≠ [] → p.length ≤ H → |Vh p - prefixValue f H p| ≤ ε) :
    (∀ t ≤ H, ∃ p ∈ B t, prefixValue f H [] - 2 * ε * t ≤ prefixValue f H p) ∧
    ∃ p ∈ B H, p.length = H ∧ prefixValue f H [] - 2 * ε * H ≤ f p := by
  have hlen := length_of_mem_beam hB
  have key : ∀ t ≤ H, ∃ p ∈ B t, prefixValue f H [] - 2 * ε * t ≤ prefixValue f H p := by
    intro t
    induction t with
    | zero => intro _; exact ⟨[], by rw [hB.1]; exact mem_singleton_self _, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨p, hp, hVp⟩ := ih (by omega)
      have hpl := hlen t (by omega) p hp
      obtain ⟨a, ha⟩ := (prefixValue_children f (H := H) (p := p) (by omega)).2
      have hc : p ++ [a] ∈ children (B t) := mem_children.2 ⟨p, hp, a, rfl⟩
      obtain ⟨hsub, hcard, htop⟩ := hB.2 t (by omega)
      have hl : (p ++ [a]).length ≤ H := by
        simp only [List.length_append, List.length_singleton]; omega
      have e1 := hVh (p ++ [a]) (by simp) hl
      have hε : 0 ≤ ε := (abs_nonneg _).trans e1
      by_cases hin : p ++ [a] ∈ B (t + 1)
      · refine ⟨p ++ [a], hin, ?_⟩
        push_cast
        rw [ha]
        linarith
      · -- The kept children have estimates at least that of the left-out child.
        have hne : (B (t + 1)).Nonempty := by
          rw [← card_pos, hcard]
          exact lt_min hk (card_pos.2 ⟨_, hc⟩)
        obtain ⟨b, hb⟩ := hne
        have hbl : b.length = t + 1 := hlen (t + 1) ht b hb
        have h1 := htop _ hc hin b hb
        have e2 := hVh b (by rintro rfl; simp at hbl) (by omega)
        rw [abs_le] at e1 e2
        refine ⟨b, hb, ?_⟩
        push_cast
        linarith
  refine ⟨key, ?_⟩
  obtain ⟨p, hp, hVp⟩ := key H le_rfl
  have hpl := hlen H le_rfl p hp
  refine ⟨p, hp, hpl, ?_⟩
  have : prefixValue f H p = f p := by simp [prefixValue, hpl, value]
  linarith

/-- **A beam as wide as the largest number of near-optimal prefixes of one length keeps a best
sequence.** Let $A$ be a finite nonempty set of tokens, $H$ a length and $f$ a real score of the
sequences of tokens; the sequences of $H$ tokens are the complete ones. For a prefix $p$, a sequence
of at most $H$ tokens, let $V(p)$ be the largest score of a sequence of $H$ tokens that begins with
$p$, and let $V^* = V(\emptyset)$ be the best score. A run of beam search with width $k$ and
estimates $\hat V$ is a sequence of sets of prefixes with $B_0 = \{\emptyset\}$ and, for every
$t < H$, $B_{t+1}$ a set of children of $B_t$ (the prefixes $pa$ with $p \in B_t$ and $a \in A$)
with $\min(k, c_t)$ elements, where $c_t$ is the number of children, such that no child left out has
a larger estimate than a child kept; ties are broken in any way. Assume
$|\hat V(p) - V(p)| \le \varepsilon$ for every nonempty prefix $p$ of at most $H$ tokens. Let $N_t$
be the number of sequences $p$ of $t$ tokens with $V(p) \ge V^* - 2\varepsilon$, and assume
$N_t \le k$ for every $1 \le t \le H$. Then, for every run, whatever the breaking of ties:

1. for every $t \le H$, some prefix $p \in B_t$ has $V(p) = V^*$;
2. some sequence $p \in B_H$ has $H$ tokens and $f(s) \le f(p)$ for every sequence $s$ of $H$
   tokens.

Source: derived here. Background: B. T. Lowerre, *The Harpy Speech Recognition System*, PhD thesis,
Carnegie Mellon University, 1976 (not read; unverified). -/
theorem exists_mem_beam_eq {f : List A → ℝ} {H k : ℕ} {ε : ℝ} {Vh : List A → ℝ}
    {B : ℕ → Finset (List A)} (hB : IsBeamRun k Vh H B)
    (hVh : ∀ p : List A, p ≠ [] → p.length ≤ H → |Vh p - prefixValue f H p| ≤ ε)
    (hN : ∀ t, 1 ≤ t → t ≤ H → nearOptimalCount f H ε t ≤ k) :
    (∀ t ≤ H, ∃ p ∈ B t, prefixValue f H p = prefixValue f H []) ∧
    ∃ p ∈ B H, p.length = H ∧ ∀ s : List A, s.length = H → f s ≤ f p := by
  have hlen := length_of_mem_beam hB
  have key : ∀ t ≤ H, ∃ p ∈ B t, prefixValue f H p = prefixValue f H [] := by
    intro t
    induction t with
    | zero => intro _; exact ⟨[], by rw [hB.1]; exact mem_singleton_self _, rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨p, hp, hVp⟩ := ih (by omega)
      have hpl := hlen t (by omega) p hp
      obtain ⟨a, ha⟩ := (prefixValue_children f (H := H) (p := p) (by omega)).2
      have hc : p ++ [a] ∈ children (B t) := mem_children.2 ⟨p, hp, a, rfl⟩
      obtain ⟨hsub, hcard, htop⟩ := hB.2 t (by omega)
      have hl : (p ++ [a]).length ≤ H := by
        simp only [List.length_append, List.length_singleton]; omega
      have e1 := hVh (p ++ [a]) (by simp) hl
      have hε : 0 ≤ ε := (abs_nonneg _).trans e1
      by_cases hin : p ++ [a] ∈ B (t + 1)
      · exact ⟨p ++ [a], hin, ha.trans hVp⟩
      · exfalso
        rcases le_total (children (B t)).card k with hCk | hkC
        · -- All the children are kept.
          rw [min_eq_right hCk] at hcard
          exact hin (eq_of_subset_of_card_le hsub hcard.ge ▸ hc)
        · -- The `k` kept children and the left-out one are near-optimal.
          rw [min_eq_left hkC] at hcard
          have hsubN : insert (p ++ [a]) (B (t + 1)) ⊆ (prefixes (t + 1)).filter
              fun q ↦ prefixValue f H [] - 2 * ε ≤ prefixValue f H q := by
            intro q hq
            rw [mem_filter, mem_prefixes]
            rcases mem_insert.1 hq with rfl | hq
            · refine ⟨by simp [hpl], ?_⟩
              rw [ha, hVp]; linarith
            · have hql := hlen (t + 1) ht q hq
              refine ⟨hql, ?_⟩
              have h1 := htop _ hc hin q hq
              have e2 := hVh q (by rintro rfl; simp at hql) (by omega)
              rw [abs_le] at e1 e2
              linarith
          have := card_le_card hsubN
          rw [card_insert_of_notMem hin, hcard] at this
          have h2 := hN (t + 1) (by omega) ht
          simp only [nearOptimalCount] at h2
          omega
  refine ⟨key, ?_⟩
  obtain ⟨p, hp, hVp⟩ := key H le_rfl
  have hpl := hlen H le_rfl p hp
  refine ⟨p, hp, hpl, fun s hs ↦ ?_⟩
  have h1 := ((prefixValue_spec f H).1 [] (by simp)).1 s (by simpa using hs)
  have : prefixValue f H p = f p := by simp [prefixValue, hpl, value]
  simp only [List.nil_append] at h1
  linarith

/-- **When a beam is too narrow, estimates within ε can make it lose every best sequence.** Let $A$
be a finite nonempty set of tokens, $H$ a length and $f$ a real score of the sequences of tokens;
the sequences of $H$ tokens are the complete ones. For a prefix $p$, a sequence of at most $H$
tokens, let $V(p)$ be the largest score of a sequence of $H$ tokens that begins with $p$, and let
$V^* = V(\emptyset)$ be the best score. A run of beam search with width $k$ and estimates $\hat V$
is a sequence of sets of prefixes with $B_0 = \{\emptyset\}$ and, for every $t < H$, $B_{t+1}$ a
set of children of $B_t$ (the prefixes $pa$ with $p \in B_t$ and $a \in A$) with $\min(k, c_t)$
elements, where $c_t$ is the number of children, such that no child left out has a larger estimate
than a child kept; ties are broken in any way. Let $\varepsilon \ge 0$ and $1 \le t \le H$, and let
$N_t$ be the number of sequences $p$ of $t$ tokens with $V(p) \ge V^* - 2\varepsilon$.

1. If $k$ is at most the number of sequences $p$ of $t$ tokens with
   $V^* - 2\varepsilon \le V(p) < V^*$, there are estimates $\hat V$ with
   $|\hat V(p) - V(p)| \le \varepsilon$ for every nonempty prefix $p$ of at most $H$ tokens and a
   run, with one breaking of ties, such that $V(p) < V^*$ for every $p \in B_t$ and $f(p) < V^*$ for
   every $p \in B_H$.
2. If only one sequence of $H$ tokens has the score $V^*$ and $k < N_t$, such estimates and such a
   run also exist.

Source: derived here. Background: B. T. Lowerre, *The Harpy Speech Recognition System*, PhD thesis,
Carnegie Mellon University, 1976 (not read; unverified). -/
theorem exists_beam_lt (f : List A → ℝ) {H k t : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (ht1 : 1 ≤ t)
    (htH : t ≤ H) :
    (k ≤ ((prefixes t).filter fun p ↦ prefixValue f H [] - 2 * ε ≤ prefixValue f H p ∧
        prefixValue f H p < prefixValue f H []).card →
      ∃ Vh : List A → ℝ,
        (∀ p : List A, p ≠ [] → p.length ≤ H → |Vh p - prefixValue f H p| ≤ ε) ∧
        ∃ B : ℕ → Finset (List A), IsBeamRun k Vh H B ∧
          (∀ q ∈ B t, prefixValue f H q < prefixValue f H []) ∧
          ∀ q ∈ B H, f q < prefixValue f H []) ∧
    ((∀ s s' : List A, s.length = H → s'.length = H → f s = prefixValue f H [] →
        f s' = prefixValue f H [] → s = s') → k < nearOptimalCount f H ε t →
      ∃ Vh : List A → ℝ,
        (∀ p : List A, p ≠ [] → p.length ≤ H → |Vh p - prefixValue f H p| ≤ ε) ∧
        ∃ B : ℕ → Finset (List A), IsBeamRun k Vh H B ∧
          (∀ q ∈ B t, prefixValue f H q < prefixValue f H []) ∧
          ∀ q ∈ B H, f q < prefixValue f H []) := by
  classical
  set V := prefixValue f H with hV
  -- Every prefix of length at most `H` has a value at most the best score.
  have hle : ∀ p : List A, p.length ≤ H → V p ≤ V [] := fun p hp ↦ by
    simpa using prefixValue_append_le f [] p (by simpa using hp)
  have part1 : k ≤ ((prefixes t).filter fun p ↦ V [] - 2 * ε ≤ V p ∧ V p < V []).card →
      ∃ Vh : List A → ℝ, (∀ p : List A, p ≠ [] → p.length ≤ H → |Vh p - V p| ≤ ε) ∧
        ∃ B : ℕ → Finset (List A), IsBeamRun k Vh H B ∧ (∀ q ∈ B t, V q < V []) ∧
          ∀ q ∈ B H, f q < V [] := by
    intro hk
    -- `k` near-optimal prefixes of length `t` that are not optimal.
    obtain ⟨Q, hQsub, hQcard⟩ := exists_subset_card_eq hk
    have hQ : ∀ q ∈ Q, q.length = t ∧ V [] - 2 * ε ≤ V q ∧ V q < V [] := fun q hq ↦ by
      have := hQsub hq
      rw [mem_filter, mem_prefixes] at this
      exact ⟨this.1, this.2.1, this.2.2⟩
    -- The estimates: `V + ε` on the prefixes of these, `V - ε` elsewhere.
    let anc : List A → Prop := fun p ↦ ∃ q ∈ Q, p <+: q
    let Vh : List A → ℝ := fun p ↦ if anc p then V p + ε else V p - ε
    have hVh : ∀ p : List A, p ≠ [] → p.length ≤ H → |Vh p - V p| ≤ ε := fun p _ _ ↦ by
      simp only [Vh]
      split_ifs <;> simp [abs_of_nonneg hε]
    -- The run keeps the prefixes of length `r` of these, for `r ≤ t`.
    let F : ℕ → Finset (List A) := fun r ↦ if r ≤ t then Q.image (fun q ↦ q.take r) else ∅
    choose g hg using fun S G ↦ exists_beamStep k Vh S G
    let B : ℕ → Finset (List A) := fun n ↦ Nat.rec {[]} (fun s Bs ↦ g Bs (F (s + 1))) n
    have hB0 : B 0 = {[]} := rfl
    have hBs : ∀ s, B (s + 1) = g (B s) (F (s + 1)) := fun s ↦ rfl
    have hrun : IsBeamRun k Vh H B := ⟨hB0, fun s _ ↦ by rw [hBs]; exact (hg _ _).1⟩
    have hlen := length_of_mem_beam hrun
    have hinv : ∀ s ≤ t, Q.image (fun q ↦ q.take s) ⊆ B s := by
      intro s
      induction s with
      | zero =>
        intro _ x hx
        obtain ⟨q, -, rfl⟩ := mem_image.1 hx
        simp [hB0]
      | succ s ih =>
        intro hs
        have hF : F (s + 1) = Q.image (fun q ↦ q.take (s + 1)) := by simp [F, hs]
        rw [hBs]
        have key := (hg (B s) (F (s + 1))).2
        rw [hF] at key ⊢
        refine key ?_ (card_image_le.trans hQcard.le) ?_
        · intro x hx
          obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
          have hql := (hQ q hq).1
          rw [mem_children]
          exact ⟨q.take s, ih (by omega) (mem_image_of_mem _ hq), q[s]'(by omega),
            List.take_succ_eq_append_getElem (by omega)⟩
        · intro x hx y hy hyF
          obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
          obtain ⟨hql, hqV, -⟩ := hQ q hq
          obtain ⟨p, hp, a, rfl⟩ := mem_children.1 hy
          have hpl := hlen s (by omega) p hp
          have hxanc : anc (q.take (s + 1)) := ⟨q, hq, List.take_prefix _ _⟩
          have hyanc : ¬ anc (p ++ [a]) := by
            rintro ⟨q', hq', hpre⟩
            apply hyF
            refine mem_image.2 ⟨q', hq', ?_⟩
            rw [List.prefix_iff_eq_take.1 hpre]
            simp [hpl]
          simp only [Vh, hxanc, hyanc, ↓reduceIte]
          have hqH : (q.take (s + 1) ++ q.drop (s + 1)).length ≤ H := by
            simp only [List.take_append_drop]; omega
          have h1 := prefixValue_append_le f (q.take (s + 1)) (q.drop (s + 1)) hqH
          simp only [List.take_append_drop] at h1
          have hyl : (p ++ [a]).length ≤ H := by
            simp only [List.length_append, List.length_singleton]; omega
          have h2 := hle (p ++ [a]) hyl
          linarith
    refine ⟨Vh, hVh, B, hrun, ?_⟩
    have hQB : Q ⊆ B t := fun q hq ↦ hinv t le_rfl
      (mem_image.2 ⟨q, hq, List.take_of_length_le (hQ q hq).1.le⟩)
    -- At length `t` the beam is exactly these prefixes.
    have hBt : B t = Q := by
      have hstep := hrun.2 (t - 1) (by omega)
      rw [show t - 1 + 1 = t by omega] at hstep
      have : (B t).card ≤ Q.card := by rw [hstep.2.1, hQcard]; exact min_le_left _ _
      exact (eq_of_subset_of_card_le hQB this).symm
    have hlt : ∀ q ∈ B t, V q < V [] := fun q hq ↦ (hQ q (hBt ▸ hq)).2.2
    refine ⟨hlt, fun q hq ↦ ?_⟩
    -- A kept sequence descends from a prefix kept at length `t`.
    have hql := hlen H le_rfl q hq
    have h1 := hlt _ (take_mem_beam hrun H htH le_rfl q hq)
    have h2 := prefixValue_append_le f (H := H) (q.take t) (q.drop t) (by simp [hql])
    simp only [List.take_append_drop] at h2
    have h3 : V q = f q := by simp [hV, prefixValue, hql, value]
    linarith
  refine ⟨part1, fun hu hk ↦ part1 ?_⟩
  -- With one best sequence, at most one prefix of length `t` is optimal.
  have hO : ((prefixes t).filter fun p ↦ V p = V []).card ≤ 1 := by
    rw [card_le_one]
    intro p hp p' hp'
    rw [mem_filter, mem_prefixes] at hp hp'
    obtain ⟨q, hq, hfq⟩ := ((prefixValue_spec f H).1 p (by omega)).2
    obtain ⟨q', hq', hfq'⟩ := ((prefixValue_spec f H).1 p' (by omega)).2
    have := hu _ _ hq hq' (hfq.trans hp.2) (hfq'.trans hp'.2)
    rw [← List.take_left' (l₂ := q) hp.1, ← List.take_left' (l₂ := q') hp'.1, this]
  have hsub : ((prefixes t).filter fun p ↦ V [] - 2 * ε ≤ V p) ⊆
      ((prefixes t).filter fun p ↦ V [] - 2 * ε ≤ V p ∧ V p < V []) ∪
        (prefixes t).filter fun p ↦ V p = V [] := by
    intro p hp
    rw [mem_filter, mem_prefixes] at hp
    rw [mem_union, mem_filter, mem_filter, mem_prefixes]
    rcases (hle p (by omega)).lt_or_eq with h | h
    · exact Or.inl ⟨hp.1, hp.2, h⟩
    · exact Or.inr ⟨hp.1, h⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  change k < ((prefixes t).filter fun p ↦ V [] - 2 * ε ≤ V p).card at hk
  omega

end Cslib.MachineLearning.BeamSearch
