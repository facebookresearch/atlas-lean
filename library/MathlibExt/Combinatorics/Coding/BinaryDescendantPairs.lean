/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBall
import Mathlib.Tactic.Linarith

/-!
# Parent identification for binary descendants

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.5(1),(2),(4), pp. 299–300, asks for a
single-parent obstruction and a short list using code and decoder hypotheses. Here the finite
combinatorial hitting statements are proved; no polynomial-time or explicit-code construction
is claimed.
-/

public section

namespace BinaryDescendant

open Finset

/-- **Descendant of two labels.**
For an encoding $E$ into length-$n$ binary words, $r$ is a descendant of $a,b$ if at every
coordinate it takes its bit from $E(a)$ or $E(b)$. No injectivity of $E$ is presumed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.5(1)–(2), pp. 299–300, models each response as
either secret’s answer. Here this is a descendant relation for arbitrary encoded labels.
Section 14.5 credits work of Alon, Guruswami, Kaufman and Sudan [4]. -/
abbrev Desc {M : Type*} {n : ℕ} (E : M → Fin n → Bool) (a b : M) (r : Fin n → Bool) :=
  ∀ i, r i = E a i ∨ r i = E b i

/-- **Coordinatewise majority witness.**
For three labels $a,b,c$ encoded by $E$ into $n$ binary positions, return the bit occurring
at least twice in each column. The construction needs no order on the labels.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.5(1), p. 300, asks for impossibility of certain
recovery. Coordinatewise majority of three encoded words is the witness constructed here. -/
@[expose] def majority {M : Type*} {n : ℕ} (E : M → Fin n → Bool) (a b c : M) : Fin n → Bool :=
  fun i ↦ (E a i && E b i) || (E b i && E c i) || (E a i && E c i)

/-- **The three pairs share one descendant.**
For any three encoded labels, their majority word $r$ is compatible with each of the three
pairs taken from those labels, whether or not their encoded words are distinct.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.5(1), p. 300, asks for adversarial responses.
Here it is proved that three pairs share their coordinatewise majority, even if some of the
encoded words coincide. -/
theorem majority_desc {M : Type*} {n : ℕ} (E : M → Fin n → Bool) (a b c : M) :
    let r := majority E a b c
    Desc E a b r ∧ Desc E a c r ∧ Desc E b c r := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;> simp only [majority] <;>
    cases E a i <;> cases E b i <;> cases E c i <;> decide

/-- **No deterministic rule identifies a single parent.**
Fix three distinct labels in any binary encoding and any deterministic label-valued decoder.
On their common majority word, there are distinct parents from these three labels such that
neither equals the decoder's output. The encoder can have arbitrary block length.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.5(1), p. 300, asks for impossibility for secrets
in the $k$-bit cube, $k>1$. The proof here works for any encoding with three distinct labels
and any deterministic output rule. -/
theorem single_fails {M : Type*} {n : ℕ} (E : M → Fin n → Bool) (a b c : M)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (D : (Fin n → Bool) → M) :
    let r := majority E a b c
    ∃ x y, (x = a ∨ x = b) ∧ (y = b ∨ y = c) ∧ x ≠ y ∧ Desc E x y r ∧ D r ≠ x ∧ D r ≠ y := by
  intro r
  obtain ⟨h₁, h₂, h₃⟩ := majority_desc E a b c
  by_cases ha : D r = a
  · exact ⟨b, c, Or.inr rfl, Or.inr rfl, hbc, h₃, ha ▸ hab, ha ▸ hac⟩
  · by_cases hb : D r = b
    · exact ⟨a, c, Or.inl rfl, Or.inr rfl, hac, h₂, ha, hb ▸ hbc⟩
    · exact ⟨a, b, Or.inl rfl, Or.inl rfl, hab, h₁, ha, hb⟩

/-- **Descendant distance splits across the two parents.**
For a descendant $r$ of binary labels $a,b$, its distances to $E(a)$ and $E(b)$ sum to the
distance between their words. Equal-parent columns contribute zero and differing columns one.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.5(2), p. 300, asks for list recovery of a parent
under agreement and algorithmic assumptions. The exact distance-sum identity for every
descendant is proved here as a supporting step. -/
theorem dist_split {M : Type*} {n : ℕ} (E : M → Fin n → Bool) {a b : M} {r : Fin n → Bool}
    (h : Desc E a b r) : hammingDist r (E a) + hammingDist r (E b) = hammingDist (E a) (E b) := by
  have count (u v : Fin n → Bool) : hammingDist u v = ∑ i, if u i ≠ v i then 1 else 0 := by
    rw [sum_boole]; rfl
  rw [count, count, count, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases h i with hi | hi <;> rw [hi] <;> by_cases he : E a i = E b i <;> simp [he, Ne.symm]

/-- **A finite Hamming list hits a parent.**
For any finite label alphabet and any descendant $r$ of $a,b$, the list of all labels within
integer radius $\lfloor\Delta(E(a),E(b))/2\rfloor$ of $r$ contains at least one parent.
The encoded words need not be distinct for this statement.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.5(2), p. 300, asks for a small list using an
efficient list decoder. Here the Hamming list at half the actual parent distance is proved to
hit a parent; no bound on its cardinality or computation is asserted. -/
theorem parent_in_ball_list {M : Type*} [Fintype M] {n : ℕ} (E : M → Fin n → Bool)
    {a b : M} {r : Fin n → Bool} (h : Desc E a b r) :
    let L := univ.filter fun x ↦ hammingDist r (E x) ≤ hammingDist (E a) (E b) / 2
    a ∈ L ∨ b ∈ L := by
  simp only [mem_filter, mem_univ, true_and]
  have := dist_split E h
  omega

/-- **Parent hitting at the fractional list radius.**
Suppose two binary words of length $n$ agree in at least $(1/2-\varepsilon)n$ positions. For
any descendant, a decoder that lists all messages within $(1/4+\varepsilon/2)n$ bit errors
returns at least one parent. The output is allowed to contain additional labels.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.5(2), p. 300, asks for a polynomial-time list
of size at most $\ell$. Only the fact that a complete list at radius $(1/4+\varepsilon/2)n$
contains a parent is proved here. -/
theorem decoder_hits {M : Type*} {n : ℕ} (E : M → Fin n → Bool) (ε : ℝ)
    (D : (Fin n → Bool) → Finset M)
    {a b : M} {r : Fin n → Bool} (h : Desc E a b r)
    (agree : (1 / 2 - ε) * n ≤ ((univ.filter fun i ↦ E a i = E b i).card : ℝ))
    (complete : ∀ x, (hammingDist r (E x) : ℝ) ≤ (1 / 4 + ε / 2) * n → x ∈ D r) :
    a ∈ D r ∨ b ∈ D r := by
  have hc := card_filter_add_card_filter_not (s := univ) (fun i ↦ E a i = E b i)
  change _ + hammingDist (E a) (E b) = _ at hc
  rw [card_univ, Fintype.card_fin] at hc
  have hn : ((univ.filter fun i ↦ E a i = E b i).card : ℝ) + hammingDist (E a) (E b) = n :=
    by exact_mod_cast hc
  have hd : (hammingDist r (E a) : ℝ) + hammingDist r (E b) = hammingDist (E a) (E b) :=
    by exact_mod_cast dist_split E h
  by_cases ha : (hammingDist r (E a) : ℝ) ≤ (1 / 4 + ε / 2) * n
  · exact Or.inl (complete _ ha)
  · exact Or.inr (complete _ (by linarith))

/-- **All consistent two-label sets.**
For a finite roster $U$ of labels and an observed binary word $r$, enumerate all two-element
subsets $P$ of $U$ for which each symbol of $r$ occurs in some parent word from $P$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.5(4), p. 300, asks to prune to a two-label
hitting set. Enumeration of all consistent two-element parent sets on a given finite roster is
defined here. -/
@[expose] def family {M : Type*} {n : ℕ} (E : M → Fin n → Bool)
    (U : Finset M) (r : Fin n → Bool) := (U.powersetCard 2).filter fun P ↦ ∀ i, ∃ a ∈ P, r i = E a i

/-- **Membership test for an encoded pair.**
For labels $a,b$, finite roster $U$, and a received word $r$, the set $\{a,b\}$ is a member
of the consistent family exactly when both labels occur in $U$, they differ, and $r$ is their
descendant.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.5(4), p. 300, asks about pruning a list of
possible secrets. The exact test for membership of an unordered pair in this finite consistent
family is proved here. -/
theorem pair_mem_family {M : Type*} [DecidableEq M] {n : ℕ} (E : M → Fin n → Bool)
    (U : Finset M) (r : Fin n → Bool) (a b : M) :
    {a, b} ∈ family E U r ↔ a ∈ U ∧ b ∈ U ∧ a ≠ b ∧ Desc E a b r := by
  by_cases he : a = b
  · subst b; simp [family]
  · simp [family, mem_powersetCard, he, card_pair he, Desc, insert_subset_iff, and_assoc]

/-- **Separation of disjoint parent pairs.**
For an encoder $E$ on a finite roster $U$, any two disjoint two-element subsets of $U$ must
have a column that is constant on each and takes opposite colors across the two pairs.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.5(4), p. 300. -/
abbrev Separates {M : Type*} {n : ℕ} (E : M → Fin n → Bool) (U : Finset M) :=
  ∀ P ∈ U.powersetCard 2, ∀ Q ∈ U.powersetCard 2, Disjoint P Q →
    ∃ i b, (∀ p ∈ P, E p i = b) ∧ ∀ q ∈ Q, E q i = !b

/-- **Four distinct labels suffice to check separation.**
Let $E$ be a binary encoder on a finite roster $U$. Suppose each ordered choice of four
distinct labels $a,b,c,d$ from $U$ has a position where $a,b$ agree, $c,d$ agree, and the
two agreed bits differ. Then $E$ separates disjoint two-label sets on $U$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.5(4), p. 300 (four-label criterion). -/
theorem separates_of_four {M : Type*} {n : ℕ} (E : M → Fin n → Bool) (U : Finset M)
    (h : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ i, E a i = E b i ∧ E a i ≠ E c i ∧ E c i = E d i) : Separates E U := by
  classical
  intro P hP Q hQ dis
  obtain ⟨subP, hP⟩ := mem_powersetCard.mp hP
  obtain ⟨subQ, hQ⟩ := mem_powersetCard.mp hQ
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hP
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.mp hQ
  have ha := Finset.disjoint_left.mp dis (mem_insert_self a {b})
  have hb := Finset.disjoint_left.mp dis (mem_insert_of_mem (mem_singleton_self b))
  simp only [mem_insert, mem_singleton, not_or] at ha hb
  obtain ⟨i, h₁, h₂, h₃⟩ := h a (subP (by simp)) b (subP (by simp))
    c (subQ (by simp)) d (subQ (by simp)) hab ha.1 ha.2 hb.1 hb.2 hcd
  exact ⟨i, E a i, by simpa using h₁.symm, by simp [← h₃, Bool.eq_not_of_ne h₂.symm]⟩

/-- **Compatible parent pairs intersect.**
Assume $E$ separates disjoint pairs on a finite roster $U$. Two parent pairs consistent with
the same binary word $r$ share at least one label: an opposing constant column would otherwise
force two different colors at one position of $r$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.5(4), p. 300, asks for pruning under four-label
separation. Here the key pairwise-intersection property is proved for all consistent pairs on
the roster. -/
theorem intersect {M : Type*} [DecidableEq M] {n : ℕ} (E : M → Fin n → Bool) (U : Finset M)
    (sep : Separates E U) (r : Fin n → Bool) {P Q : Finset M}
    (hp : P ∈ family E U r) (hq : Q ∈ family E U r) : (P ∩ Q).Nonempty := by
  obtain ⟨hP, hpr⟩ := mem_filter.mp hp
  obtain ⟨hQ, hqr⟩ := mem_filter.mp hq
  by_contra! hd
  obtain ⟨i, b, hb, hc⟩ := sep P hP Q hQ (disjoint_iff_inter_eq_empty.mpr hd)
  obtain ⟨x, hx, hxr⟩ := hpr i
  obtain ⟨y, hy, hyr⟩ := hqr i
  have eq := (hxr.trans (hb x hx)).symm.trans (hyr.trans (hc y hy))
  cases b <;> contradiction

private def pairs {M : Type*} [DecidableEq M] (xs : List M) : List (Finset M) :=
  xs.flatMap fun a ↦ xs.map fun b ↦ {a, b}

/-- **Finite two-parent hitting decoder.**
For a binary encoder and an explicit label roster `xs`, choose the first consistent pair in
roster order. Return the empty set if no pair could have produced the received word. This
function examines the received word only and does not need the actual parents.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.5(4), p. 300 (finite hitting set, not a
running-time bound). -/
@[expose] def decode {M : Type*} [DecidableEq M] {n : ℕ} (E : M → Fin n → Bool) (xs : List M)
    (r : Fin n → Bool) : Finset M :=
  let candidates := xs.flatMap fun a ↦ xs.map fun b ↦ ({a, b} : Finset M)
  (candidates.find? fun P ↦ decide (P ∈ family E xs.toFinset r)).getD ∅

private lemma pick_spec {M : Type*} [DecidableEq M] {n : ℕ} (E : M → Fin n → Bool) (xs : List M)
    (r : Fin n → Bool) :
    if (family E xs.toFinset r).Nonempty then decode E xs r ∈ family E xs.toFinset r
    else decode E xs r = ∅ := by
  classical
  cases h : (pairs xs).find? (fun P ↦ decide (P ∈ family E xs.toFinset r)) with
  | some P =>
    have hp : P ∈ family E xs.toFinset r := of_decide_eq_true
      (List.find?_some (p := fun Q ↦ decide (Q ∈ family E xs.toFinset r)) h)
    rw [ite_eq_left (show (family E xs.toFinset r).Nonempty from ⟨P, hp⟩)]
    change ((pairs xs).find? _).getD ∅ ∈ _
    rwa [h]
  | none =>
    have hn : ¬(family E xs.toFinset r).Nonempty := by
      rintro ⟨P, hp⟩
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp (mem_filter.mp hp).1
      obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp hc
      have hm : {a, b} ∈ pairs xs := List.mem_flatMap.mpr ⟨a, List.mem_toFinset.mp (hs (by simp)),
        List.mem_map.mpr ⟨b, List.mem_toFinset.mp (hs (by simp)), rfl⟩⟩
      exact List.find?_eq_none.mp h _ hm (decide_eq_true hp)
    rw [ite_eq_right hn]
    change ((pairs xs).find? _).getD ∅ = ∅
    rw [h]; rfl

/-- **Decoder correctness for every received word.**
Suppose a binary encoder separates disjoint pairs on the roster `xs`. If no pair is consistent
with $r$ the decoder returns nothing. Otherwise it returns a consistent two-label set which
meets every possible parent pair for $r$. The returned labels need not both be actual parents.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.5(4), p. 300, asks for a two-secret hitting list
under the code hypotheses of part (2) plus separation. Here exhaustive finite-roster
consistency gives a hitting pair, or no output when inconsistent; this is not the source’s
efficient list-pruning procedure. -/
theorem decode_spec {M : Type*} [DecidableEq M] {n : ℕ} (E : M → Fin n → Bool) (xs : List M)
    (sep : Separates E xs.toFinset) (r : Fin n → Bool) :
    let C := family E xs.toFinset r
    let D := decode E xs r
    (C = ∅ ∧ D = ∅) ∨ (D ∈ C ∧ D.card = 2 ∧ ∀ P ∈ C, (D ∩ P).Nonempty) := by
  intro C D
  have h := pick_spec E xs r
  by_cases hc : C.Nonempty
  · rw [ite_eq_left hc] at h
    exact Or.inr ⟨h, (mem_powersetCard.mp (mem_filter.mp h).1).2,
      fun _ hp ↦ intersect E _ sep r h hp⟩
  · rw [ite_eq_right hc] at h; exact Or.inl ⟨not_nonempty_iff_eq_empty.mp hc, h⟩

/-- **The decoder hits either actual parent.**
For a separating binary encoder on a roster `xs`, let distinct roster members $a,b$ produce
a descendant $r$. The finite decoder returns two labels and includes $a$ or $b$. This is a
hitting set for the parents, not a claim that the output identifies their exact pair.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.5(4), p. 300, asks for at most two labels
retaining a parent from the part-(2) list. Here separation alone suffices when searching the
whole given roster for a consistent pair; only the hitting guarantee is asserted. -/
theorem decode_hits {M : Type*} [DecidableEq M] {n : ℕ} (E : M → Fin n → Bool) (xs : List M)
    (sep : Separates E xs.toFinset) {a b : M} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b)
    (r : Fin n → Bool) (h : Desc E a b r) :
    (decode E xs r).card = 2 ∧ (a ∈ decode E xs r ∨ b ∈ decode E xs r) := by
  have hp := (pair_mem_family E xs.toFinset r a b).mpr
    ⟨List.mem_toFinset.mpr ha, List.mem_toFinset.mpr hb, hne, h⟩
  rcases decode_spec E xs sep r with ⟨he, _⟩ | ⟨_, hc, hh⟩
  · simp [he] at hp
  · obtain ⟨v, hv⟩ := hh _ hp
    have ⟨hd, hx⟩ := mem_inter.mp hv
    simp only [mem_insert, mem_singleton] at hx
    exact ⟨hc, hx.elim (fun h ↦ Or.inl (h ▸ hd)) (fun h ↦ Or.inr (h ▸ hd))⟩

private lemma partner {M : Type*} [DecidableEq M] {P : Finset M} {x : M} (hc : P.card = 2)
    (hx : x ∈ P) : ∃ y, x ≠ y ∧ P = {x, y} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨_, hab, rfl⟩
  · exact ⟨_, hab.symm, pair_comm _ _⟩

/-- **The only obstruction to a common parent is a triangle.**
For a binary encoder separating disjoint pairs on a finite roster, fix a word with a nonempty
consistent family. Either one label occurs in every possible parent pair, or the family is
exactly the three edges on three distinct labels. In the latter case each of the three labels
misses the opposite edge, so no single label meets every pair.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.5(1),(4), pp. 299–300, gives the single-parent
obstruction and the two-label hitting set. The classification of the consistent family as a star
or a triangle is derived here. -/
theorem star_or_triangle {M : Type*} [DecidableEq M] {n : ℕ} (E : M → Fin n → Bool)
    (U : Finset M) (sep : Separates E U) (r : Fin n → Bool) (hn : (family E U r).Nonempty) :
    let F := family E U r
    (∃ x, ∀ P ∈ F, x ∈ P) ∨ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F = {{a, b}, {b, c}, {a, c}} := by
  classical
  intro F
  by_cases h : ∃ x, ∀ P ∈ F, x ∈ P
  · exact Or.inl h
  push Not at h
  have size (P) (hP : P ∈ F) : P.card = 2 := (mem_powersetCard.mp (mem_filter.mp hP).1).2
  have hits {P : Finset M} {a b : M} (hm : P ∈ F) (hab : {a, b} ∈ F) : a ∈ P ∨ b ∈ P := by
    obtain ⟨x, hx⟩ := intersect E U sep r hm hab
    obtain ⟨hp, he⟩ := mem_inter.mp hx
    rcases mem_insert.mp he with rfl | he
    · exact Or.inl hp
    · exact Or.inr ((mem_singleton.mp he) ▸ hp)
  obtain ⟨P, hP⟩ := hn
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (size P hP)
  obtain ⟨Q, hQ, haQ⟩ := h a
  obtain ⟨c, hbc, rfl⟩ := partner (size Q hQ) ((hits hQ hP).resolve_left haQ)
  have hac : a ≠ c := by intro he; exact haQ (by simp [he])
  obtain ⟨R, hR, hbR⟩ := h b
  have haR := (hits hR hP).resolve_right hbR
  have hcR := (hits hR hQ).resolve_left hbR
  obtain rfl : {a, c} = R := eq_of_subset_of_card_le
    (by simpa [insert_subset_iff] using And.intro haR hcR) (by rw [size R hR, card_pair hac])
  refine Or.inr ⟨a, b, c, hab, hac, hbc, ?_⟩
  ext T
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hT
    have eqp {x y : M} (hn : x ≠ y) (hx : x ∈ T) (hy : y ∈ T) : T = {x, y} := by
      symm; apply eq_of_subset_of_card_le (by simpa [insert_subset_iff] using And.intro hx hy)
      rw [size T hT, card_pair hn]
    rcases hits hT hP with ha | hb
    · exact (hits hT hQ).elim (fun hb ↦ Or.inl (eqp hab ha hb))
        (fun hc ↦ Or.inr (Or.inr (eqp hac ha hc)))
    · exact (hits hT hR).elim (fun ha ↦ Or.inl (eqp hab ha hb))
        (fun hc ↦ Or.inr (Or.inl (eqp hbc hb hc)))
  · rintro (rfl | rfl | rfl); exacts [hP, hQ, hR]

end BinaryDescendant
