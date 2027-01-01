/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Countable

public section

namespace Cslib.LanguageGeneration

/-- **Ordered observation prefix.** At time $t$ the first $t$ observations form a list,
retaining repetitions. The prefix at time zero is empty.

Source: Li, Raman and Tewari, [§2.2, Definition 2.2](https://arxiv.org/pdf/2410.13714v5#page=5),
with zero-based indexing here. -/
def observationPrefix {U : Set String} (w : ℕ → U) (t : ℕ) : List U :=
  List.ofFn (fun i : Fin t => w i.val)


/-- **Positive enumeration of a language.** Each observation belongs to the language, and
every string in the language eventually appears. Observations need not be distinct.

Source: Kleinberg and Mullainathan, [*Language Generation in the Limit*, §2](https://arxiv.org/pdf/2404.06757v1#page=4). -/
@[expose] def Enumerates {X : Type*} (K : Set X) (w : ℕ → X) : Prop :=
  (∀ n, w n ∈ K) ∧ ∀ x ∈ K, ∃ n, w n = x

/-- **Eventual generation of unseen target strings.** On every positive enumeration of the
target, all outputs after some finite time belong to the target but not to the observed prefix.
The time may depend on the enumeration.

Source: Kleinberg and Mullainathan, [§2](https://arxiv.org/pdf/2404.06757v1#page=4);
Li, Raman and Tewari, [Definition 2.2 and Remark 2.3](https://arxiv.org/pdf/2410.13714v5#page=5). -/
@[expose] def GeneratesFrom {U : Set String} (g : List U → U) (K : Set U) : Prop :=
  ∀ w, Enumerates K w → ∃ T, ∀ t, T ≤ t →
    g (observationPrefix w t) ∈ K ∧ g (observationPrefix w t) ∉ observationPrefix w t


private def Critical {X : Type*} (L : ℕ → Set X) (S : Finset X) (z : ℕ) : Prop :=
  (↑S : Set X) ⊆ L z ∧ ∀ i ≤ z, (↑S : Set X) ⊆ L i → L z ⊆ L i

-- A witness from K outside an earlier language rules it out permanently. The union
-- of the witnesses for the finitely many earlier indices suffices for every later sample.
private theorem witnesses {X : Type*} (L : ℕ → Set X) (K : Set X) (n : ℕ) :
    ∃ A : Finset X, (↑A : Set X) ⊆ K ∧ ∀ i < n, (↑A : Set X) ⊆ L i → K ⊆ L i := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨A, hA, prev⟩ := ih
    by_cases sub : K ⊆ L n
    · refine ⟨A, hA, fun i hi h => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e | rfl
      · exact prev i e h
      · exact sub
    · obtain ⟨x, hx, hn⟩ := Set.not_subset.mp sub
      refine ⟨insert x A, by simpa using Set.insert_subset hx hA, fun i hi h => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e | rfl
      · exact prev i e fun a ha => h (Finset.mem_insert_of_mem ha)
      · exact (hn (h (Finset.mem_insert_self _ _))).elim

private noncomputable def chooseFromCritical {X : Type*} (fallback : X) (L : ℕ → Set X)
    (inf : ∀ i, (L i).Infinite) (S : Finset X) : X := by
  classical
  let candidates := (Finset.range (S.card + 1)).filter (Critical L S)
  exact if h : candidates.Nonempty then
    ((inf (candidates.max' h)).exists_notMem_finset S).choose else fallback

private theorem critical_output {X : Type*} (fallback : X) (L : ℕ → Set X)
    (inf : ∀ i, (L i).Infinite) {S : Finset X} {z : ℕ} (hz : z ≤ S.card) (crit : Critical L S z) :
    chooseFromCritical fallback L inf S ∈ L z ∧ chooseFromCritical fallback L inf S ∉ S := by
  classical
  let candidates := (Finset.range (S.card + 1)).filter (Critical L S)
  have mem : z ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), crit⟩
  let ne : candidates.Nonempty := ⟨z, mem⟩
  have last := (Finset.mem_filter.mp (Finset.max'_mem candidates ne)).2
  have good := ((inf (candidates.max' ne)).exists_notMem_finset S).choose_spec
  have selected : chooseFromCritical fallback L inf S =
      ((inf (candidates.max' ne)).exists_notMem_finset S).choose := by
    unfold chooseFromCritical; exact dite_eq_left ne
  rw [selected]
  exact ⟨last.2 z (Finset.le_max' _ _ mem) crit.1 good.1, good.2⟩

/-- **One set-driven generator for a countable family of infinite languages.** On a nonempty
universe there is a rule on finite observed sets. For each possible target $K$ there is a
finite witness set $A$ contained in $K$: after seeing $A$, any still-consistent sample
$A\subseteq S\subseteq K$ produces an element of $K$ outside $S$. Neither order nor
multiplicity affects the output. No computability claim is made.

Sources:
- Kleinberg and Mullainathan, [§2, p. 4](https://arxiv.org/pdf/2404.06757v1#page=4) and [§4, (4.2)–(4.6), pp. 10–11](https://arxiv.org/pdf/2404.06757v1#page=10),
  use one witness from the target outside each earlier incompatible language and select the
  last critical language before a cutoff. Their cutoff is the round number; here it is the
  number of distinct observations, so that repetitions cannot change the output.
- X. Li, Han, Jiang and Gao, *Characterizing Language Generation in the Limit* (preprint),
  [Theorem 3.1, (3.1), p. 5](https://arxiv.org/pdf/2609.10525v1#page=5), give the finite-witness set rule on a countably
  infinite universe. Their [Theorem 5.3, pp. 7–8](https://arxiv.org/pdf/2609.10525v1#page=7), together with (4.1), even
  gives singleton witnesses for a countable family there. The statement above needs only finite
  witnesses and allows an arbitrary nonempty universe. -/
theorem exists_finite_witness_generator {X : Type*} [Nonempty X] (C : Set (Set X))
    (hc : C.Countable) (hi : ∀ K ∈ C, K.Infinite) :
    ∃ G : Finset X → X, ∀ K ∈ C, ∃ A : Finset X, (↑A : Set X) ⊆ K ∧
      ∀ S : Finset X, A ⊆ S → (↑S : Set X) ⊆ K → G S ∈ K ∧ G S ∉ S := by
  classical
  by_cases empty : C = ∅
  · exact ⟨fun _ => Classical.arbitrary X, by simp [empty]⟩
  obtain ⟨L, he⟩ := hc.exists_eq_range (Set.nonempty_iff_ne_empty.mpr empty)
  have inf (i : ℕ) : (L i).Infinite := hi _ (he ▸ Set.mem_range_self i)
  refine ⟨chooseFromCritical (Classical.arbitrary X) L inf, ?_⟩
  intro K hK; rw [he] at hK; obtain ⟨z, rfl⟩ := hK
  obtain ⟨W, sub, witness⟩ := witnesses L (L z) (z + 1)
  obtain ⟨B, hB, size⟩ := (inf z).exists_subset_card_eq z
  refine ⟨W ∪ B, by simpa using Set.union_subset sub hB, fun S hS hK => ?_⟩
  have bound : z ≤ S.card := size ▸ Finset.card_le_card (Finset.subset_union_right.trans hS)
  exact critical_output _ L inf bound ⟨hK, fun i h le => witness i (by omega)
    (fun x hx => le (hS (Finset.mem_union_left _ hx)))⟩

/-- **A string has been observed exactly when it occurs before the prefix cutoff.** A prefix
of length $t$ includes the observations with zero-based indices strictly less than $t$.

Source: Li, Raman and Tewari, [§2.2, Definition 2.2](https://arxiv.org/pdf/2410.13714v5#page=5),
for the prefix of observations used in the novelty requirement. -/
theorem mem_observationPrefix {U : Set String} {t : ℕ} (w : ℕ → U) (x : U) :
    x ∈ observationPrefix w t ↔ ∃ k < t, w k = x := by
  change x ∈ List.ofFn (fun i : Fin t => w i.val) ↔ _
  rw [List.mem_ofFn]
  exact ⟨fun ⟨i, e⟩ => ⟨i, i.isLt, e⟩, fun ⟨k, hk, e⟩ => ⟨⟨k, hk⟩, e⟩⟩

private theorem eventually_seen {U : Set String} {K : Set U} {w : ℕ → U} (hw : Enumerates K w)
    (A : Finset U) : (↑A : Set U) ⊆ K → ∃ T, ∀ t, T ≤ t → A ⊆ (observationPrefix w t).toFinset := by
  classical
  induction A using Finset.induction_on with
  | empty => exact fun _ => ⟨0, by simp⟩
  | @insert x A hx ih =>
    intro h; obtain ⟨k, rfl⟩ := hw.2 x (h (Finset.mem_insert_self _ _))
    obtain ⟨T, hT⟩ := ih (fun a ha => h (Finset.mem_insert_of_mem ha))
    refine ⟨max (k + 1) T, fun t ht =>
      Finset.insert_subset ?_ (hT t (le_trans (le_max_right ..) ht))⟩
    exact List.mem_toFinset.mpr ((mem_observationPrefix w _).mpr ⟨k, by omega, rfl⟩)

private theorem generates_of_witness {U : Set String} {K : Set U} (G : Finset U → U)
    (hG : ∃ A : Finset U, (↑A : Set U) ⊆ K ∧
      ∀ S : Finset U, A ⊆ S → (↑S : Set U) ⊆ K → G S ∈ K ∧ G S ∉ S) :
    GeneratesFrom (fun p => G p.toFinset) K := by
  obtain ⟨A, sub, safe⟩ := hG
  intro w hw
  obtain ⟨T, time⟩ := eventually_seen hw A sub
  refine ⟨T, fun t ht => ?_⟩
  have obs : (↑(observationPrefix w t).toFinset : Set U) ⊆ K := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := (mem_observationPrefix w _).mp (List.mem_toFinset.mp hx)
    exact hw.1 _
  simpa using safe _ (time t ht) obs

/-- **Generation in the limit holds exactly when the universe is nonempty.** For a countable
family of infinite languages there is one total generator on all finite histories if the
universe is nonempty. If the universe is empty then even the empty history has no possible
output. This last boundary case matters when the family itself is empty.

Source: Kleinberg and Mullainathan, [§4, (4.1) and (4.6)](https://arxiv.org/pdf/2404.06757v1#page=9),
for eventual valid, unobserved outputs. The empty-universe distinction for a total generator
is proved here. -/
theorem generatable_iff_nonempty {U : Set String} (C : Set (Set U)) (hc : C.Countable)
    (hi : ∀ K ∈ C, K.Infinite) : (∃ g : List U → U, ∀ K ∈ C, GeneratesFrom g K) ↔ Nonempty U := by
  classical
  constructor
  · rintro ⟨g, _⟩; exact ⟨g []⟩
  · intro nonempty
    let : Nonempty U := nonempty
    obtain ⟨G, all⟩ := exists_finite_witness_generator C hc hi
    exact ⟨fun l => G l.toFinset, fun K hK => generates_of_witness G (all K hK)⟩


/-- **Generation in the limit.** Let $U$ be a countable set of strings and let $C$ be a countable
collection of infinite subsets of $U$. A Boolean oracle answers membership queries for each
language in $C$.

An enumeration of a target language $K$ is a sequence in $K$ in which every member of $K$ occurs;
repetitions are allowed. Write $p_t$ for its ordered prefix of length $t$, with $p_0$ empty.
A generator is a function $g$ from finite sequences in $U$ to $U$. It generates from $K$ in the
limit if every enumeration of $K$ has a threshold after which, at every step $t$, the string
$g(p_t)$ belongs to $K$ and has not appeared in $p_t$. The collection $C$ is generatable in the
limit if a single generator generates from each language in $C$. These are definitions, not an
assertion that every collection is generatable. No computability condition is imposed.

Source: J. Kleinberg and S. Mullainathan,
[Language Generation in the Limit](https://arxiv.org/abs/2404.06757v1), NeurIPS 2024, §2.

Source: J. Li, V. Raman and A. Tewari,
[Generation through the Lens of Learning Theory](https://arxiv.org/abs/2410.13714v5),
COLT 2025, §§2.1–2.2, Definitions 2.1–2.2 and Remark 2.3. -/
noncomputable def generationInTheLimit (U : Set String) (C : Set (Set U))
    (hU : U.Countable) (hC : C.Countable)
    (hInfinite : ∀ K : Set U, K ∈ C → K.Infinite)
    (membershipOracle : C → U → Bool)
    (hMembershipOracle : ∀ (L : C) (x : U),
      membershipOracle L x = true ↔ x ∈ (L : Set U)) :
    { predicates :
        (Set U → (ℕ → U) → Prop) ×
        ((List U → U) → Set U → Prop) × Prop //
      let isEnumeration := predicates.1
      let generatesFrom := predicates.2.1
      let generatable := predicates.2.2
      (∀ (K : Set U) (w : ℕ → U), isEnumeration K w ↔
        (∀ n : ℕ, w n ∈ K) ∧ ∀ x : U, x ∈ K → ∃ n : ℕ, w n = x) ∧
      (∀ (g : List U → U) (K : Set U), generatesFrom g K ↔
        ∀ w : ℕ → U, isEnumeration K w →
          ∃ tStar : ℕ, ∀ t : ℕ, tStar ≤ t →
            g (observationPrefix w t) ∈ K ∧
              g (observationPrefix w t) ∉ observationPrefix w t) ∧
      (generatable ↔ ∃ g : List U → U, ∀ K : Set U, K ∈ C → generatesFrom g K) } := by
  classical
  -- Represent a finite observed set by natural-number codes, and read the family through
  -- the supplied oracle. Outside encoded observations the total generator is unconstrained.
  let enc : U → ℕ := @Encodable.encode U hU.toEncodable
  have inj : Function.Injective enc := @Encodable.encode_injective U hU.toEncodable
  let emb : U ↪ ℕ := ⟨enc, inj⟩
  let lang (L : C) : Set U := {x | membershipOracle L x = true}
  have correct (L : C) : lang L = (L : Set U) := Set.ext (hMembershipOracle L)
  let fromCodes (F : Finset ℕ → U) := fun p : List U => F (p.toFinset.map emb)
  refine ⟨(Enumerates, GeneratesFrom, ∃ F : Finset ℕ → U, ∀ L : C, GeneratesFrom (fromCodes F)
    (lang L)), fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, ?_⟩
  constructor
  · rintro ⟨F, good⟩; refine ⟨fromCodes F, fun K hK => ?_⟩
    simpa only [correct] using good ⟨K, hK⟩
  · rintro ⟨g, _⟩
    let : Nonempty U := ⟨g []⟩
    obtain ⟨G, works⟩ := exists_finite_witness_generator C hC hInfinite
    let F (s : Finset ℕ) := G (s.preimage emb emb.injective.injOn)
    have decode (p : List U) : fromCodes F p = G p.toFinset := by
      exact congrArg G (Finset.preimage_map emb p.toFinset)
    refine ⟨F, fun L => ?_⟩
    rw [correct]
    have e : fromCodes F = fun p => G p.toFinset := funext decode
    rw [e]
    exact generates_of_witness G (works L L.property)

end Cslib.LanguageGeneration
