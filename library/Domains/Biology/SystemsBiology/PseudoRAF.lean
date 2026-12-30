/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.SystemsBiology.CatalyticReactionSystem
import Mathlib.Data.Fintype.EquivFin

/-!
# Pseudo-RAF sets and the alternating maxRAF algorithm

A pseudo-RAF of a catalytic reaction system replaces, in the definition of an RAF, the closure of
the food set by the food set together with all products of the reactions. This module proves that
the RAFs are exactly the nonempty pseudo-RAFs whose closure of the food set is the food set together
with their products, that unions of pseudo-RAFs are pseudo-RAFs, that the operators $f$ and $p$ are
monotone, and that the algorithm alternating the maximum pseudo-RAF with one application of $f$
returns the maximum RAF, or the empty set when there is no RAF.

## Main definitions

* `CatalyticReactionSystem.IsPseudoRAF`: pseudo-RAFs.
* `CatalyticReactionSystem.pseudoRAFFilter`, `CatalyticReactionSystem.fixP`: the operator $p$ and
  its iteration.
* `CatalyticReactionSystem.alternatingSeq`, `CatalyticReactionSystem.alternatingMaxRAF`: the
  sequence of the alternating algorithm and its term after $|\mathcal R|$ rounds.

## Main results

* `isRAF_iff`: Lemma (i); `isFoodGenerated_iff_closure_eq` relates it to food generation.
* `isPseudoRAF_sup`, `existsUnique_maximum_pseudoRAF`: Lemma (ii).
* `rafFilter_mono` (in `Domains.Biology.SystemsBiology.CatalyticReactionSystem`),
  `pseudoRAFFilter_mono`: Lemma (iii).
* `exists_first_stop`, `isRAF_alternatingMaxRAF`, `subset_alternatingMaxRAF`,
  `alternatingMaxRAF_eq_empty`: the alternating algorithm stops within $|\mathcal R|$ rounds and
  returns the maximum RAF, or $\emptyset$ when there is no RAF.
* `pseudoRAF_alternatingMaxRAF`: all of the above, as one statement.

## References

* [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
  sets* (Pseudo-RAFs and their use in a modified RAF algorithm; Appendix)][hordijk2015algorithms].
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology

namespace CatalyticReactionSystem

variable {X R : Type*} [DecidableEq X] (Q : CatalyticReactionSystem X R)

/-! ### Pseudo-RAFs -/

/-- **Pseudo-RAF.** Let $\rho(r)$ be the set of reactants of a reaction $r$ of a catalytic reaction
system, $C$ its catalysis relation and $F$ its food set, and let $\pi(\mathcal R')$ be the set of
products of the reactions of a set $\mathcal R'$ of reactions. The set $\mathcal R'$ is a pseudo-RAF
(pRAF) when every reaction $r \in \mathcal R'$ has $\rho(r) \subseteq F \cup \pi(\mathcal R')$ and
some catalyst $x \in F \cup \pi(\mathcal R')$, $(x, r) \in C$. The empty set is a pseudo-RAF.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (Pseudo-RAFs, Definition)][hordijk2015algorithms]. -/
def IsPseudoRAF (S : Finset R) : Prop :=
  ∀ r ∈ S, Q.Supported (Q.food ∪ Q.productsOf S) r

variable [DecidableEq R]

instance instDecidablePredIsPseudoRAF : DecidablePred Q.IsPseudoRAF := fun _ ↦ by
  unfold IsPseudoRAF
  infer_instance

/-- **The pseudo-RAF operator $p$.** Let $\rho(r)$ be the set of reactants of a reaction $r$ of a
catalytic reaction system, $C$ its catalysis relation and $F$ its food set, and let
$\pi(\mathcal R')$ be the set of products of the reactions of a set $\mathcal R'$ of reactions.
Then
$$p(\mathcal R') = \{ r \in \mathcal R' : \exists (x, r) \in C,\ \rho(r) \cup \{x\} \subseteq F \cup
\pi(\mathcal R')\},$$
the reactions of $\mathcal R'$ whose reactants and some catalyst lie in the food set or among the
products of $\mathcal R'$.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (A modified RAF algorithm)][hordijk2015algorithms]. -/
def pseudoRAFFilter (S : Finset R) : Finset R :=
  S.filter (Q.Supported (Q.food ∪ Q.productsOf S))

lemma pseudoRAFFilter_subset (S : Finset R) : Q.pseudoRAFFilter S ⊆ S :=
  Finset.filter_subset _ _

/-- **The pseudo-RAF operator is monotone.** For a catalytic reaction system with food set $F$, let
$p(\mathcal R')$ be the set of reactions of $\mathcal R'$ whose reactants and some catalyst lie in
$F \cup \pi(\mathcal R')$, where $\pi(\mathcal R')$ is the set of products of the reactions of
$\mathcal R'$. Then $\mathcal R_1 \subseteq \mathcal R_2$ implies
$p(\mathcal R_1) \subseteq p(\mathcal R_2)$.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (A modified RAF algorithm, Lemma 2)][hordijk2015algorithms]. -/
lemma pseudoRAFFilter_mono {S T : Finset R} (h : S ⊆ T) :
    Q.pseudoRAFFilter S ⊆ Q.pseudoRAFFilter T := by
  intro r hr
  rw [pseudoRAFFilter, Finset.mem_filter] at hr ⊢
  exact ⟨h hr.1, hr.2.mono _ (Finset.union_subset_union_right (Q.productsOf_mono h))⟩

lemma isPseudoRAF_iff_pseudoRAFFilter_eq (S : Finset R) :
    Q.IsPseudoRAF S ↔ Q.pseudoRAFFilter S = S := by
  rw [IsPseudoRAF, pseudoRAFFilter, Finset.filter_eq_self]

/-- **Unions of pseudo-RAFs are pseudo-RAFs.** For every finite family of pseudo-RAFs
$\mathcal R_i$ of a catalytic reaction system, $\bigcup_i \mathcal R_i$ is a pseudo-RAF.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (Pseudo-RAFs, Lemma 1 (ii))][hordijk2015algorithms]. -/
lemma isPseudoRAF_sup {ι : Type*} (s : Finset ι) (S : ι → Finset R)
    (h : ∀ i ∈ s, Q.IsPseudoRAF (S i)) : Q.IsPseudoRAF (s.sup S) := by
  intro r hr
  obtain ⟨i, hi, hri⟩ := Finset.mem_sup.mp hr
  exact (h i hi r hri).mono _
    (Finset.union_subset_union_right (Q.productsOf_mono (Finset.le_sup (f := S) hi)))

omit [DecidableEq R] in
/-- **Iterating an operator that only removes reactions.** Let $g$ map each finite set of reactions
$T$ to a subset $g(T) \subseteq T$. Then applying $g$ to $T$ as many times as $T$ has elements gives
a fixed point of $g$: $g(g^{|T|}(T)) = g^{|T|}(T)$.

Source: derived here. -/
lemma iterate_card_isFixed (g : Finset R → Finset R) (hg : ∀ T, g T ⊆ T) (T : Finset R) :
    g (g^[T.card] T) = g^[T.card] T := by
  induction h : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hfix : g T = T
    · rw [Function.iterate_fixed hfix]
      exact hfix
    · have hlt : (g T).card < T.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hg T, hfix⟩)
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      have hfixed := ih (g T).card (by omega) (g T) rfl
      have hstable (k : ℕ) : g^[(g T).card + k] (g T) = g^[(g T).card] (g T) := by
        induction k with
        | zero => rfl
        | succ k ihk => rw [← Nat.add_assoc, Function.iterate_succ_apply', ihk, hfixed]
      obtain ⟨k, hk⟩ : ∃ k, n' = (g T).card + k := ⟨n' - (g T).card, by omega⟩
      rw [hk, hstable]
      exact hfixed

/-- **Iterating $p$.** For a catalytic reaction system with food set $F$, let $p(\mathcal R')$ be
the set of reactions of $\mathcal R'$ whose reactants and some catalyst lie in
$F \cup \pi(\mathcal R')$, where $\pi(\mathcal R')$ is the set of products of the reactions of
$\mathcal R'$. Then $\mathrm{fix}_p(\mathcal R') = p^{|\mathcal R'|}(\mathcal R')$, the result of
applying $p$ to $\mathcal R'$ as many times as $\mathcal R'$ has elements.

Source: introduced here for the operator $\mathrm{fix}_p$ of [W. Hordijk, J. I. Smith and M. Steel,
*Algorithms for detecting and analysing autocatalytic sets* (A modified RAF
algorithm)][hordijk2015algorithms], which is defined there as $p^n(\mathcal R')$ for the least
$n > 0$ with $p^n(\mathcal R') = p^{n-1}(\mathcal R')$ or $p^n(\mathcal R') = \emptyset$. -/
def fixP (S : Finset R) : Finset R :=
  Q.pseudoRAFFilter^[S.card] S

/-- **$\mathrm{fix}_p$ is a fixed point of $p$.** For a catalytic reaction system with food set $F$,
let $p(\mathcal R')$ be the set of reactions of $\mathcal R'$ whose reactants and some catalyst lie
in $F \cup \pi(\mathcal R')$, where $\pi(\mathcal R')$ is the set of products of the reactions of
$\mathcal R'$, and let $\mathrm{fix}_p(\mathcal R') = p^{|\mathcal R'|}(\mathcal R')$. Then
$p(\mathrm{fix}_p(\mathcal R')) = \mathrm{fix}_p(\mathcal R')$.

Source: derived here. -/
lemma pseudoRAFFilter_fixP (S : Finset R) : Q.pseudoRAFFilter (Q.fixP S) = Q.fixP S :=
  iterate_card_isFixed _ Q.pseudoRAFFilter_subset S

/-- **$\mathrm{fix}_p$ is where the iteration of $p$ stops.** For a catalytic reaction system with
food set $F$, let $p(\mathcal R')$ be the set of reactions of $\mathcal R'$ whose reactants and
some catalyst lie in $F \cup \pi(\mathcal R')$, where $\pi(\mathcal R')$ is the set of products of
the reactions of $\mathcal R'$, and let $\mathrm{fix}_p(\mathcal R') = p^{|\mathcal R'|}
(\mathcal R')$. If $p^m(\mathcal R')$ is a fixed point of $p$, then
$\mathrm{fix}_p(\mathcal R') = p^m(\mathcal R')$.

Source: derived here. -/
lemma fixP_eq_iterate {S : Finset R} {m : ℕ}
    (hm : Q.pseudoRAFFilter (Q.pseudoRAFFilter^[m] S) = Q.pseudoRAFFilter^[m] S) :
    Q.fixP S = Q.pseudoRAFFilter^[m] S := by
  rcases le_total m S.card with h | h
  · obtain ⟨k, hk⟩ : ∃ k, S.card = k + m := ⟨S.card - m, by omega⟩
    rw [fixP, hk, Function.iterate_add_apply, Function.iterate_fixed hm]
  · obtain ⟨k, hk⟩ : ∃ k, m = k + S.card := ⟨m - S.card, by omega⟩
    rw [hk, Function.iterate_add_apply, ← fixP, Function.iterate_fixed (Q.pseudoRAFFilter_fixP S)]

lemma fixP_subset (S : Finset R) : Q.fixP S ⊆ S := by
  have h (n : ℕ) : Q.pseudoRAFFilter^[n] S ⊆ S := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (Q.pseudoRAFFilter_subset _).trans ih
  exact h _

lemma isPseudoRAF_fixP (S : Finset R) : Q.IsPseudoRAF (Q.fixP S) :=
  (Q.isPseudoRAF_iff_pseudoRAFFilter_eq _).mpr (Q.pseudoRAFFilter_fixP S)

/-- A pseudo-RAF inside a set stays inside every iterate of $p$ on that set. -/
private lemma subset_iterate_of_isPseudoRAF {M S : Finset R} (hM : Q.IsPseudoRAF M)
    (hMS : M ⊆ S) (n : ℕ) : M ⊆ Q.pseudoRAFFilter^[n] S := by
  induction n with
  | zero => exact hMS
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← (Q.isPseudoRAF_iff_pseudoRAFFilter_eq M).mp hM]
    exact Q.pseudoRAFFilter_mono ih

/-- **$\mathrm{fix}_p$ is the maximum pseudo-RAF inside a set.** For a catalytic reaction system
with food set $F$, let $p(\mathcal R')$ be the set of reactions of $\mathcal R'$ whose reactants and
some catalyst lie in $F \cup \pi(\mathcal R')$, where $\pi(\mathcal R')$ is the set of products of
the reactions of $\mathcal R'$, and let $\mathrm{fix}_p(\mathcal R') = p^{|\mathcal R'|}
(\mathcal R')$. Then $\mathrm{fix}_p(\mathcal R')$ is the greatest pseudo-RAF contained in
$\mathcal R'$.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (A modified RAF algorithm)][hordijk2015algorithms], which states it for the set of all
reactions and for the reduced set of reactions in each round of its algorithm; for an arbitrary set
of reactions it is derived here. -/
lemma isGreatest_fixP (S : Finset R) :
    IsGreatest {M | Q.IsPseudoRAF M ∧ M ⊆ S} (Q.fixP S) :=
  ⟨⟨Q.isPseudoRAF_fixP S, Q.fixP_subset S⟩,
    fun _ hM ↦ Q.subset_iterate_of_isPseudoRAF hM.1 hM.2 _⟩

omit [DecidableEq R] in
/-- **The maximum pseudo-RAF.** A catalytic reaction system with finitely many reactions has a
unique pseudo-RAF that contains every pseudo-RAF (it may be empty).

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (Pseudo-RAFs, after Lemma 1)][hordijk2015algorithms]. -/
lemma existsUnique_maximum_pseudoRAF [Finite R] :
    ∃! M, Q.IsPseudoRAF M ∧ ∀ S, Q.IsPseudoRAF S → S ⊆ M := by
  classical
  have := Fintype.ofFinite R
  have hg := Q.isGreatest_fixP Finset.univ
  refine ⟨Q.fixP Finset.univ, ⟨hg.1.1, fun S hS ↦ hg.2 ⟨hS, Finset.subset_univ S⟩⟩, ?_⟩
  rintro M ⟨hM, hmax⟩
  exact Finset.Subset.antisymm (hg.2 ⟨hM, Finset.subset_univ M⟩) (hmax _ hg.1.1)

/-! ### RAFs and pseudo-RAFs -/

variable [Fintype X]

omit [DecidableEq R] in
/-- **Food generation for pseudo-RAFs.** For a pseudo-RAF $\mathcal R'$ of a catalytic reaction
system on a finite type of molecule types with food set $F$, $\mathcal R'$ is food-generated
(every reactant of every reaction of $\mathcal R'$ lies in the closure
$\mathrm{cl}_{\mathcal R'}(F)$ of $F$ under $\mathcal R'$) exactly when
$\mathrm{cl}_{\mathcal R'}(F) = F \cup \pi(\mathcal R')$, where $\pi(\mathcal R')$ is the set of
products of the reactions of $\mathcal R'$.

Source: derived here; [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing
autocatalytic sets* (Pseudo-RAFs, proof of Lemma 1)][hordijk2015algorithms] states this equivalence,
citing Lemma 3.1 of its reference 29. -/
lemma isFoodGenerated_iff_closure_eq {S : Finset R} (hS : Q.IsPseudoRAF S) :
    Q.IsFoodGenerated S ↔ Q.closure S Q.food = Q.food ∪ Q.productsOf S :=
  ⟨Q.closure_eq_of_isFoodGenerated, fun h r hr ↦ h ▸ (hS r hr).1⟩

omit [DecidableEq R] in
/-- **RAFs are the nonempty pseudo-RAFs that generate their products.** A set $\mathcal R'$ of
reactions of a catalytic reaction system on a finite type of molecule types with food set $F$ is an
RAF exactly when it is nonempty, a pseudo-RAF, and $\mathrm{cl}_{\mathcal R'}(F) = F \cup
\pi(\mathcal R')$, where $\mathrm{cl}_{\mathcal R'}(F)$ is the closure of $F$ under $\mathcal R'$
and $\pi(\mathcal R')$ the set of products of its reactions.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (Pseudo-RAFs, Lemma 1 (i))][hordijk2015algorithms]. -/
lemma isRAF_iff (S : Finset R) :
    Q.IsRAF S ↔
      S.Nonempty ∧ Q.closure S Q.food = Q.food ∪ Q.productsOf S ∧ Q.IsPseudoRAF S := by
  constructor
  · rintro ⟨hne, hsup⟩
    have hgen := Q.closure_eq_of_isFoodGenerated fun r hr ↦ (hsup r hr).1
    exact ⟨hne, hgen, fun r hr ↦ hgen ▸ hsup r hr⟩
  · rintro ⟨hne, hgen, hp⟩
    exact ⟨hne, fun r hr ↦ hgen ▸ hp r hr⟩

/-! ### The alternating algorithm -/

/-- **The alternating sequence.** For a catalytic reaction system with finitely many molecule types
and reactions and food set $F$, let $f(\mathcal R')$ be the set of reactions of $\mathcal R'$ whose
reactants and some catalyst lie in the closure $\mathrm{cl}_{\mathcal R'}(F)$ of $F$ under
$\mathcal R'$, let $p(\mathcal R')$ be the set of those whose reactants and some catalyst lie in
$F \cup \pi(\mathcal R')$, where $\pi(\mathcal R')$ is the set of products of the reactions of
$\mathcal R'$, and let $\mathrm{fix}_p(\mathcal R') = p^{|\mathcal R'|}(\mathcal R')$.
The alternating sequence is $\mathcal R_0 = \mathcal R$, the set of all reactions, and
$\mathcal R_{k+1} = f(\mathrm{fix}_p(\mathcal R_k))$ for $k \ge 0$.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (A modified RAF algorithm, proof of Theorem 1)][hordijk2015algorithms]. -/
def alternatingSeq [Fintype R] : ℕ → Finset R
  | 0 => Finset.univ
  | k + 1 => Q.rafFilter (Q.fixP (alternatingSeq k))

/-- **The output of the alternating algorithm.** Consider a catalytic reaction system with finitely
many molecule types and reactions. With $F$ the food set, let $f(\mathcal R')$ be the set of
reactions of $\mathcal R'$ whose reactants and some catalyst lie in the closure
$\mathrm{cl}_{\mathcal R'}(F)$ of $F$ under $\mathcal R'$, let $p(\mathcal R')$ be the set of those
whose reactants and some catalyst lie in $F \cup \pi(\mathcal R')$, where $\pi(\mathcal R')$ is the
set of products of the reactions of $\mathcal R'$, and let $\mathrm{fix}_p(\mathcal R') =
p^{|\mathcal R'|} (\mathcal R')$. The output is the term $\mathcal R_{|\mathcal R|}$ of the
alternating sequence $\mathcal R_0 = \mathcal R$, the set of all reactions, $\mathcal R_{k+1} =
f(\mathrm{fix}_p(\mathcal R_k))$, where $|\mathcal R|$ is the number of reactions.

Source: introduced here for the output of the modified RAF algorithm of [W. Hordijk, J. I. Smith
and M. Steel, *Algorithms for detecting and analysing autocatalytic sets* (A modified RAF
algorithm)][hordijk2015algorithms], which returns $\mathcal R_k$ for the first $k$ with
$f(\mathcal R_k) = \mathcal R_k$ or $\mathcal R_k = \emptyset$. -/
def alternatingMaxRAF [Fintype R] : Finset R :=
  Q.alternatingSeq (Fintype.card R)

variable [Fintype R]

lemma alternatingSeq_succ_subset (k : ℕ) : Q.alternatingSeq (k + 1) ⊆ Q.alternatingSeq k :=
  (Q.rafFilter_subset _).trans (Q.fixP_subset _)

/-- Every RAF lies in every term of the alternating sequence. -/
private lemma subset_alternatingSeq {M : Finset R} (hM : Q.IsRAF M) (k : ℕ) :
    M ⊆ Q.alternatingSeq k := by
  induction k with
  | zero => exact Finset.subset_univ M
  | succ k ih =>
    have hfix : M ⊆ Q.fixP (Q.alternatingSeq k) :=
      (Q.isGreatest_fixP _).2 ⟨((Q.isRAF_iff M).mp hM).2.2, ih⟩
    rw [alternatingSeq, ← ((Q.isRAF_iff_rafFilter_eq M).mp hM).2]
    exact Q.rafFilter_mono hfix

/-- Once the stopping rule holds, the sequence is constant. -/
private lemma alternatingSeq_succ_eq {k : ℕ}
    (h : Q.rafFilter (Q.alternatingSeq k) = Q.alternatingSeq k ∨ Q.alternatingSeq k = ∅) :
    Q.alternatingSeq (k + 1) = Q.alternatingSeq k := by
  rcases h with h | h
  · have hp : Q.pseudoRAFFilter (Q.alternatingSeq k) = Q.alternatingSeq k := by
      refine Finset.filter_true_of_mem fun r hr ↦ ?_
      rw [← h, rafFilter, Finset.mem_filter] at hr
      exact hr.2.mono _ (Q.closure_subset_union_productsOf _ _)
    rw [alternatingSeq, fixP, Function.iterate_fixed hp, h]
  · rw [h]
    exact Finset.subset_empty.mp (h ▸ Q.alternatingSeq_succ_subset k)

/-- While the stopping rule fails, each round removes a reaction. -/
private lemma card_add_le {k : ℕ}
    (h : ∀ j < k, ¬ (Q.rafFilter (Q.alternatingSeq j) = Q.alternatingSeq j ∨
      Q.alternatingSeq j = ∅)) :
    (Q.alternatingSeq k).card + k ≤ Fintype.card R := by
  induction k with
  | zero => simp [alternatingSeq]
  | succ k ih =>
    have hk := not_or.mp (h k (Nat.lt_succ_self k))
    have ih' := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have hne : Q.alternatingSeq (k + 1) ≠ Q.alternatingSeq k := by
      intro heq
      have heq' : Q.rafFilter (Q.fixP (Q.alternatingSeq k)) = Q.alternatingSeq k := heq
      have hsub : Q.alternatingSeq k ⊆ Q.fixP (Q.alternatingSeq k) := by
        have h' := Q.rafFilter_subset (Q.fixP (Q.alternatingSeq k))
        rwa [heq'] at h'
      have hfix : Q.fixP (Q.alternatingSeq k) = Q.alternatingSeq k :=
        Finset.Subset.antisymm (Q.fixP_subset _) hsub
      rw [hfix] at heq'
      exact hk.1 heq'
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Q.alternatingSeq_succ_subset k, hne⟩)
    omega

/-- **The alternating algorithm stops within $|\mathcal R|$ rounds.** Consider a catalytic reaction
system with finitely many molecule types and reactions. With $F$ the food set, let $f(\mathcal R')$
be the set of reactions of $\mathcal R'$ whose reactants and some catalyst lie in the closure
$\mathrm{cl}_{\mathcal R'}(F)$ of $F$ under $\mathcal R'$, let $p(\mathcal R')$ be the set of those
whose reactants and some catalyst lie in $F \cup \pi(\mathcal R')$, where $\pi(\mathcal R')$ is the
set of products of the reactions of $\mathcal R'$, and let $\mathrm{fix}_p(\mathcal R') =
p^{|\mathcal R'|} (\mathcal R')$. Consider the alternating sequence $\mathcal R_0 = \mathcal R$, the
set of all reactions, $\mathcal R_{k+1} = f(\mathrm{fix}_p(\mathcal R_k))$. There is a first $k$
with $f(\mathcal R_k) = \mathcal R_k$ or $\mathcal R_k = \emptyset$; it is at most the number
$|\mathcal R|$ of reactions, and $\mathcal R_k = \mathcal R_{|\mathcal R|}$.

Source: derived here. -/
lemma exists_first_stop :
    ∃ k ≤ Fintype.card R,
      (Q.rafFilter (Q.alternatingSeq k) = Q.alternatingSeq k ∨ Q.alternatingSeq k = ∅) ∧
      (∀ j < k, ¬ (Q.rafFilter (Q.alternatingSeq j) = Q.alternatingSeq j ∨
        Q.alternatingSeq j = ∅)) ∧
      Q.alternatingSeq k = Q.alternatingMaxRAF := by
  classical
  have hex : ∃ k, Q.rafFilter (Q.alternatingSeq k) = Q.alternatingSeq k ∨
      Q.alternatingSeq k = ∅ := by
    by_contra hno
    have hno' := not_exists.mp hno
    have h := Q.card_add_le (k := Fintype.card R) fun j _ ↦ hno' j
    have hempty : Q.alternatingSeq (Fintype.card R) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    exact hno' (Fintype.card R) (Or.inr hempty)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj, ?_⟩
  · by_contra hgt
    replace hgt := not_le.mp hgt
    have h := Q.card_add_le (k := Fintype.card R) fun j hj ↦ Nat.find_min hex (by omega)
    exact Nat.find_min hex hgt (Or.inr (Finset.card_eq_zero.mp (by omega)))
  · have hconst (m : ℕ) :
        Q.alternatingSeq (Nat.find hex + m) = Q.alternatingSeq (Nat.find hex) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [← Nat.add_assoc, Q.alternatingSeq_succ_eq (ih ▸ Nat.find_spec hex), ih]
    have hle : Nat.find hex ≤ Fintype.card R := by
      by_contra hgt
      replace hgt := not_le.mp hgt
      have h := Q.card_add_le (k := Fintype.card R) fun j hj ↦ Nat.find_min hex (by omega)
      exact Nat.find_min hex hgt (Or.inr (Finset.card_eq_zero.mp (by omega)))
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card R = Nat.find hex + m :=
      ⟨Fintype.card R - Nat.find hex, by omega⟩
    rw [alternatingMaxRAF, hm, hconst]

/-- The stopping rule holds at the output. -/
private lemma alternatingMaxRAF_stop :
    Q.rafFilter Q.alternatingMaxRAF = Q.alternatingMaxRAF ∨ Q.alternatingMaxRAF = ∅ := by
  obtain ⟨k, -, hk, -, hout⟩ := Q.exists_first_stop
  exact hout ▸ hk

/-- **Every RAF lies in the output of the alternating algorithm.** Consider a catalytic reaction
system with finitely many molecule types and reactions. With $F$ the food set, let $f(\mathcal R')$
be the set of reactions of $\mathcal R'$ whose reactants and some catalyst lie in the closure
$\mathrm{cl}_{\mathcal R'}(F)$ of $F$ under $\mathcal R'$, let $p(\mathcal R')$ be the set of those
whose reactants and some catalyst lie in $F \cup \pi(\mathcal R')$, where $\pi(\mathcal R')$ is the
set of products of the reactions of $\mathcal R'$, and let $\mathrm{fix}_p(\mathcal R') =
p^{|\mathcal R'|} (\mathcal R')$. Then every RAF is contained in the term $\mathcal R_{|\mathcal
R|}$ of the alternating sequence $\mathcal R_0 = \mathcal R$, the set of all reactions, $\mathcal
R_{k+1} = f(\mathrm{fix}_p(\mathcal R_k))$, where $|\mathcal R|$ is the number of reactions.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (A modified RAF algorithm, proof of Theorem 1)][hordijk2015algorithms]; that
the output is $\mathcal R_{|\mathcal R|}$ is derived here. -/
lemma subset_alternatingMaxRAF {S : Finset R} (hS : Q.IsRAF S) : S ⊆ Q.alternatingMaxRAF :=
  Q.subset_alternatingSeq hS _

/-- **The alternating algorithm returns an RAF when there is one.** Consider a catalytic reaction
system with finitely many molecule types and reactions that has an RAF. With $F$ the food set, let
$f(\mathcal R')$ be the set of reactions of $\mathcal R'$ whose reactants and some catalyst lie in
the closure $\mathrm{cl}_{\mathcal R'}(F)$ of $F$ under $\mathcal R'$, let $p(\mathcal R')$ be the
set of those whose reactants and some catalyst lie in $F \cup \pi(\mathcal R')$, where $\pi(\mathcal
R')$ is the set of products of the reactions of $\mathcal R'$, and let $\mathrm{fix}_p(\mathcal R')
= p^{|\mathcal R'|} (\mathcal R')$. Then the term $\mathcal R_{|\mathcal R|}$ of the alternating
sequence $\mathcal R_0 = \mathcal R$, the set of all reactions, $\mathcal R_{k+1} =
f(\mathrm{fix}_p(\mathcal R_k))$, where $|\mathcal R|$ is the number of reactions, is an RAF.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (A modified RAF algorithm, Theorem 1)][hordijk2015algorithms]; that the
output is $\mathcal R_{|\mathcal R|}$ is derived here. -/
lemma isRAF_alternatingMaxRAF (h : ∃ S, Q.IsRAF S) : Q.IsRAF Q.alternatingMaxRAF := by
  obtain ⟨M, hM⟩ := h
  have hne : Q.alternatingMaxRAF.Nonempty := hM.1.mono (Q.subset_alternatingMaxRAF hM)
  rcases Q.alternatingMaxRAF_stop with hfix | hempty
  · exact (Q.isRAF_iff_rafFilter_eq _).mpr ⟨hne, hfix⟩
  · exact absurd hempty (Finset.nonempty_iff_ne_empty.mp hne)

/-- **The alternating algorithm returns $\emptyset$ when there is no RAF.** Consider a catalytic
reaction system with finitely many molecule types and reactions that has no RAF. With $F$ the food
set, let $f(\mathcal R')$ be the set of reactions of $\mathcal R'$ whose reactants and some catalyst
lie in the closure $\mathrm{cl}_{\mathcal R'}(F)$ of $F$ under $\mathcal R'$, let $p(\mathcal R')$
be the set of those whose reactants and some catalyst lie in $F \cup \pi(\mathcal R')$, where
$\pi(\mathcal R')$ is the set of products of the reactions of $\mathcal R'$, and let
$\mathrm{fix}_p(\mathcal R') = p^{|\mathcal R'|} (\mathcal R')$. Then the term $\mathcal
R_{|\mathcal R|}$ of the alternating sequence $\mathcal R_0 = \mathcal R$, the set of all reactions,
$\mathcal R_{k+1} = f(\mathrm{fix}_p(\mathcal R_k))$, where $|\mathcal R|$ is the number of
reactions, is empty.

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (A modified RAF algorithm, Theorem 1)][hordijk2015algorithms]; that the
output is $\mathcal R_{|\mathcal R|}$ is derived here. -/
lemma alternatingMaxRAF_eq_empty (h : ¬ ∃ S, Q.IsRAF S) : Q.alternatingMaxRAF = ∅ := by
  rcases Q.alternatingMaxRAF_stop with hfix | hempty
  · by_contra hne
    exact h ⟨_, (Q.isRAF_iff_rafFilter_eq _).mpr ⟨Finset.nonempty_iff_ne_empty.mpr hne, hfix⟩⟩
  · exact hempty

/-- **Pseudo-RAF sets and the alternating maxRAF algorithm.** Let $Q = (X, \mathcal R, C, F)$ be a
catalytic reaction system with finitely many molecule types and reactions: each reaction $r$ has a
set $\rho(r)$ of reactants and a set $\pi(r)$ of products, $C \subseteq X \times \mathcal R$ is
the catalysis relation and $F \subseteq X$ the food set. For $\mathcal R' \subseteq \mathcal R$
let $\pi(\mathcal R') = \bigcup_{r \in \mathcal R'} \pi(r)$, and let the closure
$\mathrm{cl}_{\mathcal R'}(F)$ be the smallest set containing $F$ that contains $\pi(r)$ whenever it
contains $\rho(r)$, for $r \in \mathcal R'$.

A nonempty $\mathcal R'$ is an RAF if every $r \in \mathcal R'$ has its reactants and some
catalyst in $\mathrm{cl}_{\mathcal R'}(F)$, and $\mathcal R'$ is a pseudo-RAF (pRAF) if every
$r \in \mathcal R'$ has its reactants and some catalyst in $F \cup \pi(\mathcal R')$. Let
$f(\mathcal R')$ and $p(\mathcal R')$ be the sets of reactions of $\mathcal R'$ whose reactants and
some catalyst lie in $\mathrm{cl}_{\mathcal R'}(F)$, respectively in $F \cup \pi(\mathcal R')$, and
let $\mathrm{fix}_p(\mathcal R') = p^{|\mathcal R'|}(\mathcal R')$, the result of iterating $p$ from
$\mathcal R'$ until it stops changing (possibly at $\emptyset$). Then:

(i) the RAFs of $Q$ are exactly its nonempty pRAFs $\mathcal R'$ with
$\mathrm{cl}_{\mathcal R'}(F) = F \cup \pi(\mathcal R')$;

(ii) a union of pRAFs is a pRAF, and $Q$ has a unique maximum pRAF, a pRAF that contains every pRAF
(the empty set is a pRAF, so this maximum may be empty);

(iii) $f$ and $p$ are monotone: $\mathcal R_1 \subseteq \mathcal R_2$ implies
$f(\mathcal R_1) \subseteq f(\mathcal R_2)$ and $p(\mathcal R_1) \subseteq p(\mathcal R_2)$;

(iv) set $\mathcal R_0 = \mathcal R$ and $\mathcal R_{k+1} = f(\mathrm{fix}_p(\mathcal R_k))$ for
$k \ge 0$. There is a first $k$ with $f(\mathcal R_k) = \mathcal R_k$ or $\mathcal R_k = \emptyset$;
it is at most $|\mathcal R|$, and $\mathcal R_k = \mathcal R_{|\mathcal R|}$. If $Q$ has an RAF,
this set is an RAF that contains every RAF, the maximum RAF (maxRAF) of $Q$; otherwise it is
$\emptyset$.

Source claims: Finding the maximum pRAF is equivalent to finding the minimal truth assignment of a
propositional Horn formula, built from the system after uncatalysed reactions are deleted and each
catalysed reaction is replaced by one copy per catalyst with that catalyst added as a reactant, and
unit propagation solves such formulas in linear time (Pseudo-RAFs, after Lemma 1; Appendix, pRAFs
and HORN-SAT). The closure computation needed by each application of $f$ is the most expensive part
of the basic RAF algorithm, a claim the source credits to its reference 9 (A modified RAF algorithm;
Conclusions), and the basic algorithm, which iterates $f$ alone, runs in worst-case time
$O(|\mathcal R|^2 \log |\mathcal R|)$, a bound it credits to its references 9 and 11 (The basic RAF
algorithm). Alternating with $\mathrm{fix}_p$ can reduce the number of closure computations (A
modified RAF algorithm).

Source: [W. Hordijk, J. I. Smith and M. Steel, *Algorithms for detecting and analysing autocatalytic
sets* (Pseudo-RAFs and their use in a modified RAF algorithm: Definition, Lemma 1, Lemma 2 and
Theorem 1)][hordijk2015algorithms]; the existence of a first stopping $k$, the bound
$k \le |\mathcal R|$ and $\mathcal R_k = \mathcal R_{|\mathcal R|}$ are derived here. -/
theorem pseudoRAF_alternatingMaxRAF :
    (∀ S : Finset R,
      Q.IsRAF S ↔ S.Nonempty ∧ Q.closure S Q.food = Q.food ∪ Q.productsOf S ∧ Q.IsPseudoRAF S) ∧
    (∀ 𝒮 : Finset (Finset R), (∀ S ∈ 𝒮, Q.IsPseudoRAF S) → Q.IsPseudoRAF (𝒮.sup id)) ∧
    (∃! M, Q.IsPseudoRAF M ∧ ∀ S, Q.IsPseudoRAF S → S ⊆ M) ∧
    (∀ S T : Finset R, S ⊆ T →
      Q.rafFilter S ⊆ Q.rafFilter T ∧ Q.pseudoRAFFilter S ⊆ Q.pseudoRAFFilter T) ∧
    (∃ k ≤ Fintype.card R,
      (Q.rafFilter (Q.alternatingSeq k) = Q.alternatingSeq k ∨ Q.alternatingSeq k = ∅) ∧
      (∀ j < k, ¬ (Q.rafFilter (Q.alternatingSeq j) = Q.alternatingSeq j ∨
        Q.alternatingSeq j = ∅)) ∧
      Q.alternatingSeq k = Q.alternatingMaxRAF) ∧
    ((∃ S, Q.IsRAF S) →
      Q.IsRAF Q.alternatingMaxRAF ∧ ∀ S, Q.IsRAF S → S ⊆ Q.alternatingMaxRAF) ∧
    ((¬ ∃ S, Q.IsRAF S) → Q.alternatingMaxRAF = ∅) :=
  ⟨Q.isRAF_iff, fun 𝒮 h ↦ Q.isPseudoRAF_sup 𝒮 id h, Q.existsUnique_maximum_pseudoRAF,
    fun _ _ h ↦ ⟨Q.rafFilter_mono h, Q.pseudoRAFFilter_mono h⟩, Q.exists_first_stop,
    fun h ↦ ⟨Q.isRAF_alternatingMaxRAF h, fun _ hS ↦ Q.subset_alternatingMaxRAF hS⟩,
    Q.alternatingMaxRAF_eq_empty⟩

end CatalyticReactionSystem

end Domains.Biology.SystemsBiology
