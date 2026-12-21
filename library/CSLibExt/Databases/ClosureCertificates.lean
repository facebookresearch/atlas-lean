/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies

/-!
# Certificates for attribute closures

Let `F` be a finite set of functional dependencies over a finite type of attributes and `X⁺` the
attribute closure of a set `X` of attributes under `F` (`Cslib.Databases.attrClosure`). Call a set
`C` of attributes *closed* under `F` when it contains the right side of every dependency of `F`
whose left side it contains. Membership in `X⁺` has certificates in both directions.

* An attribute outside a closed set containing `X` is outside `X⁺`
  (`attrClosure_subset_of_closed`), and `X⁺` is the intersection of the closed sets containing `X`
  (`mem_attrClosure_iff_forall_closed`). The underlying fact about derivations is
  `Derives.rhs_subset_of_closed`.
* An attribute that carries a rank in a ranked derivation from `X`, where every attribute with
  rank `k` is on the right side of a dependency of `F` whose left side consists of attributes of `X`
  and attributes with ranks below `k`, is in `X⁺` (`mem_attrClosure_of_ranked`). Conversely, rank
  each attribute by the first round of the closure algorithm that adds it: the ranks are at most the
  number of attributes, and every attribute of `X⁺` outside `X` is on the right side of a dependency
  of `F` whose left-side attributes lie in `X⁺` and have smaller ranks (`exists_attrClosure_rank`).
-/

@[expose] public section

namespace Cslib.Databases

variable {A : Type*} [DecidableEq A]

/-- **Closed sets are closed under derivable dependencies.** Let $F$ be a finite set of functional
dependencies over a type $A$ of attributes, and let $C$ be a finite set of attributes such that
$Z \subseteq C$ for every dependency $Y \to Z$ of $F$ with $Y \subseteq C$. If a functional
dependency $f$ is derivable from $F$ with Armstrong's axioms and the left side of $f$ is contained
in $C$, then so is its right side.

Source: derived here. -/
theorem Derives.rhs_subset_of_closed {F : Finset (FD A)} {C : Finset A}
    (hC : ∀ g ∈ F, g.lhs ⊆ C → g.rhs ⊆ C) : ∀ {f : FD A}, Derives F f → f.lhs ⊆ C → f.rhs ⊆ C
  | _, .mem hg, h => hC _ hg h
  | _, .refl hYX, h => hYX.trans h
  | _, .augment _ hd, h => Finset.union_subset
      (Derives.rhs_subset_of_closed hC hd (Finset.subset_union_left.trans h))
      (Finset.subset_union_right.trans h)
  | _, .trans h₁ h₂, h => by
    have hY := Derives.rhs_subset_of_closed hC h₁ h
    have hZ := Derives.rhs_subset_of_closed hC h₂ hY
    exact hZ

/-- A closure round adds the right sides of the dependencies whose left sides are in. -/
private theorem mem_closureStep {F : Finset (FD A)} {Y : Finset A} {a : A} :
    a ∈ closureStep F Y ↔ a ∈ Y ∨ ∃ g ∈ F, g.lhs ⊆ Y ∧ a ∈ g.rhs := by
  simp only [closureStep, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, and_assoc]

/-- The closure loop with at most `m` rounds returns the result of some number `j ≤ m` of closure
rounds. -/
private theorem exists_closureLoop_eq_iterate (F : Finset (FD A)) :
    ∀ (m : ℕ) (Y : Finset A), ∃ j ≤ m, closureLoop F m Y = (closureStep F)^[j] Y
  | 0, _ => ⟨0, le_rfl, rfl⟩
  | m + 1, Y => by
    simp only [closureLoop]
    split_ifs
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨j, hj, he⟩ := exists_closureLoop_eq_iterate F m (closureStep F Y)
      exact ⟨j + 1, by omega, by rw [he, Function.iterate_succ_apply]⟩

open Classical in
/-- The least number of closure rounds from `X` whose result contains `a`, and `0` when no number
of rounds gives a result containing `a`. -/
private noncomputable def firstRound (F : Finset (FD A)) (X : Finset A) (a : A) : ℕ :=
  if h : ∃ k, a ∈ (closureStep F)^[k] X then Nat.find h else 0

private theorem firstRound_spec {F : Finset (FD A)} {X : Finset A} {a : A}
    (h : ∃ k, a ∈ (closureStep F)^[k] X) :
    a ∈ (closureStep F)^[firstRound F X a] X ∧
      ∀ m < firstRound F X a, a ∉ (closureStep F)^[m] X := by
  classical
  rw [firstRound, dite_eq_left h]
  exact ⟨Nat.find_spec h, fun m hm => Nat.find_min h hm⟩

private theorem firstRound_le {F : Finset (FD A)} {X : Finset A} {a : A} {k : ℕ}
    (hk : a ∈ (closureStep F)^[k] X) : firstRound F X a ≤ k := by
  classical
  rw [firstRound, dite_eq_left ⟨k, hk⟩]
  exact Nat.find_min' _ hk

variable [Fintype A]

/-- **The closure lies in every closed superset.** Let $F$ be a finite set of functional
dependencies over a finite type $A$ of attributes, and let $X \subseteq C$ be finite sets of
attributes such that $Z \subseteq C$ for every dependency $Y \to Z$ of $F$ with $Y \subseteq C$.
Then the attribute closure $X^+$ of $X$ under $F$ is contained in $C$.

Source: derived here. -/
theorem attrClosure_subset_of_closed {F : Finset (FD A)} {X C : Finset A} (hX : X ⊆ C)
    (hC : ∀ g ∈ F, g.lhs ⊆ C → g.rhs ⊆ C) : attrClosure F X ⊆ C :=
  Derives.rhs_subset_of_closed hC (derives_attrClosure F X) hX

/-- **The closure is the intersection of the closed supersets.** Let $F$ be a finite set of
functional dependencies over a finite type $A$ of attributes and $X$ a finite set of attributes.
An attribute $a$ lies in the attribute closure $X^+$ of $X$ under $F$ if and only if $a \in C$ for
every finite set $C \supseteq X$ of attributes such that $Z \subseteq C$ for every dependency
$Y \to Z$ of $F$ with $Y \subseteq C$.

Source: derived here. -/
theorem mem_attrClosure_iff_forall_closed {F : Finset (FD A)} {X : Finset A} {a : A} :
    a ∈ attrClosure F X ↔
      ∀ C : Finset A, X ⊆ C → (∀ g ∈ F, g.lhs ⊆ C → g.rhs ⊆ C) → a ∈ C :=
  ⟨fun ha _ hX hC => attrClosure_subset_of_closed hX hC ha,
    fun h => h _ (subset_attrClosure F X) fun _ hg hl => rhs_subset_attrClosure hg hl⟩

/-- **Ranked attributes lie in the closure.** Let $F$ be a finite set of functional dependencies
over a finite type $A$ of attributes, $X$ a finite set of attributes, and $R$ a relation between
attributes and natural numbers, read "$a$ carries the rank $k$" for $R(a, k)$. Suppose that
whenever $R(a, k)$, some dependency $Y \to Z$ of $F$ has $a \in Z$ and every $b \in Y$ lies in $X$
or satisfies $R(b, k')$ for some $k' < k$. Then $R(a, k)$ implies that $a$ lies in the attribute
closure $X^+$ of $X$ under $F$.

Source: derived here. -/
theorem mem_attrClosure_of_ranked {F : Finset (FD A)} {X : Finset A} {R : A → ℕ → Prop}
    (hR : ∀ a k, R a k → ∃ g ∈ F, a ∈ g.rhs ∧ ∀ b ∈ g.lhs, b ∈ X ∨ ∃ k' < k, R b k')
    {a : A} {k : ℕ} (h : R a k) : a ∈ attrClosure F X := by
  induction k using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    obtain ⟨g, hg, ha, hl⟩ := hR a k h
    refine rhs_subset_attrClosure hg (fun b hb => ?_) ha
    rcases hl b hb with hbX | ⟨k', hk', hb'⟩
    · exact subset_attrClosure F X hbX
    · exact ih k' hk' hb'

/-- Every number of closure rounds from `X` gives a subset of the closure of `X`. -/
private theorem iterate_closureStep_subset (F : Finset (FD A)) (X : Finset A) :
    ∀ k, (closureStep F)^[k] X ⊆ attrClosure F X
  | 0 => subset_attrClosure F X
  | k + 1 => by
    intro a ha
    rw [Function.iterate_succ_apply'] at ha
    rcases mem_closureStep.mp ha with ha | ⟨g, hg, hl, ha⟩
    · exact iterate_closureStep_subset F X k ha
    · exact rhs_subset_attrClosure hg (hl.trans (iterate_closureStep_subset F X k)) ha

/-- Every attribute of the closure of `X` is in the result of at most `|A|` closure rounds. -/
private theorem exists_iterate_of_mem {F : Finset (FD A)} {X : Finset A} {a : A}
    (ha : a ∈ attrClosure F X) : ∃ k ≤ Fintype.card A, a ∈ (closureStep F)^[k] X := by
  obtain ⟨j, hj, he⟩ := exists_closureLoop_eq_iterate F (Fintype.card A) X
  refine ⟨j, hj, ?_⟩
  rw [← he]
  exact ha

/-- **Every closure has a ranking.** Let $F$ be a finite set of functional dependencies over a
finite type $A$ of attributes, $X$ a finite set of attributes and $X^+$ the attribute closure of $X$
under $F$. There is a map $r$ from attributes to natural numbers with $r(a) \le |A|$ for every
attribute $a$, and such that every $c \in X^+$ with $c \notin X$ lies in the right side $Z$ of some
dependency $Y \to Z$ of $F$ with $Y \subseteq X^+$ and $r(b) < r(c)$ for every $b \in Y$.

Source: derived here. -/
theorem exists_attrClosure_rank (F : Finset (FD A)) (X : Finset A) :
    ∃ r : A → ℕ, (∀ a, r a ≤ Fintype.card A) ∧
      ∀ a ∈ attrClosure F X, a ∉ X →
        ∃ g ∈ F, a ∈ g.rhs ∧ ∀ b ∈ g.lhs, b ∈ attrClosure F X ∧ r b < r a := by
  refine ⟨firstRound F X, fun a => ?_, fun a ha haX => ?_⟩
  · by_cases h : ∃ k, a ∈ (closureStep F)^[k] X
    · obtain ⟨j, hj, hmem⟩ := exists_iterate_of_mem (iterate_closureStep_subset F X h.choose
        h.choose_spec)
      exact (firstRound_le hmem).trans hj
    · simp [firstRound, h]
  · obtain ⟨j, -, hj⟩ := exists_iterate_of_mem ha
    obtain ⟨hmem, hmin⟩ := firstRound_spec ⟨j, hj⟩
    obtain ⟨k, hk⟩ : ∃ k, firstRound F X a = k + 1 := by
      rcases h0 : firstRound F X a with _ | k
      · rw [h0, Function.iterate_zero_apply] at hmem
        exact absurd hmem haX
      · exact ⟨k, rfl⟩
    rw [hk, Function.iterate_succ_apply'] at hmem
    rcases mem_closureStep.mp hmem with hin | ⟨g, hg, hl, hrhs⟩
    · exact absurd hin (hmin k (by omega))
    · refine ⟨g, hg, hrhs, fun b hb => ⟨iterate_closureStep_subset F X k (hl hb), ?_⟩⟩
      rw [hk]
      exact Nat.lt_succ_of_le (firstRound_le (hl hb))

end Cslib.Databases
