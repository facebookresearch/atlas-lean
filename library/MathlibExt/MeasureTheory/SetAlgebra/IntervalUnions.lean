/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Order.CountableSupClosed
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.UpperLower.Closure

/-!
# Finite and countable unions of intervals on the line

The complement of one interval is the union of a lower and an upper ray. Across finitely
many intervals distribute intersections to stay within finite unions. Countable unions have
a different obstruction: an interval missing every rational cannot contain two points.
-/

@[expose] public section

open Set MeasureTheory

namespace Real

/-- **Finite interval unions on the real line.**
A set $S\subseteq\mathbb R$ is a finite interval union when it is the union of a finite
family of real intervals. An interval is any order-connected set: with two points it contains
every point between them. Endpoints may be included or excluded, and rays, the whole line,
singletons, and the empty interval are allowed.

Source: the class is defined in Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, 2020
edition, Example 5.11 (not read; unverified). -/
abbrev IsFiniteIntervalUnion (S : Set ℝ) : Prop := S ∈ supClosure {s : Set ℝ | s.OrdConnected}

/-- **Countable interval unions on the real line.**
A set $S\subseteq\mathbb R$ is a countable interval union when it is the union of at most
countably many order-connected subsets of $\mathbb R$. The family may be empty, and the
intervals may be unbounded or have only one point.

Source: the class is defined in Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, 2020
edition, Example 5.12 (not read; unverified). -/
abbrev IsCountableIntervalUnion (S : Set ℝ) : Prop :=
  S ∈ countableSupClosure {s : Set ℝ | s.OrdConnected}

private lemma finite_witness {S : Set ℝ} : IsFiniteIntervalUnion S ↔
    ∃ F : Set (Set ℝ), F.Finite ∧ (∀ t ∈ F, t.OrdConnected) ∧ ⋃₀ F = S := by
  constructor
  · rintro ⟨F, hF, hI, he⟩
    exact ⟨(F : Set (Set ℝ)), F.finite_toSet, hI, by
      rw [← Finset.sup_id_set_eq_sUnion, ← Finset.sup'_eq_sup hF]; exact he⟩
  · rintro ⟨F, hf, hI, rfl⟩
    exact supClosed_supClosure.sSup_mem hf (subset_supClosure ordConnected_empty)
      (fun t ht ↦ subset_supClosure (hI t ht))

private lemma countable_witness {S : Set ℝ} : IsCountableIntervalUnion S ↔
    ∃ F : Set (Set ℝ), F.Countable ∧ (∀ t ∈ F, t.OrdConnected) ∧ ⋃₀ F = S := by
  constructor
  · intro h
    obtain ⟨F, hI, _, hc, hL⟩ := mem_countableSupClosure_iff.mp h
    exact ⟨F, hc, hI, (isLUB_sSup F).unique hL⟩
  · rintro ⟨F, hc, hI, rfl⟩
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simpa only [sUnion_empty] using
        (subset_countableSupClosure (s := {s : Set ℝ | s.OrdConnected}) ordConnected_empty)
    · exact mem_countableSupClosure_iff.mpr ⟨F, hI, hF, hc, isLUB_sSup F⟩

private lemma finite_of_interval {s : Set ℝ} (hs : s.OrdConnected) : IsFiniteIntervalUnion s :=
  subset_supClosure hs

private lemma union_finite {s t : Set ℝ} (hs : IsFiniteIntervalUnion s)
    (ht : IsFiniteIntervalUnion t) : IsFiniteIntervalUnion (s ∪ t) := supClosed_supClosure hs ht

private lemma inter_finite {s t : Set ℝ} (hs : IsFiniteIntervalUnion s)
    (ht : IsFiniteIntervalUnion t) : IsFiniteIntervalUnion (s ∩ t) := by
  obtain ⟨F, hF, hFi, rfl⟩ := finite_witness.mp hs
  obtain ⟨G, hG, hGi, rfl⟩ := finite_witness.mp ht
  let level (p : Set ℝ × Set ℝ) := p.1 ∩ p.2
  apply finite_witness.mpr
  refine ⟨level '' (F ×ˢ G), (hF.prod hG).image _, ?_, ?_⟩
  · rintro _ ⟨⟨A, B⟩, h, rfl⟩
    exact (hFi A h.1).inter (hGi B h.2)
  · rw [sUnion_image, sUnion_inter_sUnion]

private lemma compl_interval {I : Set ℝ} (hI : I.OrdConnected) : IsFiniteIntervalUnion Iᶜ := by
  rw [← hI.upperClosure_inter_lowerClosure, compl_inter]
  exact union_finite (finite_of_interval (upperClosure I).upper.compl.ordConnected)
    (finite_of_interval (lowerClosure I).lower.compl.ordConnected)

/-- **The complement of a finite interval union is a finite interval union.**
If $S\subseteq\mathbb R$ is a finite union of intervals, then $\mathbb R\setminus S$ is also
a finite union of intervals, allowing all endpoint conventions.

Source: posed as Example 5.11 (the verification is Exercise 5 in Section 5A) in Sheldon Axler,
*Measure, Integration & Real Analysis*, GTM 282, 2020 edition (not read; unverified). The proof is
derived here. -/
theorem IsFiniteIntervalUnion.compl {S : Set ℝ} (hS : IsFiniteIntervalUnion S) :
    IsFiniteIntervalUnion Sᶜ := by
  obtain ⟨F, hF, hI, rfl⟩ := finite_witness.mp hS
  clear hS
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using finite_of_interval (s := (univ : Set ℝ)) ordConnected_univ
  | @insert a s _ _ ih =>
    rw [sUnion_insert, compl_union]
    exact inter_finite (compl_interval (hI a (mem_insert _ _)))
      (ih (fun t ht ↦ hI t (mem_insert_of_mem _ ht)))

/-- **Finite unions of real intervals form an algebra of sets.**
The class of finite interval unions on $\mathbb R$ contains the empty set and is closed under
unions of two members and complements relative to $\mathbb R$. The intervals may have any
endpoint convention and need not be bounded.

Source: posed as Example 5.11 (the verification is Exercise 5 in Section 5A) in Sheldon Axler,
*Measure, Integration & Real Analysis*, GTM 282, 2020 edition (not read; unverified). The proof is
derived here. -/
theorem isSetAlgebra_finiteIntervalUnions : IsSetAlgebra {s : Set ℝ | IsFiniteIntervalUnion s} where
  empty_mem := finite_of_interval ordConnected_empty
  union_mem := fun _ _ hs ht ↦ union_finite hs ht
  compl_mem := fun _ hs ↦ IsFiniteIntervalUnion.compl hs

/-- **A sequence of countable interval unions has a countable interval union as its union.**
If each member $S_n$ of a sequence of subsets of $\mathbb R$ is a countable union of intervals,
then $\bigcup_n S_n$ is a countable union of intervals.

Source: posed as Example 5.12 in Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
2020 edition (not read; unverified). The proof is derived here. -/
theorem IsCountableIntervalUnion.iUnion {S : ℕ → Set ℝ} (h : ∀ n, IsCountableIntervalUnion (S n)) :
    IsCountableIntervalUnion (⋃ n, S n) :=
  countableSupClosed_countableSupClosure.iSup_mem h

/-- **Countable unions of real intervals need not be closed under complementation.**
Some countable interval union in $\mathbb R$ has a complement which is not a countable union
of intervals. Singletons are included among the permitted intervals.

Source: posed as Example 5.12 (the verification is Exercise 6 in Section 5A) in Sheldon Axler,
*Measure, Integration & Real Analysis*, GTM 282, 2020 edition (not read; unverified). The witness
built from the rationals and the proof are derived here. -/
theorem exists_countableIntervalUnion_not_compl :
    ∃ s : Set ℝ, IsCountableIntervalUnion s ∧ ¬IsCountableIntervalUnion sᶜ := by
  let Q := range ((↑) : ℚ → ℝ)
  have hQ : Q.Countable := countable_range _
  refine ⟨Q, countable_witness.mpr ⟨(fun x : ℝ ↦ {x}) '' Q, hQ.image _, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact ordConnected_singleton
  · rw [sUnion_image, biUnion_of_singleton]
  · intro h
    obtain ⟨F, hc, hI, hu⟩ := countable_witness.mp h
    have hsub (t : Set ℝ) (ht : t ∈ F) : t ⊆ Qᶜ := hu ▸ subset_sUnion_of_mem ht
    have hcount (t : Set ℝ) (ht : t ∈ F) : t.Countable := by
      apply Subsingleton.countable
      apply not_nontrivial_iff.mp
      intro h
      obtain ⟨a, ha, b, hb, hab⟩ := h.exists_lt
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hab
      exact hsub t ht ((hI t ht).out ha hb ⟨hq.le, hq'.le⟩) (mem_range_self q)
    have hcompl : Qᶜ.Countable := hu ▸ hc.sUnion hcount
    exact Cardinal.not_countable_real (by simpa using hQ.union hcompl)

/-- **Countable unions of real intervals do not form an algebra of sets.**
On the real line, the family of all countable interval unions fails the axioms for an algebra
of sets.

Source: posed as Example 5.12 in Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
2020 edition (not read; unverified). The witness built from the rationals and the proof are derived
here. -/
theorem not_isSetAlgebra_countableIntervalUnions :
    ¬IsSetAlgebra {s : Set ℝ | IsCountableIntervalUnion s} := by
  obtain ⟨s, hs, hc⟩ := exists_countableIntervalUnion_not_compl
  exact fun h ↦ hc (h.compl_mem hs)

end Real
