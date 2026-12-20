/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.KingmanSigned.BirkhoffPointwise
import Mathlib.Tactic.TFAE
import MathlibExt.Dynamics.Ergodic.ErgodicStructure

/-!
# Ergodicity tested by hits of events of positive measure

Let $T$ be a measurable map that preserves a probability measure $\mu$. Then $T$ is ergodic
exactly when, for every measurable set $A$ with $\mu(A) > 0$, almost every point enters $A$ at
some time $n \ge 1$, and also exactly when, for all measurable sets $A$ and $B$ of positive
measure, $\mu(T^{-n}A \cap B) > 0$ for some $n \ge 1$.

## Main results

* `MathlibExt.Dynamics.Ergodic.tfae_hits_of_measure_pos`: the equivalence of these three
  conditions, with ergodicity stated as the triviality of the measurable $T$-invariant sets.

## References

* [K. Dajani and S. Dirksin, *A Simple Introduction to Ergodic Theory* (Definition 1.6.1 and
  Theorem 1.6.1, (i), (iii) and (iv), p. 20; proof of (i) ⇒ (ii) ⇒ (iii) ⇒ (iv) ⇒ (i), p. 21)
  (not read; unverified)][dajani2008ergodic]
* [Y. Benoist and F. Paulin, *Systèmes dynamiques élémentaires* (§4.1 (definition of
  ergodicity), p. 27, and exercise E.4.15, p. 34) (not read; unverified)][benoist2010systemes]
-/

open MeasureTheory StatMech.BirkhoffAE

namespace MathlibExt.Dynamics.Ergodic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- **Ergodicity tested by hits of events of positive measure.** Let $(X, \mathcal{F}, \mu)$ be a
probability space and $T : X \to X$ a measurable map that preserves $\mu$, that is,
$\mu(T^{-1}A) = \mu(A)$ for every $A \in \mathcal{F}$. The following are equivalent.

1. $T$ is ergodic: every $A \in \mathcal{F}$ that is invariant under $T$, that is, with
   $x \in A \iff T x \in A$ for every $x \in X$ (equivalently $T^{-1}A = A$), has $\mu(A) = 0$ or
   $\mu(A) = 1$.
2. For every $A \in \mathcal{F}$ with $\mu(A) > 0$, the set $\bigcup_{n \ge 1} T^{-n}A$ of points
   that enter $A$ at some time $n \ge 1$ has measure $1$.
3. For all $A, B \in \mathcal{F}$ with $\mu(A) > 0$ and $\mu(B) > 0$, there is an integer
   $n \ge 1$ with $\mu(T^{-n}A \cap B) > 0$.

Here $T^{-n}A$ is the preimage of $A$ under the $n$-th iterate of $T$.

Source: derived here from the
[Ergodicity tested by hits of events of positive measure](https://github.com/facebookresearch/atlas-lean/blob/752a224cc55daeddb66c167848234ef07451401f/graph/roadmap/Dynamics/ergodic-theory/ergodic-theorems-and-averages/orbit-averages-in-discrete-and-continuous-time/visit-frequency-tests-of-ergodicity/ergodicity-and-hits-of-positive-measure-events.md)
page, which credits [K. Dajani and S. Dirksin, *A Simple Introduction to Ergodic Theory*
(Definition 1.6.1 and Theorem 1.6.1, (i), (iii) and (iv), p. 20; proof of
(i) ⇒ (ii) ⇒ (iii) ⇒ (iv) ⇒ (i), p. 21)][dajani2008ergodic] and [Y. Benoist and F. Paulin,
*Systèmes dynamiques élémentaires* (§4.1 (definition of ergodicity), p. 27, and exercise
E.4.15, p. 34)][benoist2010systemes] (not read; unverified). -/
public theorem tfae_hits_of_measure_pos [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) :
    List.TFAE [
      ∀ A : Set α, MeasurableSet A → IsInvariantSet T A → μ A = 0 ∨ μ A = 1,
      ∀ A : Set α, MeasurableSet A → 0 < μ A → μ (⋃ n ≥ 1, T^[n] ⁻¹' A) = 1,
      ∀ A B : Set α, MeasurableSet A → MeasurableSet B → 0 < μ A → 0 < μ B →
        ∃ n ≥ 1, 0 < μ (T^[n] ⁻¹' A ∩ B)] := by
  tfae_have 1 → 2 := by
    intro h A hA hpos
    -- Under `1`, `T` is ergodic in the sense of Mathlib's `Ergodic`.
    have hE : Ergodic T μ :=
      StatMech.ErgodicStructure.ergodic_iff_invariantsTrivial.2 ⟨hT, fun S hS => by
        obtain ⟨hSm, hST⟩ := MeasurableSpace.measurableSet_invariants.1 hS
        exact h S hSm (isInvariantSet_iff_preimage_eq.2 hST)⟩
    set B : Set α := ⋃ n ≥ 1, T^[n] ⁻¹' A with hB
    have hBm : MeasurableSet B :=
      MeasurableSet.biUnion (Set.to_countable _) fun n _ => (hT.measurable.iterate n) hA
    -- `T⁻¹ B` is the union over `n ≥ 2`, so it lies in `B`, and Mathlib's ergodicity makes `B`
    -- null or conull.
    have hsub : T ⁻¹' B ⊆ B := by
      intro x hx
      simp only [hB, Set.mem_preimage, Set.mem_iUnion] at hx ⊢
      obtain ⟨n, hn, hxn⟩ := hx
      exact ⟨n + 1, by omega, by rwa [Function.iterate_succ_apply]⟩
    have hAB : T ⁻¹' A ⊆ B := by
      intro x hx
      simp only [hB, Set.mem_iUnion]
      exact ⟨1, le_rfl, by simpa using hx⟩
    rcases hE.ae_empty_or_univ_of_preimage_ae_le hBm.nullMeasurableSet
      (Filter.Eventually.of_forall hsub) with h0 | h1
    · -- `B` is not null, since it contains `T⁻¹ A`, of measure `μ(A) > 0`.
      exfalso
      have hB0 : μ B = 0 := by rw [measure_congr h0, measure_empty]
      have hle : μ (T ⁻¹' A) ≤ μ B := measure_mono hAB
      rw [hT.measure_preimage hA.nullMeasurableSet, hB0] at hle
      exact (lt_of_lt_of_le hpos hle).ne' rfl
    · rw [measure_congr h1, measure_univ]
  tfae_have 2 → 3 := by
    intro h A B hA hB hApos hBpos
    by_contra hcon
    push Not at hcon
    -- Otherwise `B` meets the conull union of the `T^{-n} A` only in a null set.
    have hnull : μ (⋃ n ≥ 1, T^[n] ⁻¹' A ∩ B) = 0 :=
      measure_iUnion_null fun n => measure_iUnion_null fun hn => le_antisymm (hcon n hn) bot_le
    have hUm : MeasurableSet (⋃ n ≥ 1, T^[n] ⁻¹' A) :=
      MeasurableSet.biUnion (Set.to_countable _) fun n _ => (hT.measurable.iterate n) hA
    have hcompl : μ (⋃ n ≥ 1, T^[n] ⁻¹' A)ᶜ = 0 := by
      rw [measure_compl hUm (measure_ne_top _ _), h A hA hApos, measure_univ, tsub_self]
    have hle : μ B ≤ μ (⋃ n ≥ 1, T^[n] ⁻¹' A ∩ B) + μ (⋃ n ≥ 1, T^[n] ⁻¹' A)ᶜ := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro x hx
      by_cases hxU : x ∈ ⋃ n ≥ 1, T^[n] ⁻¹' A
      · left
        simp only [Set.mem_iUnion] at hxU ⊢
        obtain ⟨n, hn, hxn⟩ := hxU
        exact ⟨n, hn, hxn, hx⟩
      · exact Or.inr hxU
    rw [hnull, hcompl, add_zero] at hle
    exact (lt_of_lt_of_le hBpos hle).ne' rfl
  tfae_have 3 → 1 := by
    intro h A hA hinv
    by_contra hcon
    push Not at hcon
    -- An invariant set of measure strictly between `0` and `1` never meets its complement under
    -- an iterate.
    have hApos : 0 < μ A := pos_iff_ne_zero.2 hcon.1
    have hcpos : 0 < μ Aᶜ := by
      rw [measure_compl hA (measure_ne_top _ _), measure_univ]
      exact tsub_pos_of_lt (lt_of_le_of_ne prob_le_one hcon.2)
    obtain ⟨n, -, hn⟩ := h A Aᶜ hA hA.compl hApos hcpos
    have hpre : T^[n] ⁻¹' A = A := Set.ext fun x => (hinv.iterate n x).symm
    rw [hpre, Set.inter_compl_self, measure_empty] at hn
    exact lt_irrefl _ hn
  tfae_finish

end MathlibExt.Dynamics.Ergodic
