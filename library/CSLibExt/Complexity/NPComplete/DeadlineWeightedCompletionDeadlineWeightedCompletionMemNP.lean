/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DeadlineWeightedCompletionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# NP membership for weighted completion time with deadlines

This module proves `deadlineWeightedCompletion_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DeadlineWeightedCompletion

open BitstringEncoding SequencingToMinimizeWeightedTardiness
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

private abbrev Instance := SequencingToMinimizeWeightedTardinessInstance

-- The certificate `s` lists one start time per task, in the order of the instance. The third
-- clause makes every deadline positive, since the lengths are. Of any two listed tasks, one must
-- end no later than the other starts.
private abbrev Valid (i : Instance) (s : List ℕ) : Prop :=
  0 < i.2 ∧ s.length = i.1.length ∧
    (∀ p ∈ i.1.zip s, 0 < p.1.1 ∧ 0 < p.1.2.1 ∧ p.2 + p.1.1 ≤ p.1.2.2) ∧
    (i.1.zip s).Pairwise (fun p q => p.2 + p.1.1 ≤ q.2 ∨ q.2 + q.1.1 ≤ p.2) ∧
    ((i.1.zip s).map fun p => (p.2 + p.1.1) * p.1.2.1).sum ≤ i.2

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyValid : PolyRaw (fun z : Instance × List ℕ => decide (Valid z.1 z.2)) := by
  have hz : PolyRaw (fun z : Instance × List ℕ => z.1.1.zip z.2) :=
    (PolyRaw.pair (by fun_prop) (by fun_prop)).comp PolyRaw.zip
  have hp : PolyRaw (fun z : Instance × List ℕ => decide ((z.1.1.zip z.2).Pairwise
      fun p q => p.2 + p.1.1 ≤ q.2 ∨ q.2 + q.1.1 ≤ p.2)) := by
    refine (PolyRaw.listPairwise
      (R := fun _ p q => decide (p.2 + p.1.1 ≤ q.2) || decide (q.2 + q.1.1 ≤ p.2))
      hz (by fun_prop)).congr fun z => ?_
    simp only [Bool.or_eq_true, decide_eq_true_eq]
  simp only [Valid, Bool.decide_and, List.decide_forall_mem]
  fun_prop

private theorem valid_ofFn {i : Instance} {σ : Task i → ℕ} :
    Valid i (List.ofFn σ) ↔ WellFormed i ∧ IsOneProcessorSchedule (taskLength i) σ ∧
      (∀ t, σ t + taskLength i t ≤ deadline i t) ∧
      ∑ t, (σ t + taskLength i t) * weight i t ≤ i.2 := by
  have hz : i.1.zip (List.ofFn σ) = List.ofFn fun t => (i.1.get t, σ t) :=
    List.ext_getElem (by simp) (by simp)
  simp only [Valid, hz, List.length_ofFn, List.forall_mem_ofFn_iff, List.pairwise_ofFn,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply, true_and, WellFormed,
    List.forall_mem_iff_get, IsOneProcessorSchedule, taskLength, weight, deadline]
  constructor
  · rintro ⟨hK, h, hp, hsum⟩
    have hsep {t t' : Task i} (hne : t ≠ t') :
        σ t + (i.1.get t).1 ≤ σ t' ∨ σ t' + (i.1.get t').1 ≤ σ t :=
      hne.lt_or_gt.elim (fun hlt => hp hlt) (fun hlt => (hp hlt).symm)
    refine ⟨⟨fun t => ⟨(h t).1, (h t).2.1, by have := h t; omega⟩, hK⟩,
      ⟨fun t t' he => by_contra fun hne => ?_, fun t t' hlt => ?_⟩, fun t => (h t).2.2, hsum⟩
    · have := hsep hne
      have := h t
      have := h t'
      omega
    · have := hsep (t := t) (t' := t') (by rintro rfl; exact hlt.false)
      omega
  · rintro ⟨⟨hw, hK⟩, ⟨hinj, hs⟩, hd, hsum⟩
    refine ⟨hK, fun t => ⟨(hw t).1, (hw t).2.1, hd t⟩, fun t t' hlt => ?_, hsum⟩
    rcases lt_trichotomy (σ t) (σ t') with h | h | h
    · exact Or.inl (hs t' t h)
    · exact absurd (hinj h) hlt.ne
    · exact Or.inr (hs t t' h)

-- If every task ends by its deadline, the list of start times has an encoding no longer than that
-- of the instance.
private theorem length_starts_le {i : Instance} {σ : Task i → ℕ}
    (hd : ∀ t, σ t + taskLength i t ≤ deadline i t) :
    (bitEncode (List.ofFn σ)).length ≤ (bitEncode i).length := by
  have hlen {α : Type} [BitstringEncoding α] (f : Task i → α) :
      (bitEncode (List.ofFn f)).length = ∑ t, (2 * (bitEncode (f t)).length + 1) := by
    simp [PolyRaw.encode_list, List.length_flatten, List.map_ofFn, List.sum_ofFn,
      Function.comp_def]
  refine le_trans ?_ (PolyRaw.length_encode_fst_le i)
  conv_rhs => rw [← List.ofFn_get i.1]
  rw [hlen, hlen]
  refine Finset.sum_le_sum fun t _ => ?_
  have h₁ := PolyRaw.length_encode_nat_mono ((Nat.le_add_right _ _).trans (hd t))
  have h₂ := PolyRaw.length_encode_snd_le (i.1.get t)
  have h₃ := PolyRaw.length_encode_snd_le (i.1.get t).2
  unfold deadline at h₁
  omega

end Helpers

/-- **SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH DEADLINES belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem deadlineWeightedCompletion_mem_NP :
    deadlineWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DeadlineWeightedCompletionFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))) cn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))) dn)
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyValid (fun i s h => ?_)
    Polynomial.X ?_
  · cases hx : bitDecode (α := SequencingToMinimizeWeightedTardinessInstance) x <;>
      simp [deadlineWeightedCompletionDec, hx]
  · have h := of_decide_eq_true h
    obtain ⟨σ, rfl⟩ : ∃ σ : Task i → ℕ, List.ofFn σ = s :=
      ⟨fun t => s.get (t.cast h.2.1.symm), List.ext_getElem (by simp [h.2.1]) (by simp)⟩
    exact (valid_ofFn.mp h).imp_right fun h => ⟨σ, h⟩
  · rintro i ⟨hw, σ, h⟩
    exact ⟨List.ofFn σ, decide_eq_true (valid_ofFn.mpr ⟨hw, h⟩),
      by simpa using length_starts_le h.2.1⟩

end MetaMathlibExt.Complexity.NPComplete.DeadlineWeightedCompletion
