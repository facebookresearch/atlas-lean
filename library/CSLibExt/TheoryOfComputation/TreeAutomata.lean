/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.TreeAutomata

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.List.Infix
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Set
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Muller, Rabin and Streett tree automata recognize the same sets

## Main results

`Cslib.TreeAutomataWanted.muller_rabin_streett_tree_wanted` states the language equivalences
and the equivalence of the chain and least recurring index conditions. The language
equivalences use a finite monitor that records visitation rounds for every state subset.

## References

W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut für Informatik und
Praktische Mathematik, Universität Kiel, May 1996 (preprint of the chapter in G. Rozenberg
and A. Salomaa (eds.), Handbook of Formal Languages, vol. 3, Springer, 1997; numbering of
the preprint): Section 2.1 (infinite trees), Definition 6.1 (Muller tree automata),
Definition 6.4 (Rabin chain or parity tree automata) and the remarks after Definition 6.1.
-/

@[expose] public section

namespace Cslib.TreeAutomataWanted

open Cslib.Logic.S2S Cslib.Logic.TreeAutomata

private def rabinMuller (Q A : Type*) [Finite Q] [Finite A]
    (R : RabinTreeAutomaton Q A) : MullerTreeAutomaton Q A where
  initial := R.initial
  trans := R.trans
  accept := {X | ∃ p ∈ R.accept, (X ∩ p.1).Nonempty ∧ X ∩ p.2 = ∅}

private theorem rabinMuller_language (Q A : Type*) [Finite Q] [Finite A]
    (R : RabinTreeAutomaton Q A) : (rabinMuller Q A R).language = R.language := rfl

private def streettMuller (Q A : Type*) [Finite Q] [Finite A]
    (S : StreettTreeAutomaton Q A) : MullerTreeAutomaton Q A where
  initial := S.initial
  trans := S.trans
  accept := {X | ∀ p ∈ S.accept, (X ∩ p.1).Nonempty → (X ∩ p.2).Nonempty}

private theorem streettMuller_language (Q A : Type*) [Finite Q] [Finite A]
    (S : StreettTreeAutomaton Q A) : (streettMuller Q A S).language = S.language := rfl

private theorem inf_relabel (Q Q' : Type*) (e : Q ≃ Q') (ρ : Node → Q)
    (π : Cslib.ωSequence Bool) :
    e.symm '' infOnPath (e ∘ ρ) π = infOnPath ρ π := by
  ext q
  constructor
  · rintro ⟨s, hs, rfl⟩
    change (∃ᶠ n in Filter.atTop, e (ρ (π.take n)) = s) at hs
    change ∃ᶠ n in Filter.atTop, ρ (π.take n) = e.symm s
    exact hs.mono fun n hn => by simpa using congrArg e.symm hn
  · intro hq
    refine ⟨e q, ?_, e.symm_apply_apply q⟩
    change (∃ᶠ n in Filter.atTop, ρ (π.take n) = q) at hq
    change ∃ᶠ n in Filter.atTop, e (ρ (π.take n)) = e q
    exact hq.mono fun n hn => congrArg e hn

private def reindexMuller (Q Q' A : Type*) [Finite Q] [Finite Q'] [Finite A]
    (e : Q ≃ Q') (M : MullerTreeAutomaton Q A) : MullerTreeAutomaton Q' A where
  initial := e M.initial
  trans := {p | (e.symm p.1, p.2.1, e.symm p.2.2.1, e.symm p.2.2.2) ∈ M.trans}
  accept := {X | e.symm '' X ∈ M.accept}

private theorem reindexMuller_language (Q Q' A : Type*) [Finite Q] [Finite Q'] [Finite A]
    (e : Q ≃ Q') (M : MullerTreeAutomaton Q A) :
    (reindexMuller Q Q' A e M).language = M.language := by
  ext t
  constructor
  · rintro ⟨σ, hrun, hsuccess⟩
    refine ⟨e.symm ∘ σ, ?_, ?_⟩
    · refine ⟨?_, hrun.2⟩
      have hi : σ [] = e M.initial := hrun.1
      simpa using congrArg e.symm hi
    · intro π
      have hs := hsuccess π
      change e.symm '' infOnPath σ π ∈ M.accept at hs
      have h := inf_relabel Q' Q e.symm σ π
      have himage : e.symm '' infOnPath σ π = infOnPath (e.symm ∘ σ) π := by
        rw [← h, Set.image_image]
        simp only [Equiv.symm_symm, Equiv.symm_apply_apply,
          Set.image_id']
      simpa only [himage] using hs
  · rintro ⟨ρ, hrun, hsuccess⟩
    refine ⟨e ∘ ρ, ?_, ?_⟩
    · constructor
      · exact congrArg e hrun.1
      · intro w
        simpa only [reindexMuller, Function.comp_apply, Equiv.symm_apply_apply,
          Set.mem_ofPred_eq] using hrun.2 w
    · intro π
      change e.symm '' infOnPath (e ∘ ρ) π ∈ M.accept
      simpa only [inf_relabel Q Q' e ρ π] using hsuccess π

private theorem recognizable_muller (Q A : Type*) [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) : IsRecognizable M.language := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  refine ⟨ULift (Fin n), inferInstance, reindexMuller Q _ A
    (e.trans Equiv.ulift.symm) M, ?_⟩
  exact reindexMuller_language Q _ A _ M

open Filter Set

private noncomputable def roundStep (Q : Type*) (S U : Set Q) (x : Q) : Set Q :=
  (if U = S then ∅ else U) ∪ ({x} ∩ S)

private theorem roundStep_contains (Q : Type*) (S U : Set Q) (q : Q) (hq : q ∈ S) :
    q ∈ roundStep Q S U q := by
  classical
  simp [roundStep, hq]

private theorem roundStep_absent (Q : Type*) (S U : Set Q) (x q : Q)
    (hu : q ∉ U) (hx : x ≠ q) : q ∉ roundStep Q S U x := by
  classical
  simp only [roundStep, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
  rintro (h | ⟨h, _⟩)
  · split at h <;> simp_all
  · exact hx h.symm

private theorem rounds_iff (Q : Type*) [Finite Q] (S : Set Q) (x : ℕ → Q)
    (a : ℕ → Set Q) (ha : ∀ n, a n ⊆ S)
    (hstep : ∀ n, a (n + 1) = roundStep Q S (a n) (x (n + 1))) :
    (∃ᶠ n in atTop, a n = S) ↔ ∀ q ∈ S, ∃ᶠ n in atTop, x n = q := by
  classical
  constructor
  · intro hr q hq
    by_contra hf
    obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp hf)
    obtain ⟨m, hmN, hm⟩ := frequently_atTop.mp hr N
    have habsent : ∀ n, m + 1 ≤ n → q ∉ a n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        rw [hstep m]
        simp [roundStep, hm, Ne.symm (hN (m + 1) (by omega))]
      | succ n hn ih =>
        rw [hstep n]
        exact roundStep_absent Q S (a n) (x (n + 1)) q ih (hN (n + 1) (by omega))
    obtain ⟨n, hn, hfull⟩ := frequently_atTop.mp hr (m + 1)
    exact habsent n hn (hfull.symm ▸ hq)
  · intro hx
    by_contra hr
    obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp hr)
    have hmem : ∀ q ∈ S, ∀ᶠ n in atTop, q ∈ a n := by
      intro q hq
      obtain ⟨m, hmN, hm⟩ := frequently_atTop.mp (hx q hq) (N + 1)
      apply eventually_atTop.mpr
      refine ⟨m, ?_⟩
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have hmpos : m - 1 + 1 = m := by omega
        have hstepm : a m = roundStep Q S (a (m - 1)) (x m) := by
          simpa only [hmpos] using hstep (m - 1)
        rw [hstepm, hm]
        exact roundStep_contains Q S (a (m - 1)) q hq
      | succ n hn ih =>
        rw [hstep n, roundStep, ite_eq_right (hN n (by omega))]
        exact Or.inl ih
    have hS : S.Finite := Set.toFinite S
    have hfull : ∀ᶠ n in atTop, a n = S :=
      (hS.eventually_all.mpr hmem).mono fun n hn =>
        Set.Subset.antisymm (ha n) hn
    obtain ⟨n, hn, hnot⟩ := (hfull.and (not_frequently.mp hr)).exists
    exact hnot hn

private abbrev Memory (Q : Type*) := (S : Set Q) → {U : Set Q // U ⊆ S}

private def memoryZero (Q : Type*) : Memory Q := fun S => ⟨∅, Set.empty_subset S⟩

private noncomputable def memoryStep (Q : Type*) (m : Memory Q) (q : Q) : Memory Q :=
  fun S => ⟨roundStep Q S (m S).val q, by
    classical
    apply Set.union_subset
    · split
      · exact Set.empty_subset S
      · exact (m S).property
    · exact Set.inter_subset_right⟩

private noncomputable def augmented (Q : Type*) (ρ : Node → Q) (w : Node) : Q × Memory Q :=
  (ρ w, w.inits.foldl (fun m u => memoryStep Q m (ρ u)) (memoryZero Q))

private theorem augmented_child (Q : Type*) (ρ : Node → Q) (w : Node) (b : Bool) :
    (augmented Q ρ (w ++ [b])).2 =
      memoryStep Q (augmented Q ρ w).2 (ρ (w ++ [b])) := by
  simp [augmented, List.inits_append, List.inits, List.foldl_append]

private def fullRound (Q : Type*) (S : Set Q) : Set (Q × Memory Q) :=
  {z | (z.2 S).val = S}

private def outsideRound (Q : Type*) (S : Set Q) : Set (Q × Memory Q) := {z | z.1 ∉ S}

private theorem path_hits (Q : Type*) [Finite Q] (ρ : Node → Q)
    (π : Cslib.ωSequence Bool) (U : Set Q) :
    (infOnPath ρ π ∩ U).Nonempty ↔ ∃ᶠ n in atTop, ρ (π.take n) ∈ U := by
  refine Iff.trans ?_ (Cslib.ωSequence.frequently_in_finite_type
    (xs := ((fun n => ρ (π.take n)) : Cslib.ωSequence Q)) (s := U)).symm
  constructor
  · rintro ⟨q, hq, hu⟩
    exact ⟨q, hu, hq⟩
  · rintro ⟨q, hu, hq⟩
    exact ⟨q, hq, hu⟩

private theorem path_avoids (Q : Type*) [Finite Q] (ρ : Node → Q)
    (π : Cslib.ωSequence Bool) (U : Set Q) :
    infOnPath ρ π ∩ U = ∅ ↔ ∀ᶠ n in atTop, ρ (π.take n) ∉ U := by
  rw [← Set.not_nonempty_iff_eq_empty, path_hits, not_frequently]

private theorem monitor_exact (Q : Type*) [Finite Q] (σ : Node → Q × Memory Q)
    (hstep : ∀ w b, (σ (w ++ [b])).2 = memoryStep Q (σ w).2 (σ (w ++ [b])).1)
    (π : Cslib.ωSequence Bool) (S : Set Q) :
    ((infOnPath σ π ∩ fullRound Q S).Nonempty ∧
      infOnPath σ π ∩ outsideRound Q S = ∅) ↔
        infOnPath (Prod.fst ∘ σ) π = S := by
  have hround : (infOnPath σ π ∩ fullRound Q S).Nonempty ↔
      S ⊆ infOnPath (Prod.fst ∘ σ) π := by
    rw [path_hits]
    change (∃ᶠ n in atTop, ((σ (π.take n)).2 S).val = S) ↔ _
    apply (rounds_iff Q S (fun n => (σ (π.take n)).1)
      (fun n => ((σ (π.take n)).2 S).val) (fun n => ((σ (π.take n)).2 S).property) ?_).trans
    · rfl
    · intro n
      rw [Cslib.ωSequence.take_succ', hstep]
      rfl
  have hout : infOnPath σ π ∩ outsideRound Q S = ∅ ↔
      infOnPath (Prod.fst ∘ σ) π ⊆ S := by
    rw [path_avoids]
    change (∀ᶠ n in atTop, ¬(σ (π.take n)).1 ∉ S) ↔ _
    simp only [not_not]
    have h : infOnPath (Prod.fst ∘ σ) π ∩ Sᶜ = ∅ ↔
        ∀ᶠ n in atTop, (σ (π.take n)).1 ∈ S := by
      simpa only [Function.comp_apply, Set.mem_compl_iff, not_not] using
        path_avoids Q (Prod.fst ∘ σ) π Sᶜ
    exact h.symm.trans Set.sdiff_eq_empty
  rw [hround, hout]
  exact ⟨fun h => Set.Subset.antisymm h.2 h.1, fun h => ⟨h.symm.le, h.le⟩⟩

private def monitoredTrans (Q A : Type*) [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) : Set ((Q × Memory Q) × A × (Q × Memory Q) ×
      (Q × Memory Q)) :=
  {p | (p.1.1, p.2.1, p.2.2.1.1, p.2.2.2.1) ∈ M.trans ∧
    p.2.2.1.2 = memoryStep Q p.1.2 p.2.2.1.1 ∧
    p.2.2.2.2 = memoryStep Q p.1.2 p.2.2.2.1}

private noncomputable def monitoredInitial (Q A : Type*) [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) : Q × Memory Q :=
  (M.initial, memoryStep Q (memoryZero Q) M.initial)

private noncomputable def monitorRabin (Q A : Type*) [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) : RabinTreeAutomaton (Q × Memory Q) A where
  initial := monitoredInitial Q A M
  trans := monitoredTrans Q A M
  accept := {p | ∃ S ∈ M.accept, p = (fullRound Q S, outsideRound Q S)}

private noncomputable def monitorStreett (Q A : Type*) [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) : StreettTreeAutomaton (Q × Memory Q) A where
  initial := monitoredInitial Q A M
  trans := monitoredTrans Q A M
  accept := {p | ∃ S ∉ M.accept, p = (fullRound Q S, outsideRound Q S)}

private theorem monitored_step (Q A : Type*) [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) (t : Tree A) (σ : Node → Q × Memory Q)
    (hr : ∀ w, (σ w, t w, σ (w ++ [false]), σ (w ++ [true])) ∈
      monitoredTrans Q A M) :
    ∀ w b, (σ (w ++ [b])).2 = memoryStep Q (σ w).2 (σ (w ++ [b])).1 := by
  intro w b
  cases b
  · exact (hr w).2.1
  · exact (hr w).2.2

private theorem monitor_rabin_success (Q A : Type*) [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) (σ : Node → Q × Memory Q)
    (hstep : ∀ w b, (σ (w ++ [b])).2 = memoryStep Q (σ w).2 (σ (w ++ [b])).1) :
    (monitorRabin Q A M).IsSuccessful σ ↔ M.IsSuccessful (Prod.fst ∘ σ) := by
  constructor
  · intro h π
    obtain ⟨p, ⟨S, hS, rfl⟩, hh⟩ := h π
    have heq := (monitor_exact Q σ hstep π S).mp hh
    simpa only [heq] using hS
  · intro h π
    let S := infOnPath (Prod.fst ∘ σ) π
    exact ⟨(fullRound Q S, outsideRound Q S), ⟨S, h π, rfl⟩,
      (monitor_exact Q σ hstep π S).mpr rfl⟩

private theorem monitor_streett_success (Q A : Type*) [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) (σ : Node → Q × Memory Q)
    (hstep : ∀ w b, (σ (w ++ [b])).2 = memoryStep Q (σ w).2 (σ (w ++ [b])).1) :
    (monitorStreett Q A M).IsSuccessful σ ↔ M.IsSuccessful (Prod.fst ∘ σ) := by
  classical
  constructor
  · intro h π
    by_contra hn
    let S := infOnPath (Prod.fst ∘ σ) π
    obtain ⟨hh, he⟩ := (monitor_exact Q σ hstep π S).mpr rfl
    have hout := h π (fullRound Q S, outsideRound Q S) ⟨S, hn, rfl⟩ hh
    simp only [he, Set.not_nonempty_empty] at hout
  · intro h π p hp hh
    obtain ⟨S, hn, rfl⟩ := hp
    by_contra hout
    have he := Set.not_nonempty_iff_eq_empty.mp hout
    have heq := (monitor_exact Q σ hstep π S).mp ⟨hh, he⟩
    exact hn (heq ▸ h π)

private theorem augmented_initial (Q A : Type*) [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) (ρ : Node → Q) (hρ : ρ [] = M.initial) :
    augmented Q ρ [] = monitoredInitial Q A M := by
  simp [augmented, List.inits, monitoredInitial, hρ]

private theorem augmented_trans (Q A : Type*) [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) (t : Tree A) (ρ : Node → Q) (hr : M.IsRun t ρ) :
    ∀ w, (augmented Q ρ w, t w, augmented Q ρ (w ++ [false]),
      augmented Q ρ (w ++ [true])) ∈ monitoredTrans Q A M := by
  intro w
  exact ⟨hr.2 w, augmented_child Q ρ w false, augmented_child Q ρ w true⟩

private theorem monitorRabin_language (Q A : Type*) [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) : (monitorRabin Q A M).language = M.language := by
  ext t
  constructor
  · rintro ⟨σ, hr, hs⟩
    refine ⟨Prod.fst ∘ σ, ⟨congrArg Prod.fst hr.1, fun w => (hr.2 w).1⟩, ?_⟩
    exact (monitor_rabin_success Q A M σ (monitored_step Q A M t σ hr.2)).mp hs
  · rintro ⟨ρ, hr, hs⟩
    refine ⟨augmented Q ρ, ⟨augmented_initial Q A M ρ hr.1,
      augmented_trans Q A M t ρ hr⟩, ?_⟩
    exact (monitor_rabin_success Q A M (augmented Q ρ) (augmented_child Q ρ)).mpr hs

private theorem monitorStreett_language (Q A : Type*) [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) : (monitorStreett Q A M).language = M.language := by
  ext t
  constructor
  · rintro ⟨σ, hr, hs⟩
    refine ⟨Prod.fst ∘ σ, ⟨congrArg Prod.fst hr.1, fun w => (hr.2 w).1⟩, ?_⟩
    exact (monitor_streett_success Q A M σ (monitored_step Q A M t σ hr.2)).mp hs
  · rintro ⟨ρ, hr, hs⟩
    refine ⟨augmented Q ρ, ⟨augmented_initial Q A M ρ hr.1,
      augmented_trans Q A M t ρ hr⟩, ?_⟩
    exact (monitor_streett_success Q A M (augmented Q ρ) (augmented_child Q ρ)).mpr hs

universe w

private theorem muller_rabin (Q A : Type*) [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) :
    ∃ (Q' : Type w) (_ : Finite Q') (R : RabinTreeAutomaton Q' A),
      R.language = M.language := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let Q' := ULift.{w} (Fin n)
  refine ⟨Q' × Memory Q', inferInstance,
    monitorRabin Q' A (reindexMuller Q Q' A (e.trans Equiv.ulift.symm) M), ?_⟩
  exact (monitorRabin_language _ A _).trans (reindexMuller_language Q _ A _ M)

private theorem muller_streett (Q A : Type*) [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) :
    ∃ (Q' : Type w) (_ : Finite Q') (S : StreettTreeAutomaton Q' A),
      S.language = M.language := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let Q' := ULift.{w} (Fin n)
  refine ⟨Q' × Memory Q', inferInstance,
    monitorStreett Q' A (reindexMuller Q Q' A (e.trans Equiv.ulift.symm) M), ?_⟩
  exact (monitorStreett_language _ A _).trans (reindexMuller_language Q _ A _ M)

private theorem chain_f_mono (Q A : Type*) [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (i k : ℕ) (hi : i < P.n) (hk : k < P.n)
    (hik : i ≤ k) : P.F ⟨i, hi⟩ ⊆ P.F ⟨k, hk⟩ := by
  induction k with
  | zero =>
    have h : i = 0 := by omega
    subst i
    exact Set.Subset.rfl
  | succ k ih =>
    by_cases h : i = k + 1
    · subst i
      exact Set.Subset.rfl
    · exact (ih (by omega) (by omega)).trans
        ((P.chainFE k hk).le.trans (P.chainEF ⟨k + 1, hk⟩).le)

private theorem chain_f_e (Q A : Type*) [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (i k : ℕ) (hi : i < P.n) (hk : k < P.n)
    (hik : i < k) : P.F ⟨i, hi⟩ ⊆ P.E ⟨k, hk⟩ := by
  have hprev : k - 1 + 1 = k := by omega
  have h := (chain_f_mono Q A P i (k - 1) hi (by omega) (by omega)).trans
    (P.chainFE (k - 1) (by omega)).le
  simpa only [hprev] using h

private theorem chain_e_mono (Q A : Type*) [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (i k : ℕ) (hi : i < P.n) (hk : k < P.n)
    (hik : i ≤ k) : P.E ⟨i, hi⟩ ⊆ P.E ⟨k, hk⟩ := by
  by_cases h : i = k
  · subst i
    exact Set.Subset.rfl
  · exact (P.chainEF ⟨i, hi⟩).le.trans (chain_f_e Q A P i k hi hk (by omega))

private theorem cell_even (Q A : Type*) [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (k : ℕ) (hk : k < P.n) :
    P.parityCell (2 * (k + 1)) = P.F ⟨k, hk⟩ \ P.E ⟨k, hk⟩ := by
  have h0 : 2 * (k + 1) ≠ 0 := by omega
  have hn : 2 * (k + 1) ≠ 2 * P.n + 1 := by omega
  simp [ParityTreeAutomaton.parityCell, h0, hn, hk]

private theorem cell_odd (Q A : Type*) [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (k : ℕ) (hk : k < P.n) :
    P.parityCell (2 * k + 1) =
      P.E ⟨k, hk⟩ \ (if _h : k = 0 then ∅ else P.F ⟨k - 1, by omega⟩) := by
  have hn : 2 * k ≠ 2 * P.n := by omega
  simp [ParityTreeAutomaton.parityCell, hn, hk]

private theorem lower_cell_subset (Q A : Type*) [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (k j : ℕ) (hk : k < P.n)
    (hj : j < 2 * (k + 1)) : P.parityCell j ⊆ P.E ⟨k, hk⟩ := by
  by_cases h0 : j = 0
  · simp [ParityTreeAutomaton.parityCell, h0]
  have hn : j ≠ 2 * P.n + 1 := by omega
  by_cases hm : j % 2 = 1
  · have hi : (j - 1) / 2 < P.n := by omega
    have hik : (j - 1) / 2 ≤ k := by omega
    simp only [ParityTreeAutomaton.parityCell, h0, hn, hm, ite_false, ite_true, hi]
    exact Set.sdiff_subset.trans (chain_e_mono Q A P _ _ hi hk hik)
  · have hi : j / 2 - 1 < P.n := by omega
    have hik : j / 2 - 1 < k := by omega
    simp only [ParityTreeAutomaton.parityCell, h0, hn, hm, ite_false, hi]
    exact Set.sdiff_subset.trans (chain_f_e Q A P _ _ hi hk hik)

private theorem e_covered (Q A : Type*) [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (k : ℕ) (hk : k < P.n) (q : Q)
    (hq : q ∈ P.E ⟨k, hk⟩) : ∃ j < 2 * (k + 1), q ∈ P.parityCell j := by
  classical
  induction k with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    simpa [cell_odd Q A P 0 hk] using hq
  | succ k ih =>
    have hk' : k < P.n := by omega
    by_cases hf : q ∈ P.F ⟨k, hk'⟩
    · by_cases he : q ∈ P.E ⟨k, hk'⟩
      · obtain ⟨j, hj, hmem⟩ := ih hk' he
        exact ⟨j, by omega, hmem⟩
      · exact ⟨2 * (k + 1), by omega, by rw [cell_even Q A P k hk']; exact ⟨hf, he⟩⟩
    · refine ⟨2 * (k + 1) + 1, by omega, ?_⟩
      rw [cell_odd Q A P (k + 1) hk]
      simpa using And.intro hq hf

private theorem set_chain_index (Q A : Type*) [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (X : Set Q) :
    (∃ k : Fin P.n, X ∩ P.E k = ∅ ∧ (X ∩ P.F k).Nonempty) ↔
      ∃ i : ℕ, (X ∩ P.parityCell (2 * i)).Nonempty ∧
        ∀ j : ℕ, j < 2 * i → X ∩ P.parityCell j = ∅ := by
  classical
  constructor
  · rintro ⟨k, he, hf⟩
    refine ⟨k.val + 1, ?_, ?_⟩
    · obtain ⟨q, hx, hq⟩ := hf
      refine ⟨q, hx, ?_⟩
      rw [cell_even Q A P k.val k.isLt]
      refine ⟨hq, ?_⟩
      intro hqe
      have : q ∈ X ∩ P.E k := ⟨hx, hqe⟩
      simp only [he, Set.mem_empty_iff_false] at this
    · intro j hj
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro q ⟨hx, hq⟩
      have : q ∈ X ∩ P.E k := ⟨hx, lower_cell_subset Q A P k.val j k.isLt hj hq⟩
      simp only [he, Set.mem_empty_iff_false] at this
  · rintro ⟨i, ⟨q, hx, hq⟩, hmin⟩
    have hi0 : i ≠ 0 := by
      intro hi
      simp [hi, ParityTreeAutomaton.parityCell] at hq
    have hn : i - 1 < P.n := by
      by_contra h
      have h0 : 2 * i ≠ 0 := by omega
      have hout : 2 * i ≠ 2 * P.n + 1 := by omega
      simp [ParityTreeAutomaton.parityCell, h0, hout, h] at hq
    have heven : 2 * (i - 1 + 1) = 2 * i := by omega
    have hqf : q ∈ P.F ⟨i - 1, hn⟩ := by
      rw [← heven, cell_even Q A P (i - 1) hn] at hq
      exact hq.1
    refine ⟨⟨i - 1, hn⟩, ?_, ⟨q, hx, hqf⟩⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro s ⟨hsx, hse⟩
    obtain ⟨j, hj, hsj⟩ := e_covered Q A P (i - 1) hn s hse
    have : s ∈ X ∩ P.parityCell j := ⟨hsx, hsj⟩
    simp only [hmin j (by omega), Set.mem_empty_iff_false] at this

/-- **Muller, Rabin and Streett tree automata recognize the same sets.** For every finite alphabet
`A`, a set of infinite binary trees over `A` is the language of a Muller tree automaton if and
only if it is the language of a Rabin tree automaton, and if and only if it is the language of a
Streett tree automaton. Moreover, for every parity (Rabin chain) tree automaton, a run is
successful by the chain condition if and only if, on every path, the least index of a state
occurring infinitely often is even.

Source: W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut
für Informatik und Praktische Mathematik, Universität Kiel, May 1996 (preprint
of the chapter in G. Rozenberg and A. Salomaa (eds.), Handbook of Formal
Languages, vol. 3, Springer, 1997; numbering of the preprint): Section 2.1
(infinite trees), Definition 6.1 (Muller tree automata), Definition 6.4 (Rabin
chain or parity tree automata) and the remarks after Definition 6.1. -/
public theorem muller_rabin_streett_tree_wanted :
    (∀ (A : Type*) [Finite A] (K : Set (Tree A)),
      (IsRecognizable K ↔
        ∃ (Q : Type*) (_ : Finite Q) (R : RabinTreeAutomaton Q A),
          R.language = K) ∧
      (IsRecognizable K ↔
        ∃ (Q : Type*) (_ : Finite Q) (S : StreettTreeAutomaton Q A),
          S.language = K)) ∧
    (∀ (Q A : Type*) [Finite Q] [Finite A]
      (P : ParityTreeAutomaton Q A) (ρ : Node → Q),
      P.IsSuccessful ρ ↔ P.IsIndexSuccessful ρ)
    := by
  constructor
  · intro A _ K
    constructor
    · constructor
      · rintro ⟨Q, hQ, M, rfl⟩
        exact muller_rabin Q A M
      · rintro ⟨Q, hQ, R, rfl⟩
        rw [← rabinMuller_language Q A R]
        exact recognizable_muller Q A (rabinMuller Q A R)
    · constructor
      · rintro ⟨Q, hQ, M, rfl⟩
        exact muller_streett Q A M
      · rintro ⟨Q, hQ, S, rfl⟩
        rw [← streettMuller_language Q A S]
        exact recognizable_muller Q A (streettMuller Q A S)
  · intro Q A _ _ P ρ
    exact forall_congr' fun π => set_chain_index Q A P (infOnPath ρ π)

end Cslib.TreeAutomataWanted
