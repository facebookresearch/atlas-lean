/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.ExtendedSwitchingLemmaDefs

import CSLibExt.Complexity.DecisionTreeNormalForms
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Håstad's switching lemma for fixed-size restrictions

This module proves `Cslib.ExtendedSwitchingLemmaWanted.hastad_switching_lemma`: for a `k`-CNF or
`k`-DNF formula `F` on `n` variables (`k ≥ 1`) and `0 < p < 1 / 5` with `p * n = free` integral,
a uniformly random restriction leaving `free` variables unset makes `F` equivalent simultaneously
to a width-at-most-`t` CNF and a width-at-most-`t` DNF on the free variables, with probability
strictly greater than `1 - (10 * p * k) ^ t` for every `t ≥ 1`.

## Proof overview

By literal-polarity duality (`flipForm`), the CNF case reduces to the DNF case. After removing
contradictory terms and duplicate literals (`cleanDNF`), each restriction `ρ` determines a
canonical decision tree (`canonTree`) that repeatedly picks the first term not falsified by the
current partial assignment and queries all of its remaining unset variables.

- When the canonical decision tree has depth at most `t`, it queries only variables left unset by
  `ρ`, and `StatMech.OSSS.DecisionTree.exists_bounded_normal_forms` yields both a width-at-most-`t`
  CNF and a width-at-most-`t` DNF on those free variables.
- When the canonical decision tree has depth at least `t`, a Razborov-style encoding (Razborov's
  counting proof as presented in Williams' notes) maps `ρ` injectively into
  `rhoSpace n (free - t) × (Fin t → Fin k × Bool × Bool)` by extending `ρ` on the first `t` queried
  variables along a long path so that each chosen term stays non-falsified, together with per-step
  advice recording the literal index in the term, block boundary bit, and path value. Decoding
  recovers each term in order as the first non-falsified term.
- When `t ≤ free`, combining the injection with `|rhoSpace n m| = n.choose m * 2 ^ (n - m)` and
  the binomial ratio bound `n.choose (free - t) * (1 - p) ^ t < n.choose free * p ^ t` yields
  failure probability strictly less than `(10 * p * k) ^ t`. When `t > free`, every restriction
  in `rhoSpace n free` leaves fewer than `t` variables unset, so its canonical decision tree has
  depth at most `free < t` and the good event holds with probability `1 > 1 - (10 * p * k) ^ t`.

## References

* [R. Williams, *CS294-152: Lower Bounds*, MIT (2018), lecture notes on the AC0 switching lemma
  (sections *How to Shrink Depth* and *Proof of the Switching Lemma*)][williams2018ac0switching].
  Williams proves the `t`-CNF bound via max-terms; this proof applies the same encoding strategy to
  paths of the canonical decision tree so that one depth-at-most-`t` tree yields both a `t`-CNF and
  a `t`-DNF.
-/

namespace Cslib.ExtendedSwitchingLemmaWanted

open Cslib.Logic.LegacyPL
open StatMech.OSSS (DecisionTree)

/-! ### Semantics of restrictions and CNF/DNF duality -/

private def formSat : CKForm → (ℕ → Bool) → Prop
  | .cnf φ, a => CNF.Satisfies a φ
  | .dnf ψ, a => ∃ term ∈ ψ, ∀ l ∈ term, CNFLiteral.Satisfies a l

private def extendRho {n : ℕ} (ρ : Rho n) (a : ℕ → Bool) : ℕ → Bool :=
  fun x => if h : x < n then (ρ ⟨x, h⟩).getD (a x) else a x

private def applyAns (ans : List (ℕ × Bool)) (a : ℕ → Bool) : ℕ → Bool :=
  ans.foldr (fun l f => Function.update f l.1 l.2) a

private theorem dnfRestrict_sat_iff (l : ℕ × Bool) (F : DNF) (a : ℕ → Bool) :
    formSat (.dnf (dnfRestrict l F)) a ↔ formSat (.dnf F) (Function.update a l.1 l.2) := by
  simp only [formSat, dnfRestrict, List.mem_map, List.mem_filter, CNFLiteral.satisfies_def,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨T, ⟨hTF, hnot⟩, rfl⟩, hsat⟩
    refine ⟨T, hTF, fun m hm => ?_⟩
    by_cases hmx : m.1 = l.1
    · rw [hmx, Function.update_self]
      cases hm2 : m.2 <;> cases hl2 : l.2
      · rfl
      · exfalso; apply hnot; exact (show (l.1, !l.2) = m by ext <;> simp [hmx, hm2, hl2]) ▸ hm
      · exfalso; apply hnot; exact (show (l.1, !l.2) = m by ext <;> simp [hmx, hm2, hl2]) ▸ hm
      · rfl
    · rw [Function.update_of_ne hmx]
      exact hsat m (List.mem_filter.mpr ⟨hm, bne_iff_ne.mpr hmx⟩)
  · rintro ⟨T, hTF, hsat⟩
    refine ⟨T.filter (fun m => m.1 != l.1), ⟨T, ⟨hTF, ?_⟩, rfl⟩, ?_⟩
    · intro hmem
      have h := hsat (l.1, !l.2) hmem
      simp [Function.update_self] at h
    · intro m hm
      obtain ⟨hmT, hne⟩ := List.mem_filter.mp hm
      have hne' : m.1 ≠ l.1 := bne_iff_ne.mp hne
      simpa [Function.update_of_ne hne'] using hsat m hmT

private theorem dnfRestrictAll_sat_iff (ans : List (ℕ × Bool)) (F : DNF) (a : ℕ → Bool) :
    formSat (.dnf (dnfRestrictAll ans F)) a ↔ formSat (.dnf F) (applyAns ans a) := by
  induction ans generalizing F with
  | nil => rfl
  | cons l rest ih =>
    simp only [dnfRestrictAll, List.foldl_cons, applyAns, List.foldr_cons]
    exact (ih (dnfRestrict l F)).trans (dnfRestrict_sat_iff l F (applyAns rest a))

private theorem applyAns_eq_of_not_mem (ans : List (ℕ × Bool)) (a : ℕ → Bool) (x : ℕ)
    (hx : ∀ b, (x, b) ∉ ans) : applyAns ans a x = a x := by
  induction ans with
  | nil => rfl
  | cons l rest ih =>
    simp only [applyAns, List.foldr_cons]
    have hne : x ≠ l.1 := by
      intro h
      exact hx l.2 (by rw [h]; exact List.mem_cons_self)
    rw [Function.update_of_ne hne]
    exact ih (fun b hb => hx b (List.mem_cons_of_mem _ hb))

private theorem applyAns_eq_of_mem_nodup (ans : List (ℕ × Bool)) (a : ℕ → Bool) (x : ℕ) (b : Bool)
    (hnodup : (ans.map Prod.fst).Nodup) (hmem : (x, b) ∈ ans) : applyAns ans a x = b := by
  induction ans with
  | nil => simp at hmem
  | cons l rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    simp only [applyAns, List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp
    · have hne : x ≠ l.1 := by
        intro h
        exact hnodup.1 ⟨(x, b), hrest, h⟩
      rw [Function.update_of_ne hne]
      exact ih hnodup.2 hrest

private theorem rhoLiterals_nodup_fst {n : ℕ} (ρ : Rho n) :
    ((rhoLiterals ρ).map Prod.fst).Nodup := by
  have hsub : ((rhoLiterals ρ).map Prod.fst).Sublist ((List.finRange n).map Fin.val) := by
    unfold rhoLiterals
    induction List.finRange n with
    | nil => simp
    | cons i is ih =>
      cases h : ρ i with
      | none =>
        simp only [List.filterMap_cons, h, Option.map_none, List.map_cons]
        exact ih.trans (List.sublist_cons_self _ _)
      | some b =>
        simp only [List.filterMap_cons, h, Option.map_some, List.map_cons]
        exact List.Sublist.cons_cons _ ih
  exact ((List.nodup_finRange n).map Fin.val_injective).sublist hsub

private theorem mem_rhoLiterals_iff {n : ℕ} (ρ : Rho n) (x : ℕ) (b : Bool) :
    (x, b) ∈ rhoLiterals ρ ↔ ∃ h : x < n, ρ ⟨x, h⟩ = some b := by
  simp only [rhoLiterals, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, b', hi, heq⟩
    injection heq with h1 h2
    subst h1; subst h2
    exact ⟨i.isLt, hi⟩
  · rintro ⟨h, hi⟩
    exact ⟨⟨x, h⟩, b, hi, rfl⟩

private theorem applyAns_rhoLiterals {n : ℕ} (ρ : Rho n) (a : ℕ → Bool) :
    applyAns (rhoLiterals ρ) a = extendRho ρ a := by
  funext x
  by_cases hx : x < n
  · cases hρ : ρ ⟨x, hx⟩ with
    | none =>
      simp only [extendRho, hx, dite_true, hρ, Option.getD_none]
      apply applyAns_eq_of_not_mem
      intro b hmem
      obtain ⟨_, hsome⟩ := (mem_rhoLiterals_iff ρ x b).mp hmem
      simp [hρ] at hsome
    | some b =>
      simp only [extendRho, hx, dite_true, hρ, Option.getD_some]
      exact applyAns_eq_of_mem_nodup (rhoLiterals ρ) a x b (rhoLiterals_nodup_fst ρ)
        ((mem_rhoLiterals_iff ρ x b).mpr ⟨hx, hρ⟩)
  · simp only [extendRho, hx, dite_false]
    apply applyAns_eq_of_not_mem
    intro b hmem
    obtain ⟨hlt, _⟩ := (mem_rhoLiterals_iff ρ x b).mp hmem
    exact hx hlt

private theorem dnf_restrictRho_sat_iff {n : ℕ} (ρ : Rho n) (F : DNF) (a : ℕ → Bool) :
    formSat ((CKForm.dnf F).restrictRho ρ) a ↔ formSat (.dnf F) (extendRho ρ a) := by
  change formSat (.dnf (dnfRestrictAll (rhoLiterals ρ) F)) a ↔ _
  rw [dnfRestrictAll_sat_iff, applyAns_rhoLiterals]

private def flipLit (l : ℕ × Bool) : ℕ × Bool := (l.1, !l.2)

private def flipClause (C : List (ℕ × Bool)) : List (ℕ × Bool) := C.map flipLit

private def flipForm (φ : List (List (ℕ × Bool))) : List (List (ℕ × Bool)) := φ.map flipClause

private theorem mem_flipClause_iff (l : ℕ × Bool) (C : List (ℕ × Bool)) :
    l ∈ flipClause C ↔ flipLit l ∈ C := by
  rcases l with ⟨x, b⟩
  simp only [flipClause, List.mem_map, flipLit]
  constructor
  · rintro ⟨⟨x', b'⟩, hm, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simpa using hm
  · intro hm
    exact ⟨(x, !b), hm, by simp⟩

private theorem flipClause_restrict (l : ℕ × Bool) (C : CNFClause) :
    (flipClause C).filter (fun m => m.1 != l.1) = flipClause (CNFClause.restrict l C) := by
  induction C with
  | nil => rfl
  | cons m rest ih =>
    simp only [flipClause, CNFClause.restrict, List.map_cons, List.filter_cons] at ih ⊢
    by_cases h : (m.1 != l.1) = true <;> simp [flipLit, h, ih]

private theorem dnfRestrict_flipForm (l : ℕ × Bool) (φ : CNF) :
    dnfRestrict l (flipForm φ) = flipForm (CNF.restrict l φ) := by
  induction φ with
  | nil => simp [dnfRestrict, flipForm, CNF.restrict]
  | cons C rest ih =>
    simp only [flipForm, List.map_cons, dnfRestrict, List.filter_cons, CNF.restrict_cons]
    have hmem : (l.1, !l.2) ∈ flipClause C ↔ l ∈ C := by
      rw [mem_flipClause_iff]
      simp [flipLit]
    by_cases hl : l ∈ C
    · have hl' : (l.1, !l.2) ∈ flipClause C := hmem.mpr hl
      simp only [hl, ite_true, hl', not_true_eq_false, decide_false, Bool.false_eq_true]
      simpa [dnfRestrict, flipForm] using ih
    · have hl' : (l.1, !l.2) ∉ flipClause C := fun h => hl (hmem.mp h)
      simp only [hl, ite_false, hl', not_false_eq_true, decide_true, List.map_cons]
      exact congrArg₂ List.cons (flipClause_restrict l C)
        (by simpa [dnfRestrict, flipForm] using ih)

private theorem dnfRestrictAll_flipForm (ans : List (ℕ × Bool)) (φ : CNF) :
    dnfRestrictAll ans (flipForm φ) = flipForm (cnfRestrictAll ans φ) := by
  induction ans generalizing φ with
  | nil => rfl
  | cons l rest ih =>
    simp only [dnfRestrictAll, cnfRestrictAll, List.foldl_cons, dnfRestrict_flipForm]
    exact ih (CNF.restrict l φ)

private theorem formSat_flipForm_iff (φ : CNF) (a : ℕ → Bool) :
    formSat (.dnf (flipForm φ)) a ↔ ¬ formSat (.cnf φ) a := by
  simp only [formSat, flipForm, flipClause, CNF.satisfies_def, CNFClause.satisfies_def,
    CNFLiteral.satisfies_def, List.mem_map]
  push Not
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, hsat⟩
    refine ⟨C, hC, fun l hl => ?_⟩
    have h := hsat (flipLit l) (List.mem_map.mpr ⟨l, hl, rfl⟩)
    simp only [flipLit] at h
    cases ha : a l.1 <;> cases hb : l.2 <;> simp_all
  · rintro ⟨C, hC, hsat⟩
    refine ⟨C.map flipLit, ⟨C, hC, rfl⟩, fun m hm => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    have h := hsat l hl
    simp only [flipLit]
    cases ha : a l.1 <;> cases hb : l.2 <;> simp_all

private theorem cnf_restrictRho_sat_iff {n : ℕ} (ρ : Rho n) (φ : CNF) (a : ℕ → Bool) :
    formSat ((CKForm.cnf φ).restrictRho ρ) a ↔
      ¬ formSat ((CKForm.dnf (flipForm φ)).restrictRho ρ) a := by
  change formSat (.cnf (cnfRestrictAll (rhoLiterals ρ) φ)) a ↔
    ¬ formSat (.dnf (dnfRestrictAll (rhoLiterals ρ) (flipForm φ))) a
  rw [dnfRestrictAll_flipForm, formSat_flipForm_iff, not_not]

private theorem flipForm_involutive (φ : List (List (ℕ × Bool))) :
    flipForm (flipForm φ) = φ := by
  simp [flipForm, flipClause, flipLit, List.map_map, Function.comp_def]

/-! ### Clean DNFs with typed variables and consistent, variable-unique terms -/

private structure CleanTerm (n : ℕ) where
  lits : List (Fin n × Bool)
  nodupVars : (lits.map Prod.fst).Nodup

private def evalCleanDNF {n : ℕ} (G : List (CleanTerm n)) (a : ℕ → Bool) : Bool :=
  G.any fun T => T.lits.all fun l => a l.1.val == l.2

private def isConsistentTerm (T : List (ℕ × Bool)) : Bool :=
  T.all fun l => decide ((l.1, !l.2) ∉ T)

private def mkCleanTerm {n : ℕ} (T : List (ℕ × Bool))
    (hvars : ∀ l ∈ T, l.1 < n) (hcons : isConsistentTerm T = true) : CleanTerm n :=
  let U := T.dedup
  let lits : List (Fin n × Bool) := U.attach.map fun ⟨l, hl⟩ =>
    (⟨l.1, hvars l (List.mem_dedup.mp hl)⟩, l.2)
  { lits := lits
    nodupVars := by
      have hU : U.Nodup := List.nodup_dedup T
      have hmap : lits.map Prod.fst = U.attach.map fun ⟨l, hl⟩ =>
          (⟨l.1, hvars l (List.mem_dedup.mp hl)⟩ : Fin n) := by
        simp [lits, List.map_map, Function.comp_def]
      rw [hmap]
      have hinj : ∀ a ∈ U.attach, ∀ b ∈ U.attach,
          (⟨a.1.1, hvars a.1 (List.mem_dedup.mp a.2)⟩ : Fin n) =
            ⟨b.1.1, hvars b.1 (List.mem_dedup.mp b.2)⟩ → a = b := by
        rintro ⟨⟨x1, b1⟩, h1⟩ _ ⟨⟨x2, b2⟩, h2⟩ _ heq
        have hx : x1 = x2 := congrArg Fin.val heq
        subst hx
        have h1T : (x1, b1) ∈ T := List.mem_dedup.mp h1
        have h2T : (x1, b2) ∈ T := List.mem_dedup.mp h2
        have hb : b1 = b2 := by
          by_contra hne
          have hnb : b2 = !b1 := by cases b1 <;> cases b2 <;> simp_all
          subst hnb
          have hc := List.all_eq_true.mp hcons (x1, b1) h1T
          exact (of_decide_eq_true hc) h2T
        subst hb
        rfl
      exact (List.nodup_attach.mpr hU).map_on hinj }

private theorem mkCleanTerm_length_le {n : ℕ} (T : List (ℕ × Bool))
    (hvars : ∀ l ∈ T, l.1 < n) (hcons : isConsistentTerm T = true) :
    (mkCleanTerm T hvars hcons).lits.length ≤ T.length := by
  simp only [mkCleanTerm, List.length_map, List.length_attach]
  exact (List.dedup_sublist T).length_le

private theorem mkCleanTerm_sat_iff {n : ℕ} (T : List (ℕ × Bool))
    (hvars : ∀ l ∈ T, l.1 < n) (hcons : isConsistentTerm T = true) (a : ℕ → Bool) :
    ((mkCleanTerm T hvars hcons).lits.all fun l => a l.1.val == l.2) = true ↔
      ∀ l ∈ T, a l.1 = l.2 := by
  rw [List.all_eq_true]
  constructor
  · intro h l hl
    have hm : (⟨l.1, hvars l hl⟩, l.2) ∈ (mkCleanTerm T hvars hcons).lits := by
      simp only [mkCleanTerm, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨l, List.mem_dedup.mpr hl, rfl⟩
    exact beq_iff_eq.mp (h _ hm)
  · intro h l hl
    simp only [mkCleanTerm, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hl
    obtain ⟨m, hm, rfl⟩ := hl
    exact beq_iff_eq.mpr (h m (List.mem_dedup.mp hm))

private def cleanDNF {n : ℕ} (F : DNF) (hvars : ∀ T ∈ F, ∀ l ∈ T, l.1 < n) :
    List (CleanTerm n) :=
  F.attach.filterMap fun ⟨T, hT⟩ =>
    if hc : isConsistentTerm T = true then
      some (mkCleanTerm T (hvars T hT) hc)
    else none

private theorem cleanDNF_length_le {n k : ℕ} (F : DNF)
    (hvars : ∀ T ∈ F, ∀ l ∈ T, l.1 < n) (hwidth : ∀ T ∈ F, T.length ≤ k) :
    ∀ T ∈ cleanDNF F hvars, T.lits.length ≤ k := by
  intro T hT
  simp only [cleanDNF, List.mem_filterMap, List.mem_attach, true_and, Subtype.exists] at hT
  obtain ⟨U, hUF, hsome⟩ := hT
  split_ifs at hsome with hc
  injection hsome with heq
  subst heq
  exact (mkCleanTerm_length_le U (hvars U hUF) hc).trans (hwidth U hUF)

private theorem cleanDNF_eval_iff {n : ℕ} (F : DNF)
    (hvars : ∀ T ∈ F, ∀ l ∈ T, l.1 < n) (a : ℕ → Bool) :
    evalCleanDNF (cleanDNF F hvars) a = true ↔ formSat (.dnf F) a := by
  simp only [evalCleanDNF, cleanDNF, List.any_eq_true, List.mem_filterMap, List.mem_attach,
    true_and, Subtype.exists, formSat, CNFLiteral.satisfies_def]
  constructor
  · rintro ⟨T, ⟨U, hUF, hsome⟩, hsat⟩
    split_ifs at hsome with hc
    injection hsome with heq
    subst heq
    exact ⟨U, hUF, (mkCleanTerm_sat_iff U (hvars U hUF) hc a).mp hsat⟩
  · rintro ⟨U, hUF, hsat⟩
    have hc : isConsistentTerm U = true := by
      rw [isConsistentTerm, List.all_eq_true]
      intro l hl
      rw [decide_eq_true_eq]
      intro hneg
      have h1 := hsat l hl
      have h2 := hsat (l.1, !l.2) hneg
      simp [h1] at h2
    refine ⟨mkCleanTerm U (hvars U hUF) hc, ⟨U, hUF, by simp [hc]⟩, ?_⟩
    exact (mkCleanTerm_sat_iff U (hvars U hUF) hc a).mpr hsat

/-! ### Restriction updates and unset variable counts -/

private def unsetFinset {n : ℕ} (ρ : Rho n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ρ i = none)

private def unsetCount {n : ℕ} (ρ : Rho n) : ℕ :=
  (unsetFinset ρ).card

private theorem mem_rhoSpace_iff {n m : ℕ} (ρ : Rho n) :
    ρ ∈ rhoSpace n m ↔ unsetCount ρ = m := by
  simp [rhoSpace, unsetCount, unsetFinset]

private theorem unsetFinset_update_some_of_none {n : ℕ} (ρ : Rho n) (x : Fin n) (b : Bool)
    (hx : ρ x = none) :
    unsetFinset (Function.update ρ x (some b)) = (unsetFinset ρ).erase x := by
  ext i
  simp only [unsetFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases hi : i = x
  · subst hi; simp
  · simp [hi]

private theorem unsetCount_update_some_of_none {n : ℕ} (ρ : Rho n) (x : Fin n) (b : Bool)
    (hx : ρ x = none) :
    unsetCount (Function.update ρ x (some b)) + 1 = unsetCount ρ := by
  unfold unsetCount
  rw [unsetFinset_update_some_of_none ρ x b hx]
  have hmem : x ∈ unsetFinset ρ := by simp [unsetFinset, hx]
  exact Finset.card_erase_add_one hmem

private theorem unsetCount_update_some_of_ne_none {n : ℕ} (ρ : Rho n) (x : Fin n) (b : Bool)
    (hx : ρ x ≠ none) :
    unsetCount (Function.update ρ x (some b)) = unsetCount ρ := by
  unfold unsetCount
  congr 1
  ext i
  simp only [unsetFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i = x
  · subst hi; simp [hx]
  · simp [Function.update_of_ne hi]

private def setPairs {n : ℕ} (ρ : Rho n) : List (Fin n × Bool) → Rho n
  | [] => ρ
  | (x, b) :: rest => setPairs (Function.update ρ x (some b)) rest

private def unsetVars {n : ℕ} (ρ : Rho n) : List (Fin n) → Rho n
  | [] => ρ
  | x :: rest => unsetVars (Function.update ρ x none) rest

private theorem setPairs_apply_of_not_mem {n : ℕ} (ρ : Rho n) (ps : List (Fin n × Bool))
    (x : Fin n) (hx : x ∉ ps.map Prod.fst) : setPairs ρ ps x = ρ x := by
  induction ps generalizing ρ with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [setPairs, ih _ hx.2, Function.update_of_ne hx.1]

private theorem setPairs_apply_of_mem {n : ℕ} (ρ : Rho n) (ps : List (Fin n × Bool))
    (x : Fin n) (b : Bool) (hnodup : (ps.map Prod.fst).Nodup) (hmem : (x, b) ∈ ps) :
    setPairs ρ ps x = some b := by
  induction ps generalizing ρ with
  | nil => simp at hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [setPairs, setPairs_apply_of_not_mem _ _ _ hnodup.1, Function.update_self]
    · exact ih _ hnodup.2 hrest

private theorem setPairs_unsetCount_of_none {n : ℕ} (ρ : Rho n) (ps : List (Fin n × Bool))
    (hnodup : (ps.map Prod.fst).Nodup) (hnone : ∀ p ∈ ps, ρ p.1 = none) :
    unsetCount (setPairs ρ ps) + ps.length = unsetCount ρ := by
  induction ps generalizing ρ with
  | nil => simp [setPairs]
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hp : ρ p.1 = none := hnone p List.mem_cons_self
    have hrest : ∀ q ∈ rest, Function.update ρ p.1 (some p.2) q.1 = none := by
      intro q hq
      have hne : q.1 ≠ p.1 := fun h => hnodup.1 (List.mem_map.mpr ⟨q, hq, h⟩)
      rw [Function.update_of_ne hne]
      exact hnone q (List.mem_cons_of_mem _ hq)
    have h1 := ih (Function.update ρ p.1 (some p.2)) hnodup.2 hrest
    have h2 := unsetCount_update_some_of_none ρ p.1 p.2 hp
    simp only [setPairs, List.length_cons]
    omega

private theorem setPairs_unsetCount_of_ne_none {n : ℕ} (ρ : Rho n) (ps : List (Fin n × Bool))
    (hne : ∀ p ∈ ps, ρ p.1 ≠ none) :
    unsetCount (setPairs ρ ps) = unsetCount ρ := by
  induction ps generalizing ρ with
  | nil => rfl
  | cons p rest ih =>
    have hp : ρ p.1 ≠ none := hne p List.mem_cons_self
    have hrest : ∀ q ∈ rest, Function.update ρ p.1 (some p.2) q.1 ≠ none := by
      intro q hq
      by_cases hqp : q.1 = p.1
      · rw [hqp, Function.update_self]; simp
      · rw [Function.update_of_ne hqp]; exact hne q (List.mem_cons_of_mem _ hq)
    rw [setPairs, ih _ hrest, unsetCount_update_some_of_ne_none ρ p.1 p.2 hp]

private theorem unsetVars_apply_of_not_mem {n : ℕ} (ρ : Rho n) (xs : List (Fin n)) (x : Fin n)
    (hx : x ∉ xs) : unsetVars ρ xs x = ρ x := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons y rest ih =>
    simp only [List.mem_cons, not_or] at hx
    rw [unsetVars, ih _ hx.2, Function.update_of_ne hx.1]

private theorem unsetVars_apply_of_mem {n : ℕ} (ρ : Rho n) (xs : List (Fin n)) (x : Fin n)
    (hx : x ∈ xs) : unsetVars ρ xs x = none := by
  induction xs generalizing ρ with
  | nil => simp at hx
  | cons y rest ih =>
    rcases List.mem_cons.mp hx with rfl | hrest
    · by_cases hmem : x ∈ rest
      · exact ih _ hmem
      · rw [unsetVars, unsetVars_apply_of_not_mem _ _ _ hmem, Function.update_self]
    · exact ih _ hrest

private theorem unsetVars_setPairs_eq {n : ℕ} (ρ : Rho n) (ps : List (Fin n × Bool))
    (hnone : ∀ p ∈ ps, ρ p.1 = none) :
    unsetVars (setPairs ρ ps) (ps.map Prod.fst) = ρ := by
  funext x
  by_cases hx : x ∈ ps.map Prod.fst
  · rw [unsetVars_apply_of_mem _ _ _ hx]
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (hnone p hp).symm
  · rw [unsetVars_apply_of_not_mem _ _ _ hx, setPairs_apply_of_not_mem _ _ _ hx]

private theorem setPairs_overwrite_eq {n : ℕ} (ρ : Rho n) (qs ps : List (Fin n × Bool))
    (hmap : qs.map Prod.fst = ps.map Prod.fst) (hnodup : (ps.map Prod.fst).Nodup)
    (hagree : ∀ p ∈ ps, ρ p.1 = some p.2) :
    setPairs (setPairs ρ qs) ps = ρ := by
  funext x
  by_cases hx : x ∈ ps.map Prod.fst
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rw [setPairs_apply_of_mem _ ps p.1 p.2 hnodup hp, hagree p hp]
  · rw [setPairs_apply_of_not_mem _ ps x hx, setPairs_apply_of_not_mem _ qs x (hmap ▸ hx)]

/-! ### Canonical decision tree for a clean DNF -/

private def termFalsified {n : ℕ} (ρ : Rho n) (T : CleanTerm n) : Bool :=
  T.lits.any (fun l => ρ l.1 == some (!l.2))

private def termSatisfied {n : ℕ} (ρ : Rho n) (T : CleanTerm n) : Bool :=
  T.lits.all (fun l => ρ l.1 == some l.2)

private def unsetLits {n : ℕ} (ρ : Rho n) (T : CleanTerm n) : List (Fin n × Bool) :=
  T.lits.filter (fun l => ρ l.1 == none)

private theorem unsetLits_nodupVars {n : ℕ} (ρ : Rho n) (T : CleanTerm n) :
    ((unsetLits ρ T).map Prod.fst).Nodup :=
  T.nodupVars.sublist (List.filter_sublist.map Prod.fst)

private theorem unsetLits_ne_nil {n : ℕ} (ρ : Rho n) (T : CleanTerm n)
    (hf : termFalsified ρ T = false) (hs : termSatisfied ρ T = false) :
    unsetLits ρ T ≠ [] := by
  simp only [termSatisfied, List.all_eq_false, beq_iff_eq] at hs
  obtain ⟨l, hl, hne⟩ := hs
  intro hemp
  have hnot : l ∉ unsetLits ρ T := by simp [hemp]
  simp only [unsetLits, List.mem_filter, beq_iff_eq, not_and] at hnot
  cases hρ : ρ l.1 with
  | none => exact hnot hl hρ
  | some b =>
    by_cases hb : b = l.2
    · exact hne (by simp [hρ, hb])
    · have hnb : b = !l.2 := by cases b <;> cases hl2 : l.2 <;> simp_all
      have htf : termFalsified ρ T = true :=
        List.any_eq_true.mpr ⟨l, hl, by simp [hρ, hnb]⟩
      simp [htf] at hf

private theorem termFalsified_of_extends {n : ℕ} {ρ ρ' : Rho n} {T : CleanTerm n}
    (hext : ∀ x, ρ x ≠ none → ρ' x = ρ x) (hf : termFalsified ρ T = true) :
    termFalsified ρ' T = true := by
  simp only [termFalsified, List.any_eq_true, beq_iff_eq] at hf ⊢
  obtain ⟨l, hl, hρ⟩ := hf
  refine ⟨l, hl, ?_⟩
  rw [hext l.1 (by simp [hρ]), hρ]

private theorem find?_eq_of_extends_not_falsified {n : ℕ} (G : List (CleanTerm n))
    {ρ ρ' : Rho n} {T : CleanTerm n}
    (hfind : G.find? (fun U => !termFalsified ρ U) = some T)
    (hext : ∀ x, ρ x ≠ none → ρ' x = ρ x)
    (hnotf : termFalsified ρ' T = false) :
    G.find? (fun U => !termFalsified ρ' U) = some T := by
  induction G with
  | nil => simp at hfind
  | cons U rest ih =>
    simp only [List.find?_cons] at hfind ⊢
    cases hU : termFalsified ρ U with
    | false =>
      simp only [hU, Bool.not_false] at hfind
      injection hfind with hUT
      subst hUT
      simp [hnotf]
    | true =>
      simp only [hU, Bool.not_true] at hfind
      rw [termFalsified_of_extends hext hU]
      exact ih hfind

private theorem evalCleanDNF_of_any_satisfied {n : ℕ} (G : List (CleanTerm n)) (ρ : Rho n)
    (a : ℕ → Bool) (h : G.any (termSatisfied ρ) = true) :
    evalCleanDNF G (extendRho ρ a) = true := by
  simp only [List.any_eq_true, termSatisfied, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨T, hTG, hT⟩ := h
  simp only [evalCleanDNF, List.any_eq_true, List.all_eq_true, beq_iff_eq]
  refine ⟨T, hTG, fun l hl => ?_⟩
  simp [extendRho, l.1.isLt, hT l hl]

private theorem evalCleanDNF_of_all_falsified {n : ℕ} (G : List (CleanTerm n)) (ρ : Rho n)
    (a : ℕ → Bool) (h : ∀ T ∈ G, termFalsified ρ T = true) :
    evalCleanDNF G (extendRho ρ a) = false := by
  rw [evalCleanDNF, List.any_eq_false]
  intro T hTG hsat
  have hf := h T hTG
  simp only [termFalsified, List.any_eq_true, beq_iff_eq] at hf
  obtain ⟨l, hl, hρ⟩ := hf
  have h1 := beq_iff_eq.mp (List.all_eq_true.mp hsat l hl)
  simp [extendRho, l.1.isLt, hρ] at h1

private theorem extendRho_update_eq {n : ℕ} (ρ : Rho n) (x : Fin n) (a : ℕ → Bool)
    (hx : ρ x = none) :
    extendRho (Function.update ρ x (some (a x.val))) a = extendRho ρ a := by
  funext y
  by_cases hy : y < n
  · by_cases hyx : (⟨y, hy⟩ : Fin n) = x
    · subst hyx
      simp [extendRho, hy, hx]
    · simp [extendRho, hy, Function.update_of_ne hyx]
  · simp [extendRho, hy]

private def queryVars {n : ℕ} :
    List (Fin n) → Rho n → (Rho n → DecisionTree (Fin n)) → DecisionTree (Fin n)
  | [], ρ, k => k ρ
  | x :: xs, ρ, k =>
      .node x
        (queryVars xs (Function.update ρ x (some true)) k)
        (queryVars xs (Function.update ρ x (some false)) k)

private def canonTreeAux {n : ℕ} :
    ℕ → List (CleanTerm n) → Rho n → DecisionTree (Fin n)
  | 0, G, ρ => .leaf (G.any (termSatisfied ρ))
  | fuel + 1, G, ρ =>
      if G.any (termSatisfied ρ) then .leaf true
      else match G.find? (fun T => !termFalsified ρ T) with
        | none => .leaf false
        | some T =>
            let xs := (unsetLits ρ T).map Prod.fst
            queryVars xs ρ (fun ρ' => canonTreeAux fuel G ρ')

private def canonTree {n : ℕ} (G : List (CleanTerm n)) (ρ : Rho n) : DecisionTree (Fin n) :=
  canonTreeAux (unsetCount ρ) G ρ

private def treeAllFree {n : ℕ} (ρ : Rho n) : DecisionTree (Fin n) → Prop
  | .leaf _ => True
  | .node x t1 t0 => ρ x = none ∧ treeAllFree ρ t1 ∧ treeAllFree ρ t0

private theorem treeAllFree_mono {n : ℕ} {ρ ρ' : Rho n} (T : DecisionTree (Fin n))
    (hext : ∀ x, ρ' x = none → ρ x = none) (h : treeAllFree ρ' T) : treeAllFree ρ T := by
  induction T with
  | leaf _ => trivial
  | node x t1 t0 ih1 ih0 => exact ⟨hext x h.1, ih1 h.2.1, ih0 h.2.2⟩

private theorem queryVars_eval {n : ℕ} (G : List (CleanTerm n)) (xs : List (Fin n)) (ρ : Rho n)
    (k : Rho n → DecisionTree (Fin n)) (a : ℕ → Bool)
    (hnodup : xs.Nodup) (hfree : ∀ x ∈ xs, ρ x = none)
    (hk : ∀ ρ' : Rho n, unsetCount ρ' + xs.length = unsetCount ρ →
      extendRho ρ' a = extendRho ρ a →
      (k ρ').eval (fun i => a i.val) = evalCleanDNF G (extendRho ρ a)) :
    (queryVars xs ρ k).eval (fun i => a i.val) = evalCleanDNF G (extendRho ρ a) := by
  induction xs generalizing ρ with
  | nil => exact hk ρ (by simp) rfl
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnodup
    have hx : ρ x = none := hfree x List.mem_cons_self
    have hrest : ∀ b : Bool, ∀ y ∈ xs, Function.update ρ x (some b) y = none := by
      intro b y hy
      have hne : y ≠ x := fun h => hnodup.1 (h ▸ hy)
      rw [Function.update_of_ne hne]
      exact hfree y (List.mem_cons_of_mem _ hy)
    have hcnt : ∀ b : Bool, unsetCount (Function.update ρ x (some b)) + 1 = unsetCount ρ :=
      fun b => unsetCount_update_some_of_none ρ x b hx
    simp only [queryVars, DecisionTree.eval]
    cases hax : a x.val with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hext : extendRho (Function.update ρ x (some false)) a = extendRho ρ a := by
        simpa [hax] using extendRho_update_eq ρ x a hx
      rw [← hext]
      apply ih (Function.update ρ x (some false)) hnodup.2 (hrest false)
      intro ρ' huc he
      rw [hext]
      exact hk ρ' (by have := hcnt false; simp only [List.length_cons]; omega) (he.trans hext)
    | true =>
      simp only [↓reduceIte]
      have hext : extendRho (Function.update ρ x (some true)) a = extendRho ρ a := by
        simpa [hax] using extendRho_update_eq ρ x a hx
      rw [← hext]
      apply ih (Function.update ρ x (some true)) hnodup.2 (hrest true)
      intro ρ' huc he
      rw [hext]
      exact hk ρ' (by have := hcnt true; simp only [List.length_cons]; omega) (he.trans hext)

private theorem queryVars_allFree {n : ℕ} (xs : List (Fin n)) (ρ : Rho n)
    (k : Rho n → DecisionTree (Fin n))
    (hnodup : xs.Nodup) (hfree : ∀ x ∈ xs, ρ x = none)
    (hk : ∀ ρ' : Rho n, (∀ x, ρ' x = none → ρ x = none) →
      unsetCount ρ' + xs.length = unsetCount ρ → treeAllFree ρ' (k ρ')) :
    treeAllFree ρ (queryVars xs ρ k) := by
  induction xs generalizing ρ with
  | nil => exact hk ρ (fun _ h => h) (by simp)
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnodup
    have hx : ρ x = none := hfree x List.mem_cons_self
    have hrest : ∀ b : Bool, ∀ y ∈ xs, Function.update ρ x (some b) y = none := by
      intro b y hy
      have hne : y ≠ x := fun h => hnodup.1 (h ▸ hy)
      rw [Function.update_of_ne hne]
      exact hfree y (List.mem_cons_of_mem _ hy)
    have hmono : ∀ b : Bool, ∀ y, Function.update ρ x (some b) y = none → ρ y = none := by
      intro b y hy
      by_cases hyx : y = x
      · subst hyx; simp at hy
      · rwa [Function.update_of_ne hyx] at hy
    have hcnt : ∀ b : Bool, unsetCount (Function.update ρ x (some b)) + 1 = unsetCount ρ :=
      fun b => unsetCount_update_some_of_none ρ x b hx
    refine ⟨hx, ?_, ?_⟩
    · exact treeAllFree_mono _ (hmono true)
        (ih (Function.update ρ x (some true)) hnodup.2 (hrest true) fun ρ' hm hc =>
          hk ρ' (fun y hy => hmono true y (hm y hy))
            (by have := hcnt true; simp only [List.length_cons]; omega))
    · exact treeAllFree_mono _ (hmono false)
        (ih (Function.update ρ x (some false)) hnodup.2 (hrest false) fun ρ' hm hc =>
          hk ρ' (fun y hy => hmono false y (hm y hy))
            (by have := hcnt false; simp only [List.length_cons]; omega))

private theorem queryVars_depth_le {n : ℕ} (xs : List (Fin n)) (ρ : Rho n)
    (k : Rho n → DecisionTree (Fin n)) (d : ℕ)
    (hnodup : xs.Nodup) (hfree : ∀ x ∈ xs, ρ x = none)
    (hk : ∀ ρ' : Rho n, unsetCount ρ' + xs.length = unsetCount ρ → (k ρ').depth ≤ d) :
    (queryVars xs ρ k).depth ≤ xs.length + d := by
  induction xs generalizing ρ with
  | nil => simpa [queryVars] using hk ρ (by simp)
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnodup
    have hx : ρ x = none := hfree x List.mem_cons_self
    have hrest : ∀ b : Bool, ∀ y ∈ xs, Function.update ρ x (some b) y = none := by
      intro b y hy
      have hne : y ≠ x := fun h => hnodup.1 (h ▸ hy)
      rw [Function.update_of_ne hne]
      exact hfree y (List.mem_cons_of_mem _ hy)
    have hcnt : ∀ b : Bool, unsetCount (Function.update ρ x (some b)) + 1 = unsetCount ρ :=
      fun b => unsetCount_update_some_of_none ρ x b hx
    simp only [queryVars, DecisionTree.depth, List.length_cons]
    have h1 := ih (Function.update ρ x (some true)) hnodup.2 (hrest true) fun ρ' hc =>
      hk ρ' (by have := hcnt true; simp only [List.length_cons]; omega)
    have h0 := ih (Function.update ρ x (some false)) hnodup.2 (hrest false) fun ρ' hc =>
      hk ρ' (by have := hcnt false; simp only [List.length_cons]; omega)
    omega

private theorem find?_unsetLits_spec {n : ℕ} {G : List (CleanTerm n)} {ρ : Rho n} {T : CleanTerm n}
    (hsat : ¬ G.any (termSatisfied ρ) = true)
    (hfind : G.find? (fun U => !termFalsified ρ U) = some T) :
    0 < ((unsetLits ρ T).map Prod.fst).length ∧
      ∀ x ∈ (unsetLits ρ T).map Prod.fst, ρ x = none := by
  have hTF : termFalsified ρ T = false := by
    have h := List.find?_some hfind
    simpa using h
  have hTG : T ∈ G := List.mem_of_find?_eq_some hfind
  have hTS : termSatisfied ρ T = false := by
    have h := List.any_eq_false.mp (Bool.eq_false_iff.mpr hsat) T hTG
    simpa using h
  have hne : unsetLits ρ T ≠ [] := unsetLits_ne_nil ρ T hTF hTS
  refine ⟨by simp [List.length_pos_iff, hne], fun x hx => ?_⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  exact beq_iff_eq.mp (List.mem_filter.mp hl).2

private theorem canonTreeAux_eval {n : ℕ} (fuel : ℕ) (G : List (CleanTerm n)) (ρ : Rho n)
    (hfuel : unsetCount ρ ≤ fuel) (a : ℕ → Bool) :
    (canonTreeAux fuel G ρ).eval (fun i => a i.val) = evalCleanDNF G (extendRho ρ a) := by
  induction fuel generalizing ρ with
  | zero =>
    have hzero : ∀ i : Fin n, ρ i ≠ none := by
      intro i hi
      have hmem : i ∈ unsetFinset ρ := by simp [unsetFinset, hi]
      have hpos : 0 < unsetCount ρ := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    simp only [canonTreeAux, DecisionTree.eval]
    cases hsat : G.any (termSatisfied ρ) with
    | true => exact (evalCleanDNF_of_any_satisfied G ρ a hsat).symm
    | false =>
      symm
      apply evalCleanDNF_of_all_falsified
      intro T hTG
      have hns : termSatisfied ρ T = false := by
        have := List.any_eq_false.mp hsat T hTG
        simpa using this
      simp only [termSatisfied, List.all_eq_false, beq_iff_eq] at hns
      obtain ⟨l, hl, hne⟩ := hns
      cases hρ : ρ l.1 with
      | none => exact absurd hρ (hzero l.1)
      | some b =>
        have hnb : b = !l.2 := by
          have : b ≠ l.2 := fun hb => hne (by simp [hρ, hb])
          cases b <;> cases hl2 : l.2 <;> simp_all
        exact List.any_eq_true.mpr ⟨l, hl, by simp [hρ, hnb]⟩
  | succ fuel ih =>
    simp only [canonTreeAux]
    split_ifs with hsat
    · simp only [DecisionTree.eval]
      exact (evalCleanDNF_of_any_satisfied G ρ a hsat).symm
    · cases hfind : G.find? (fun T => !termFalsified ρ T) with
      | none =>
        simp only [DecisionTree.eval]
        symm
        apply evalCleanDNF_of_all_falsified
        intro T hTG
        have h := List.find?_eq_none.mp hfind T hTG
        simpa using h
      | some T =>
        obtain ⟨hpos, hfree⟩ := find?_unsetLits_spec hsat hfind
        apply queryVars_eval G _ ρ _ a (unsetLits_nodupVars ρ T) hfree
        intro ρ' huc hext
        rw [← hext]
        exact ih ρ' (by omega)

private theorem canonTreeAux_allFree {n : ℕ} (fuel : ℕ) (G : List (CleanTerm n)) (ρ : Rho n)
    (hfuel : unsetCount ρ ≤ fuel) :
    treeAllFree ρ (canonTreeAux fuel G ρ) := by
  induction fuel generalizing ρ with
  | zero => simp [canonTreeAux, treeAllFree]
  | succ fuel ih =>
    simp only [canonTreeAux]
    split_ifs with hsat
    · trivial
    · cases hfind : G.find? (fun T => !termFalsified ρ T) with
      | none => trivial
      | some T =>
        obtain ⟨hpos, hfree⟩ := find?_unsetLits_spec hsat hfind
        apply queryVars_allFree _ ρ _ (unsetLits_nodupVars ρ T) hfree
        intro ρ' _ huc
        exact ih ρ' (by omega)

private theorem canonTreeAux_depth_le_unsetCount {n : ℕ} (fuel : ℕ) (G : List (CleanTerm n))
    (ρ : Rho n) (hfuel : unsetCount ρ ≤ fuel) :
    (canonTreeAux fuel G ρ).depth ≤ unsetCount ρ := by
  induction fuel generalizing ρ with
  | zero => simp [canonTreeAux, DecisionTree.depth]
  | succ fuel ih =>
    simp only [canonTreeAux]
    split_ifs with hsat
    · simp [DecisionTree.depth]
    · cases hfind : G.find? (fun T => !termFalsified ρ T) with
      | none => simp [DecisionTree.depth]
      | some T =>
        obtain ⟨hpos, hfree⟩ := find?_unsetLits_spec hsat hfind
        have hle := queryVars_depth_le _ ρ (fun ρ' => canonTreeAux fuel G ρ')
          (unsetCount ρ - ((unsetLits ρ T).map Prod.fst).length)
          (unsetLits_nodupVars ρ T) hfree fun ρ' huc =>
            (ih ρ' (by omega)).trans (by omega)
        have hcard : ((unsetLits ρ T).map Prod.fst).length ≤ unsetCount ρ := by
          have hsub : ((unsetLits ρ T).map Prod.fst).toFinset ⊆ unsetFinset ρ := by
            intro x hx
            simp only [List.mem_toFinset] at hx
            simp [unsetFinset, hfree x hx]
          calc ((unsetLits ρ T).map Prod.fst).length
              = ((unsetLits ρ T).map Prod.fst).toFinset.card :=
                (List.toFinset_card_of_nodup (unsetLits_nodupVars ρ T)).symm
            _ ≤ (unsetFinset ρ).card := Finset.card_le_card hsub
        dsimp only
        omega

private def restrictTree {n : ℕ} (ρ : Rho n) :
    (T : DecisionTree (Fin n)) → treeAllFree ρ T → DecisionTree {i : Fin n // ρ i = none}
  | .leaf b, _ => .leaf b
  | .node x t1 t0, ⟨hx, h1, h0⟩ =>
      .node ⟨x, hx⟩ (restrictTree ρ t1 h1) (restrictTree ρ t0 h0)

private theorem restrictTree_depth {n : ℕ} (ρ : Rho n) (T : DecisionTree (Fin n))
    (h : treeAllFree ρ T) : (restrictTree ρ T h).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node x t1 t0 ih1 ih0 =>
    simp [restrictTree, DecisionTree.depth, ih1 h.2.1, ih0 h.2.2]

private theorem restrictTree_eval {n : ℕ} (ρ : Rho n) (T : DecisionTree (Fin n))
    (h : treeAllFree ρ T) (a : ℕ → Bool) :
    (restrictTree ρ T h).eval (fun i => a i.val.val) = T.eval (fun i => a i.val) := by
  induction T with
  | leaf _ => rfl
  | node x t1 t0 ih1 ih0 =>
    simp [restrictTree, DecisionTree.eval, ih1 h.2.1, ih0 h.2.2]

private theorem exists_cnf_dnf_of_canonTree_depth_le {n t : ℕ} (F : DNF)
    (hvars : ∀ T ∈ F, ∀ l ∈ T, l.1 < n) (ρ : Rho n)
    (hdepth : (canonTree (cleanDNF F hvars) ρ).depth ≤ t) :
    ∃ (φ : CNF) (ψ : DNF),
      (∀ clause ∈ φ, clause.length ≤ t ∧ ∀ l ∈ clause, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
      (∀ term ∈ ψ, term.length ≤ t ∧ ∀ l ∈ term, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
      ∀ a, (formSat ((CKForm.dnf F).restrictRho ρ) a ↔ formSat (.cnf φ) a) ∧
        (formSat ((CKForm.dnf F).restrictRho ρ) a ↔ formSat (.dnf ψ) a) := by
  let G := cleanDNF F hvars
  let T := canonTree G ρ
  have hfree : treeAllFree ρ T := canonTreeAux_allFree (unsetCount ρ) G ρ le_rfl
  let T' := restrictTree ρ T hfree
  obtain ⟨D, C, _, _, hDlen, hClen, hDC⟩ := T'.exists_bounded_normal_forms
  let φ : CNF := C.map (List.map fun z => (z.1.val.val, !z.2))
  let ψ : DNF := D.map (List.map fun z => (z.1.val.val, z.2))
  refine ⟨φ, ψ, ?_, ?_, ?_⟩
  · intro clause hclause
    obtain ⟨c, hcC, rfl⟩ := List.mem_map.mp hclause
    refine ⟨?_, ?_⟩
    · simp only [List.length_map]
      exact (hClen c hcC).trans (by simpa [T', restrictTree_depth] using hdepth)
    · intro l hl
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hl
      exact ⟨z.1.val.isLt, z.1.property⟩
  · intro term hterm
    obtain ⟨d, hdD, rfl⟩ := List.mem_map.mp hterm
    refine ⟨?_, ?_⟩
    · simp only [List.length_map]
      exact (hDlen d hdD).trans (by simpa [T', restrictTree_depth] using hdepth)
    · intro l hl
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hl
      exact ⟨z.1.val.isLt, z.1.property⟩
  · intro a
    have heval : T'.eval (fun i => a i.val.val) = true ↔
        formSat ((CKForm.dnf F).restrictRho ρ) a := by
      dsimp only [T']
      rw [restrictTree_eval]
      dsimp only [T, canonTree]
      rw [canonTreeAux_eval (unsetCount ρ) G ρ le_rfl a,
        cleanDNF_eval_iff, dnf_restrictRho_sat_iff]
    obtain ⟨hD, hC⟩ := hDC (fun i => a i.val.val)
    constructor
    · rw [← heval, hC]
      simp only [formSat, CNF.satisfies_def, CNFClause.satisfies_def,
        φ, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      apply forall_congr'
      intro c
      apply imp_congr_right
      intro _
      constructor
      · rintro ⟨z, hz, hne⟩
        refine ⟨(z.1.val.val, !z.2), ⟨z, hz, rfl⟩, ?_⟩
        cases ha : a z.1.val.val <;> cases hb : z.2 <;> simp_all
      · rintro ⟨_, ⟨z, hz, rfl⟩, heq⟩
        refine ⟨z, hz, ?_⟩
        cases ha : a z.1.val.val <;> cases hb : z.2 <;> simp_all
    · rw [← heval, hD]
      simp only [formSat, CNFLiteral.satisfies_def, ψ, List.mem_map]
      constructor
      · rintro ⟨d, hdD, hsat⟩
        refine ⟨d.map (fun z => (z.1.val.val, z.2)), ⟨d, hdD, rfl⟩, fun l hl => ?_⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
        exact hsat z hz
      · rintro ⟨_, ⟨d, hdD, rfl⟩, hsat⟩
        exact ⟨d, hdD, fun z hz => hsat (z.1.val.val, z.2) (List.mem_map.mpr ⟨z, hz, rfl⟩)⟩

/-! ### Razborov-style encoding and decoding of deep canonical decision trees -/

private theorem exists_branch_of_depth_ge {n : ℕ}
    (xs : List (Fin n)) (ρ : Rho n) (k : Rho n → DecisionTree (Fin n))
    (s : ℕ) (h : s ≤ (queryVars xs ρ k).depth) (hlt : xs.length < s) :
    ∃ β : List Bool, β.length = xs.length ∧
      s - xs.length ≤ (k (setPairs ρ (xs.zip β))).depth := by
  induction xs generalizing ρ s with
  | nil =>
    exact ⟨[], rfl, by simpa [queryVars, setPairs] using h⟩
  | cons x xs ih =>
    simp only [queryVars, DecisionTree.depth, List.length_cons] at h hlt
    have hmax : s - 1 ≤ max (queryVars xs (Function.update ρ x (some true)) k).depth
        (queryVars xs (Function.update ρ x (some false)) k).depth := by omega
    rcases le_max_iff.mp hmax with h1 | h0
    · obtain ⟨β, hlen, hd⟩ := ih (Function.update ρ x (some true)) (s - 1) h1 (by omega)
      refine ⟨true :: β, by simp [hlen], ?_⟩
      simpa [setPairs, Nat.sub_sub, Nat.add_comm] using hd
    · obtain ⟨β, hlen, hd⟩ := ih (Function.update ρ x (some false)) (s - 1) h0 (by omega)
      refine ⟨false :: β, by simp [hlen], ?_⟩
      simpa [setPairs, Nat.sub_sub, Nat.add_comm] using hd

private def splitBlock {k : ℕ} :
    List (Fin k × Bool × Bool) →
      List (Fin k × Bool × Bool) × List (Fin k × Bool × Bool)
  | [] => ([], [])
  | e :: rest =>
      if e.2.1 then ([e], rest)
      else
        let (hd, tl) := splitBlock rest
        (e :: hd, tl)

private def decodeAux {n k : ℕ} :
    ℕ → List (CleanTerm n) → Rho n → List (Fin k × Bool × Bool) → Rho n
  | 0, _, ρ', _ => ρ'
  | _, _, ρ', [] => ρ'
  | fuel + 1, G, ρ', e :: rest =>
      match G.find? (fun T => !termFalsified ρ' T) with
      | none => ρ'
      | some T =>
          let (blk, tl) := splitBlock (e :: rest)
          let pairs : List (Fin n × Bool) :=
            blk.filterMap fun entry =>
              (T.lits[entry.1.val]?).map fun lit => (lit.1, entry.2.2)
          let xs := pairs.map Prod.fst
          if tl.isEmpty then
            unsetVars ρ' xs
          else
            let ρ'_next := setPairs ρ' pairs
            let ρ_next := decodeAux fuel G ρ'_next tl
            unsetVars ρ_next xs

private theorem exists_advice_block {n k : ℕ} (T : CleanTerm n) (hT : T.lits.length ≤ k)
    (bs : List (Fin n × Bool)) (hsub : ∀ p ∈ bs, ∃ b', (p.1, b') ∈ T.lits) (hne : bs ≠ []) :
    ∃ blk : List (Fin k × Bool × Bool),
      blk.length = bs.length ∧
      (∀ tl, splitBlock (blk ++ tl) = (blk, tl)) ∧
      (blk.filterMap fun entry =>
        (T.lits[entry.1.val]?).map fun lit => (lit.1, entry.2.2)) = bs := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons p rest ih =>
    obtain ⟨b', hb'⟩ := hsub p List.mem_cons_self
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hb'
    let idx : Fin k := ⟨i, Nat.lt_of_lt_of_le hi hT⟩
    have hget? : T.lits[idx.val]? = some (p.1, b') := by
      simp [idx, List.getElem?_eq_getElem hi, hget]
    cases rest with
    | nil =>
      refine ⟨[(idx, true, p.2)], rfl, fun tl => rfl, ?_⟩
      simp [hget?]
    | cons q rest' =>
      obtain ⟨blk, hlen, hsplit, hfm⟩ := ih
        (fun r hr => hsub r (List.mem_cons_of_mem _ hr)) (List.cons_ne_nil q rest')
      refine ⟨(idx, false, p.2) :: blk, by simp [hlen], fun tl => ?_, ?_⟩
      · simp only [List.cons_append, splitBlock, Bool.false_eq_true, ↓reduceIte, hsplit tl]
      · simp [hget?, hfm]

private theorem exists_encoding {n k : ℕ} (G : List (CleanTerm n))
    (hwidth : ∀ T ∈ G, T.lits.length ≤ k) :
    ∀ s : ℕ, ∀ (ρ : Rho n) (fuel : ℕ),
      unsetCount ρ ≤ fuel → s ≤ (canonTreeAux fuel G ρ).depth →
      ∃ (ρ' : Rho n) (adv : List (Fin k × Bool × Bool)),
        adv.length = s ∧
        (∀ x, ρ x ≠ none → ρ' x = ρ x) ∧
        unsetCount ρ' + s = unsetCount ρ ∧
        (∀ dfuel, s ≤ dfuel → decodeAux dfuel G ρ' adv = ρ) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro ρ fuel hfuel hdepth
    cases s with
    | zero =>
      refine ⟨ρ, [], rfl, fun _ _ => rfl, by simp, fun dfuel _ => ?_⟩
      cases dfuel <;> rfl
    | succ s' =>
      cases fuel with
      | zero =>
        simp [canonTreeAux, DecisionTree.depth] at hdepth
      | succ fuel' =>
        simp only [canonTreeAux] at hdepth
        split_ifs at hdepth with hsat
        · simp [DecisionTree.depth] at hdepth
        · cases hfind : G.find? (fun T => !termFalsified ρ T) with
          | none =>
            rw [hfind] at hdepth
            simp [DecisionTree.depth] at hdepth
          | some T =>
            rw [hfind] at hdepth
            have hTF : termFalsified ρ T = false := by
              have h := List.find?_some hfind
              simpa using h
            have hTG : T ∈ G := List.mem_of_find?_eq_some hfind
            have hTS : termSatisfied ρ T = false := by
              have h := List.any_eq_false.mp (Bool.eq_false_iff.mpr hsat) T hTG
              simpa using h
            let us := unsetLits ρ T
            have hus_ne : us ≠ [] := unsetLits_ne_nil ρ T hTF hTS
            have hus_nodup : (us.map Prod.fst).Nodup := unsetLits_nodupVars ρ T
            have hus_none : ∀ p ∈ us, ρ p.1 = none := fun p hp =>
              beq_iff_eq.mp (List.mem_filter.mp hp).2
            have hus_mem : ∀ p ∈ us, p ∈ T.lits := fun p hp => (List.mem_filter.mp hp).1
            by_cases hle : s' + 1 ≤ us.length
            · -- Case A: the remaining steps finish within this single block.
              let B := us.take (s' + 1)
              have hB_len : B.length = s' + 1 := by simp [B, hle]
              have hB_sub : ∀ p ∈ B, p ∈ us := fun p hp => List.mem_of_mem_take hp
              have hB_nodup : (B.map Prod.fst).Nodup :=
                hus_nodup.sublist ((List.take_sublist (s' + 1) us).map Prod.fst)
              have hB_none : ∀ p ∈ B, ρ p.1 = none := fun p hp => hus_none p (hB_sub p hp)
              obtain ⟨blk, hblk_len, hblk_split, hblk_fm⟩ := exists_advice_block T (hwidth T hTG) B
                (fun p hp => ⟨p.2, hus_mem p (hB_sub p hp)⟩)
                (by intro h; simp [h] at hB_len)
              let ρ' := setPairs ρ B
              have hext : ∀ x, ρ x ≠ none → ρ' x = ρ x := by
                intro x hx
                apply setPairs_apply_of_not_mem
                intro hmem
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
                exact hx (hB_none p hp)
              have hnotf : termFalsified ρ' T = false := by
                rw [termFalsified, List.any_eq_false]
                intro l hl
                simp only [beq_iff_eq]
                by_cases hlm : l.1 ∈ B.map Prod.fst
                · obtain ⟨p, hpB, hp1⟩ := List.mem_map.mp hlm
                  have hpT : p ∈ T.lits := hus_mem p (hB_sub p hpB)
                  have hpeq : p = l := by
                    have hTn : T.lits.Nodup := List.Nodup.of_map Prod.fst T.nodupVars
                    exact ((List.nodup_map_iff_inj_on hTn).mp T.nodupVars) p hpT l hl hp1
                  subst hpeq
                  dsimp only [ρ']
                  rw [setPairs_apply_of_mem ρ B p.1 p.2 hB_nodup hpB]
                  simp
                · dsimp only [ρ']
                  rw [setPairs_apply_of_not_mem ρ B l.1 hlm]
                  have h := List.any_eq_false.mp hTF l hl
                  simpa using h
              refine ⟨ρ', blk, by rw [hblk_len, hB_len], hext, ?_, ?_⟩
              · rw [← hB_len]
                exact setPairs_unsetCount_of_none ρ B hB_nodup hB_none
              · intro dfuel hdfuel
                obtain ⟨d, rfl⟩ : ∃ d, dfuel = d + 1 := ⟨dfuel - 1, by omega⟩
                cases hblk_eq : blk with
                | nil => rw [hblk_eq] at hblk_len; simp at hblk_len; omega
                | cons e rest =>
                  simp only [decodeAux]
                  rw [find?_eq_of_extends_not_falsified G hfind hext hnotf]
                  have hsp : splitBlock (e :: rest) = (e :: rest, []) := by
                    simpa [hblk_eq] using hblk_split []
                  rw [hsp]
                  simp only [List.isEmpty_nil, ↓reduceIte]
                  rw [← hblk_eq, hblk_fm]
                  exact unsetVars_setPairs_eq ρ B hB_none
            · -- Case B: this complete block uses `us.length < s' + 1` steps; recurse.
              have hlt : (us.map Prod.fst).length < s' + 1 := by simpa using Nat.lt_of_not_ge hle
              obtain ⟨β, hβ_len, hbranch⟩ := exists_branch_of_depth_ge (us.map Prod.fst) ρ
                (fun ρ' => canonTreeAux fuel' G ρ') (s' + 1) hdepth hlt
              let bs := (us.map Prod.fst).zip β
              have hbs_map : bs.map Prod.fst = us.map Prod.fst :=
                List.map_fst_zip (by simp [hβ_len])
              have hbs_len : bs.length = us.length := by simp [bs, hβ_len]
              have hbs_nodup : (bs.map Prod.fst).Nodup := by rw [hbs_map]; exact hus_nodup
              have hbs_none : ∀ p ∈ bs, ρ p.1 = none := by
                intro p hp
                have hx : p.1 ∈ us.map Prod.fst := hbs_map ▸ List.mem_map_of_mem hp
                obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hx
                exact hqp ▸ hus_none q hq
              let ρ_next := setPairs ρ bs
              have huc_next : unsetCount ρ_next + us.length = unsetCount ρ := by
                rw [← hbs_len]
                exact setPairs_unsetCount_of_none ρ bs hbs_nodup hbs_none
              have hus_pos : 0 < us.length := List.length_pos_iff.mpr hus_ne
              have hs_lt : s' + 1 - us.length < s' + 1 := by omega
              obtain ⟨ρ'_rest, adv_rest, hadv_len, hext_rest, huc_rest, hdec_rest⟩ :=
                ih (s' + 1 - us.length) hs_lt ρ_next fuel' (by omega)
                  (by simpa [bs, ρ_next] using hbranch)
              let ρ' := setPairs ρ'_rest us
              have hext : ∀ x, ρ x ≠ none → ρ' x = ρ x := by
                intro x hx
                have hnx : x ∉ us.map Prod.fst := by
                  intro hmem
                  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
                  exact hx (hus_none q hq)
                have hnx' : x ∉ bs.map Prod.fst := by rwa [hbs_map]
                have hρnext : ρ_next x = ρ x := setPairs_apply_of_not_mem ρ bs x hnx'
                dsimp only [ρ']
                rw [setPairs_apply_of_not_mem ρ'_rest us x hnx,
                  hext_rest x (by rw [hρnext]; exact hx), hρnext]
              have hnotf : termFalsified ρ' T = false := by
                rw [termFalsified, List.any_eq_false]
                intro l hl
                simp only [beq_iff_eq]
                cases hρl : ρ l.1 with
                | none =>
                  have hlus : l ∈ us := List.mem_filter.mpr ⟨hl, by simp [hρl]⟩
                  dsimp only [ρ']
                  rw [setPairs_apply_of_mem ρ'_rest us l.1 l.2 hus_nodup hlus]
                  simp
                | some b =>
                  rw [hext l.1 (by simp [hρl]), hρl]
                  have h := List.any_eq_false.mp hTF l hl
                  simpa [hρl] using h
              have hrest_ne_none : ∀ p ∈ us, ρ'_rest p.1 ≠ none := by
                intro p hp
                have hpx : p.1 ∈ bs.map Prod.fst := hbs_map.symm ▸ List.mem_map_of_mem hp
                obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hpx
                have hqn : ρ_next p.1 = some q.2 := by
                  rw [← hqp]
                  exact setPairs_apply_of_mem ρ bs q.1 q.2 hbs_nodup hq
                rw [hext_rest p.1 (by simp [hqn]), hqn]
                simp
              have huc' : unsetCount ρ' = unsetCount ρ'_rest :=
                setPairs_unsetCount_of_ne_none ρ'_rest us hrest_ne_none
              obtain ⟨blk, hblk_len, hblk_split, hblk_fm⟩ :=
                exists_advice_block T (hwidth T hTG) bs
                  (fun p hp => by
                    have hx : p.1 ∈ us.map Prod.fst := hbs_map ▸ List.mem_map_of_mem hp
                    obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hx
                    exact ⟨q.2, hqp ▸ hus_mem q hq⟩)
                  (by
                    intro h
                    simp [h] at hbs_len
                    exact hus_ne (List.eq_nil_of_length_eq_zero hbs_len.symm))
              refine ⟨ρ', blk ++ adv_rest,
                by rw [List.length_append, hblk_len, hbs_len, hadv_len]; omega,
                hext, by omega, ?_⟩
              intro dfuel hdfuel
              obtain ⟨d, rfl⟩ : ∃ d, dfuel = d + 1 := ⟨dfuel - 1, by omega⟩
              cases hblk_eq : blk with
              | nil => rw [hblk_eq] at hblk_len; simp at hblk_len; omega
              | cons e rest =>
                simp only [List.cons_append, decodeAux]
                rw [find?_eq_of_extends_not_falsified G hfind hext hnotf]
                have hsp : splitBlock (e :: (rest ++ adv_rest)) = (e :: rest, adv_rest) := by
                  simpa [hblk_eq] using hblk_split adv_rest
                rw [hsp]
                have hne_adv : adv_rest.isEmpty = false := by
                  cases hadv : adv_rest with
                  | nil => rw [hadv] at hadv_len; simp at hadv_len; omega
                  | cons _ _ => rfl
                rw [hne_adv]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [← hblk_eq, hblk_fm]
                have hagree : ∀ p ∈ bs, ρ'_rest p.1 = some p.2 := by
                  intro p hp
                  have hpn : ρ_next p.1 = some p.2 :=
                    setPairs_apply_of_mem ρ bs p.1 p.2 hbs_nodup hp
                  rw [hext_rest p.1 (by simp [hpn]), hpn]
                have hrec : setPairs ρ' bs = ρ'_rest :=
                  setPairs_overwrite_eq ρ'_rest us bs hbs_map.symm hbs_nodup hagree
                rw [hrec, hdec_rest d (by omega)]
                exact unsetVars_setPairs_eq ρ bs hbs_none

private theorem card_bad_le {n k free t : ℕ} (G : List (CleanTerm n))
    (hwidth : ∀ T ∈ G, T.lits.length ≤ k) (ht : t ≤ free) :
    ((rhoSpace n free).filter (fun ρ => t ≤ (canonTree G ρ).depth)).card ≤
      (rhoSpace n (free - t)).card * (4 * k) ^ t := by
  classical
  let bad := (rhoSpace n free).filter (fun ρ => t ≤ (canonTree G ρ).depth)
  let target := (rhoSpace n (free - t)) ×ˢ
    (Finset.univ : Finset (Fin t → Fin k × Bool × Bool))
  have hex : ∀ ρ ∈ bad, ∃ p ∈ target,
      decodeAux t G p.1 (List.ofFn p.2) = ρ := by
    intro ρ hρ
    obtain ⟨hsp, hd⟩ := Finset.mem_filter.mp hρ
    have huc : unsetCount ρ = free := (mem_rhoSpace_iff ρ).mp hsp
    obtain ⟨ρ', adv, hlen, _, huc', hdec⟩ :=
      exists_encoding G hwidth t ρ (unsetCount ρ) le_rfl hd
    let f : Fin t → Fin k × Bool × Bool := fun i => adv[i.val]'(by omega)
    have hofFn : List.ofFn f = adv :=
      List.ext_getElem (by simp [hlen]) (by intro i h1 h2; simp [f])
    refine ⟨(ρ', f), Finset.mem_product.mpr ⟨(mem_rhoSpace_iff ρ').mpr (by omega),
      Finset.mem_univ _⟩, ?_⟩
    rw [hofFn]
    exact hdec t le_rfl
  choose g hg_mem hg_dec using hex
  let enc : {ρ : Rho n // ρ ∈ bad} → {p // p ∈ target} :=
    fun ⟨ρ, hρ⟩ => ⟨g ρ hρ, hg_mem ρ hρ⟩
  have hinj : Function.Injective enc := by
    rintro ⟨ρ1, h1⟩ ⟨ρ2, h2⟩ heq
    apply Subtype.ext
    change ρ1 = ρ2
    have hval : g ρ1 h1 = g ρ2 h2 := congrArg Subtype.val heq
    rw [← hg_dec ρ1 h1, ← hg_dec ρ2 h2, hval]
  have hle : bad.card ≤ target.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective enc hinj
  have htcard : target.card = (rhoSpace n (free - t)).card * (4 * k) ^ t := by
    simp only [target, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  exact hle.trans (le_of_eq htcard)

/-! ### Cardinality of `rhoSpace` and the binomial ratio bound -/

private theorem card_rhoSpace (n m : ℕ) :
    (rhoSpace n m).card = n.choose m * 2 ^ (n - m) := by
  classical
  have hmaps : ∀ ρ ∈ rhoSpace n m, unsetFinset ρ ∈ Finset.univ.powersetCard m := by
    intro ρ hρ
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, (mem_rhoSpace_iff ρ).mp hρ⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ s ∈ Finset.univ.powersetCard m,
      ((rhoSpace n m).filter (fun ρ => unsetFinset ρ = s)).card = 2 ^ (n - m) := by
    intro s hs
    have hscard : s.card = m := (Finset.mem_powersetCard.mp hs).2
    let e : {ρ : Rho n // ρ ∈ (rhoSpace n m).filter (fun ρ => unsetFinset ρ = s)} ≃
        ({i : Fin n // i ∉ s} → Bool) :=
      { toFun := fun ⟨ρ, _⟩ ⟨i, _⟩ => (ρ i).getD false
        invFun := fun f =>
          ⟨fun i => if hi : i ∈ s then none else some (f ⟨i, hi⟩), by
            have hunset :
                unsetFinset (fun i : Fin n => if hi : i ∈ s then none else some (f ⟨i, hi⟩)) =
                  s := by
              ext i
              by_cases hi : i ∈ s <;> simp [unsetFinset, hi]
            rw [Finset.mem_filter, mem_rhoSpace_iff]
            exact ⟨by simp [unsetCount, hunset, hscard], hunset⟩⟩
        left_inv := by
          rintro ⟨ρ, hρ⟩
          apply Subtype.ext
          funext i
          have hunset : unsetFinset ρ = s := (Finset.mem_filter.mp hρ).2
          by_cases hi : i ∈ s
          · have hnone : ρ i = none := by
              have : i ∈ unsetFinset ρ := hunset.symm ▸ hi
              exact (Finset.mem_filter.mp this).2
            simp [hi, hnone]
          · have hne : ρ i ≠ none := by
              intro hnone
              have : i ∈ unsetFinset ρ := by simp [unsetFinset, hnone]
              exact hi (hunset ▸ this)
            cases hρi : ρ i with
            | none => exact absurd hρi hne
            | some b => simp [hi, hρi]
        right_inv := by
          intro f
          funext ⟨i, hi⟩
          simp [hi] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
    congr 1
    have hcompl : Fintype.card {i : Fin n // i ∉ s} = (Finset.univ \ s).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
          invFun := fun ⟨i, hi⟩ => ⟨i, (Finset.mem_sdiff.mp hi).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hscard]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private theorem choose_ratio_step {n free m : ℕ} (hm1 : 1 ≤ m) (hmf : m ≤ free) (hfn : free < n) :
    (n.choose (m - 1) : ℝ) * ((n - free : ℕ) : ℝ) < (n.choose m : ℝ) * (free : ℝ) := by
  have h1 : n.choose m * m = n.choose (m - 1) * (n - (m - 1)) := by
    have h := Nat.choose_succ_right_eq n (m - 1)
    rwa [Nat.sub_add_cancel hm1] at h
  have h1R : (n.choose m : ℝ) * (m : ℝ) = (n.choose (m - 1) : ℝ) * ((n - (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast h1
  have hpos : (0 : ℝ) < (n.choose (m - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m - 1 ≤ n)
  have hlt : ((n - free : ℕ) : ℝ) < ((n - (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast (show n - free < n - (m - 1) by omega)
  have hle : (m : ℝ) ≤ (free : ℝ) := by exact_mod_cast hmf
  have hcm : (0 : ℝ) ≤ (n.choose m : ℝ) := Nat.cast_nonneg _
  calc (n.choose (m - 1) : ℝ) * ((n - free : ℕ) : ℝ)
      < (n.choose (m - 1) : ℝ) * ((n - (m - 1) : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_left hlt hpos
    _ = (n.choose m : ℝ) * (m : ℝ) := h1R.symm
    _ ≤ (n.choose m : ℝ) * (free : ℝ) := mul_le_mul_of_nonneg_left hle hcm

private theorem choose_ratio_pow_lt {n free t : ℕ} (ht : 1 ≤ t) (htf : t ≤ free) (hfn : free < n) :
    (n.choose (free - t) : ℝ) * ((n - free : ℕ) : ℝ) ^ t <
      (n.choose free : ℝ) * (free : ℝ) ^ t := by
  induction t with
  | zero => omega
  | succ t' ih =>
    cases t' with
    | zero =>
      simpa using choose_ratio_step (by omega) le_rfl hfn
    | succ t'' =>
      have hih := ih (by omega) (by omega)
      have hstep := choose_ratio_step (n := n) (free := free) (m := free - (t'' + 1))
        (by omega) (by omega) hfn
      have hsub : free - (t'' + 1) - 1 = free - (t'' + 1 + 1) := by omega
      rw [hsub] at hstep
      have hnf_pos : (0 : ℝ) < ((n - free : ℕ) : ℝ) ^ (t'' + 1) := by
        have : (0 : ℝ) < ((n - free : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - free by omega)
        positivity
      have hfree_pos : (0 : ℝ) < (free : ℝ) := by exact_mod_cast (show 0 < free by omega)
      calc (n.choose (free - (t'' + 1 + 1)) : ℝ) * ((n - free : ℕ) : ℝ) ^ (t'' + 1 + 1)
          = ((n.choose (free - (t'' + 1 + 1)) : ℝ) * ((n - free : ℕ) : ℝ)) *
              ((n - free : ℕ) : ℝ) ^ (t'' + 1) := by ring
        _ < ((n.choose (free - (t'' + 1)) : ℝ) * (free : ℝ)) *
              ((n - free : ℕ) : ℝ) ^ (t'' + 1) := mul_lt_mul_of_pos_right hstep hnf_pos
        _ = (free : ℝ) * ((n.choose (free - (t'' + 1)) : ℝ) *
              ((n - free : ℕ) : ℝ) ^ (t'' + 1)) := by ring
        _ < (free : ℝ) * ((n.choose free : ℝ) * (free : ℝ) ^ (t'' + 1)) :=
            mul_lt_mul_of_pos_left hih hfree_pos
        _ = (n.choose free : ℝ) * (free : ℝ) ^ (t'' + 1 + 1) := by ring

private theorem rhoSpace_ratio_lt {n k t free : ℕ} {p : ℝ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) (htf : t ≤ free)
    (hp : 0 < p) (hp' : p < 1 / 5) (hfree : p * n = free) :
    ((rhoSpace n (free - t)).card : ℝ) * (4 * (k : ℝ)) ^ t <
      ((rhoSpace n free).card : ℝ) * (10 * p * (k : ℝ)) ^ t := by
  have hfree_pos : (0 : ℝ) < (free : ℝ) := by exact_mod_cast (show 0 < free by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hfn_R : (free : ℝ) < (n : ℝ) := by nlinarith
  have hfn : free < n := by exact_mod_cast hfn_R
  have hnf_eq : ((n - free : ℕ) : ℝ) = (1 - p) * (n : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hfn)]
    linarith
  have hchoose := choose_ratio_pow_lt ht htf hfn
  rw [hnf_eq, ← hfree, mul_pow, mul_pow] at hchoose
  have hnt_pos : (0 : ℝ) < (n : ℝ) ^ t := by positivity
  have hcp : (n.choose (free - t) : ℝ) * (1 - p) ^ t < (n.choose free : ℝ) * p ^ t := by
    nlinarith [hchoose]
  have h45 : (4 / 5 : ℝ) ^ t ≤ (1 - p) ^ t :=
    pow_le_pow_left₀ (by norm_num) (by linarith) t
  have h45_lt : (n.choose (free - t) : ℝ) * (4 / 5 : ℝ) ^ t < (n.choose free : ℝ) * p ^ t :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left h45 (Nat.cast_nonneg _)) hcp
  rw [card_rhoSpace n (free - t), card_rhoSpace n free]
  have hexp : n - (free - t) = (n - free) + t := by omega
  rw [hexp, pow_add]
  push_cast
  have hfac_pos :
      (0 : ℝ) < (2 : ℝ) ^ (n - free) * (2 : ℝ) ^ t * (4 * (k : ℝ)) ^ t * (5 / 4 : ℝ) ^ t := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    positivity
  have hmul := mul_lt_mul_of_pos_right h45_lt hfac_pos
  have hlhs : (n.choose (free - t) : ℝ) * (4 / 5 : ℝ) ^ t *
      ((2 : ℝ) ^ (n - free) * (2 : ℝ) ^ t * (4 * (k : ℝ)) ^ t * (5 / 4 : ℝ) ^ t) =
      (n.choose (free - t) : ℝ) * ((2 : ℝ) ^ (n - free) * (2 : ℝ) ^ t) * (4 * (k : ℝ)) ^ t := by
    have h1 : (4 / 5 : ℝ) ^ t * (5 / 4 : ℝ) ^ t = 1 := by rw [← mul_pow]; norm_num
    calc (n.choose (free - t) : ℝ) * (4 / 5 : ℝ) ^ t *
          ((2 : ℝ) ^ (n - free) * (2 : ℝ) ^ t * (4 * (k : ℝ)) ^ t * (5 / 4 : ℝ) ^ t)
        = (n.choose (free - t) : ℝ) * ((2 : ℝ) ^ (n - free) * (2 : ℝ) ^ t) * (4 * (k : ℝ)) ^ t *
          ((4 / 5 : ℝ) ^ t * (5 / 4 : ℝ) ^ t) := by ring
      _ = _ := by rw [h1, mul_one]
  have hrhs : (n.choose free : ℝ) * p ^ t *
      ((2 : ℝ) ^ (n - free) * (2 : ℝ) ^ t * (4 * (k : ℝ)) ^ t * (5 / 4 : ℝ) ^ t) =
      (n.choose free : ℝ) * (2 : ℝ) ^ (n - free) * (10 * p * (k : ℝ)) ^ t := by
    have h10 : p ^ t * ((2 : ℝ) ^ t * (4 * (k : ℝ)) ^ t * (5 / 4 : ℝ) ^ t) =
        (10 * p * (k : ℝ)) ^ t := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      ring
    calc (n.choose free : ℝ) * p ^ t *
          ((2 : ℝ) ^ (n - free) * (2 : ℝ) ^ t * (4 * (k : ℝ)) ^ t * (5 / 4 : ℝ) ^ t)
        = (n.choose free : ℝ) * (2 : ℝ) ^ (n - free) *
          (p ^ t * ((2 : ℝ) ^ t * (4 * (k : ℝ)) ^ t * (5 / 4 : ℝ) ^ t)) := by ring
      _ = _ := by rw [h10]
  linarith

/-! ### Main theorem -/

private theorem hastad_switching_lemma_dnf {n k t free : ℕ} (F : DNF) (p : ℝ)
    (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hvars : ∀ T ∈ F, ∀ l ∈ T, l.1 < n) (hwidth : ∀ T ∈ F, T.length ≤ k)
    (hp : 0 < p) (hp' : p < 1 / 5) (hfree : p * n = free) :
    1 - (10 * p * k) ^ t < rhoProb n free (fun ρ =>
      ∃ (φ : CNF) (ψ : DNF),
        (∀ clause ∈ φ, clause.length ≤ t ∧ ∀ l ∈ clause, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
        (∀ term ∈ ψ, term.length ≤ t ∧ ∀ l ∈ term, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
        ∀ a, (formSat ((CKForm.dnf F).restrictRho ρ) a ↔ formSat (.cnf φ) a) ∧
          (formSat ((CKForm.dnf F).restrictRho ρ) a ↔ formSat (.dnf ψ) a)) := by
  classical
  let good : Rho n → Prop := fun ρ =>
    ∃ (φ : CNF) (ψ : DNF),
      (∀ clause ∈ φ, clause.length ≤ t ∧ ∀ l ∈ clause, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
      (∀ term ∈ ψ, term.length ≤ t ∧ ∀ l ∈ term, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
      ∀ a, (formSat ((CKForm.dnf F).restrictRho ρ) a ↔ formSat (.cnf φ) a) ∧
        (formSat ((CKForm.dnf F).restrictRho ρ) a ↔ formSat (.dnf ψ) a)
  have hfn_le : free ≤ n := by
    have : (free : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hcard_pos : (0 : ℝ) < ((rhoSpace n free).card : ℝ) := by
    rw [card_rhoSpace n free]
    have hc : 0 < n.choose free := Nat.choose_pos hfn_le
    positivity
  let G := cleanDNF F hvars
  have hG_width : ∀ T ∈ G, T.lits.length ≤ k := cleanDNF_length_le F hvars hwidth
  have hsub_good : ∀ ρ ∈ rhoSpace n free, (canonTree G ρ).depth ≤ t → good ρ :=
    fun ρ _ hd => exists_cnf_dnf_of_canonTree_depth_le F hvars ρ hd
  unfold rhoProb
  by_cases htf : t ≤ free
  · have hbad_sub : (rhoSpace n free).filter (fun ρ => ¬ good ρ) ⊆
        (rhoSpace n free).filter (fun ρ => t ≤ (canonTree G ρ).depth) := by
      intro ρ hρ
      obtain ⟨hsp, hng⟩ := Finset.mem_filter.mp hρ
      refine Finset.mem_filter.mpr ⟨hsp, ?_⟩
      by_contra hlt
      exact hng (hsub_good ρ hsp (by omega))
    have hbad_le : (((rhoSpace n free).filter (fun ρ => ¬ good ρ)).card : ℝ) ≤
        ((rhoSpace n (free - t)).card : ℝ) * (4 * (k : ℝ)) ^ t := by
      have h1 : ((rhoSpace n free).filter (fun ρ => ¬ good ρ)).card ≤
          ((rhoSpace n free).filter (fun ρ => t ≤ (canonTree G ρ).depth)).card :=
        Finset.card_le_card hbad_sub
      have h2 := card_bad_le G hG_width htf
      have h3 : ((rhoSpace n free).filter (fun ρ => ¬ good ρ)).card ≤
          (rhoSpace n (free - t)).card * (4 * k) ^ t := h1.trans h2
      exact_mod_cast h3
    have hbad_lt : (((rhoSpace n free).filter (fun ρ => ¬ good ρ)).card : ℝ) <
        ((rhoSpace n free).card : ℝ) * (10 * p * (k : ℝ)) ^ t :=
      lt_of_le_of_lt hbad_le (rhoSpace_ratio_lt hk ht htf hp hp' hfree)
    have hsplit : (((rhoSpace n free).filter good).card : ℝ) +
        (((rhoSpace n free).filter (fun ρ => ¬ good ρ)).card : ℝ) =
        ((rhoSpace n free).card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := rhoSpace n free) good
    rw [lt_div_iff₀ hcard_pos]
    nlinarith
  · have hall : (rhoSpace n free).filter good = rhoSpace n free := by
      rw [Finset.filter_eq_self]
      intro ρ hρ
      apply hsub_good ρ hρ
      have hd := canonTreeAux_depth_le_unsetCount (unsetCount ρ) G ρ le_rfl
      have huc := (mem_rhoSpace_iff ρ).mp hρ
      change (canonTreeAux (unsetCount ρ) G ρ).depth ≤ t
      omega
    have hprob1 :
        ((((rhoSpace n free).filter good).card : ℝ) / ((rhoSpace n free).card : ℝ)) = 1 := by
      rw [hall, div_self (ne_of_gt hcard_pos)]
    have hpk_pos : (0 : ℝ) < (10 * p * (k : ℝ)) ^ t := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      positivity
    linarith

/-- **Håstad's switching lemma for fixed-size restrictions.** Let $F$ be a CNF or DNF on $n$
variables of width at most $k\ge1$. Given $0<p<1/5$ with $pn$ integral, keep exactly $pn$
uniformly chosen variables free and independently assign a fair bit to each other variable.
For each integer $t\ge1$, with probability strictly greater than $1-(10pk)^t$, the restricted
function has both a width-at-most-$t$ CNF and a width-at-most-$t$ DNF on the free variables.

Source: R. Williams, *CS294-152: Lower Bounds*, MIT (2018), [lecture notes on the AC0 switching
lemma](https://people.csail.mit.edu/rrw/cs294-2018/ac0-switching-lemma.txt), the sections on
shrinking depth (the switching lemma) and on its proof (the positive-width convention). -/
public theorem hastad_switching_lemma {n k t free : ℕ} (F : CKForm) (p : ℝ)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hvars : F.InVars n) (hwidth : F.WidthLE k)
    (hp : 0 < p) (hp' : p < 1 / 5) (hfree : p * n = free) :
    let satisfies : CKForm → (ℕ → Bool) → Prop
      | .cnf φ, a => CNF.Satisfies a φ
      | .dnf ψ, a => ∃ term ∈ ψ, ∀ l ∈ term, CNFLiteral.Satisfies a l
    1 - (10 * p * k) ^ t < rhoProb n free (fun ρ =>
      ∃ (φ : CNF) (ψ : DNF),
        (∀ clause ∈ φ, clause.length ≤ t ∧ ∀ l ∈ clause, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
        (∀ term ∈ ψ, term.length ≤ t ∧ ∀ l ∈ term, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
        ∀ a, (satisfies (F.restrictRho ρ) a ↔ satisfies (.cnf φ) a) ∧
          (satisfies (F.restrictRho ρ) a ↔ satisfies (.dnf ψ) a)) := by
  cases F with
  | dnf F =>
    exact hastad_switching_lemma_dnf F p hk ht hvars hwidth hp hp' hfree
  | cnf φ =>
    have hvars' : ∀ T ∈ flipForm φ, ∀ l ∈ T, l.1 < n := by
      intro T hT l hl
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hT
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
      exact hvars m.1 (CNF.mem_vars.mpr ⟨C, hC, m.2, hm⟩)
    have hwidth' : ∀ T ∈ flipForm φ, T.length ≤ k := by
      intro T hT
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hT
      simpa [flipClause] using hwidth C hC
    have hdnf := hastad_switching_lemma_dnf (flipForm φ) p hk ht hvars' hwidth' hp hp' hfree
    have hpred : (fun ρ : Rho n =>
        ∃ (φ' : CNF) (ψ' : DNF),
          (∀ clause ∈ φ', clause.length ≤ t ∧ ∀ l ∈ clause, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
          (∀ term ∈ ψ', term.length ≤ t ∧ ∀ l ∈ term, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
          ∀ a, (formSat ((CKForm.dnf (flipForm φ)).restrictRho ρ) a ↔ formSat (.cnf φ') a) ∧
            (formSat ((CKForm.dnf (flipForm φ)).restrictRho ρ) a ↔ formSat (.dnf ψ') a)) =
        (fun ρ : Rho n =>
        ∃ (φ' : CNF) (ψ' : DNF),
          (∀ clause ∈ φ', clause.length ≤ t ∧ ∀ l ∈ clause, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
          (∀ term ∈ ψ', term.length ≤ t ∧ ∀ l ∈ term, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
          ∀ a, (formSat ((CKForm.cnf φ).restrictRho ρ) a ↔ formSat (.cnf φ') a) ∧
            (formSat ((CKForm.cnf φ).restrictRho ρ) a ↔ formSat (.dnf ψ') a)) := by
      funext ρ
      apply propext
      have hflip : ∀ (A B : CKForm),
          (∀ a, formSat (A.restrictRho ρ) a ↔ ¬ formSat (B.restrictRho ρ) a) →
          (∃ (φ' : CNF) (ψ' : DNF),
            (∀ clause ∈ φ', clause.length ≤ t ∧ ∀ l ∈ clause, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
            (∀ term ∈ ψ', term.length ≤ t ∧ ∀ l ∈ term, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
            ∀ a, (formSat (A.restrictRho ρ) a ↔ formSat (.cnf φ') a) ∧
              (formSat (A.restrictRho ρ) a ↔ formSat (.dnf ψ') a)) →
          (∃ (φ' : CNF) (ψ' : DNF),
            (∀ clause ∈ φ', clause.length ≤ t ∧ ∀ l ∈ clause, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
            (∀ term ∈ ψ', term.length ≤ t ∧ ∀ l ∈ term, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
            ∀ a, (formSat (B.restrictRho ρ) a ↔ formSat (.cnf φ') a) ∧
              (formSat (B.restrictRho ρ) a ↔ formSat (.dnf ψ') a)) := by
        rintro A B hAB ⟨φ', ψ', hφ', hψ', hsat⟩
        refine ⟨flipForm ψ', flipForm φ', ?_, ?_, ?_⟩
        · intro clause hclause
          obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hclause
          refine ⟨by simpa [flipClause] using (hψ' T hT).1, fun l hl => ?_⟩
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
          exact (hψ' T hT).2 m hm
        · intro term hterm
          obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hterm
          refine ⟨by simpa [flipClause] using (hφ' C hC).1, fun l hl => ?_⟩
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
          exact (hφ' C hC).2 m hm
        · intro a
          have h1 := hAB a
          have h2 := formSat_flipForm_iff (flipForm ψ') a
          rw [flipForm_involutive] at h2
          have h3 := formSat_flipForm_iff φ' a
          have ⟨hA, hB⟩ := hsat a
          exact ⟨by tauto, by tauto⟩
      exact ⟨hflip _ _ (fun a => by rw [cnf_restrictRho_sat_iff ρ φ a, not_not]),
        hflip _ _ (fun a => cnf_restrictRho_sat_iff ρ φ a)⟩
    change 1 - (10 * p * k) ^ t < rhoProb n free (fun ρ =>
      ∃ (φ' : CNF) (ψ' : DNF),
        (∀ clause ∈ φ', clause.length ≤ t ∧ ∀ l ∈ clause, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
        (∀ term ∈ ψ', term.length ≤ t ∧ ∀ l ∈ term, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
        ∀ a, (formSat ((CKForm.cnf φ).restrictRho ρ) a ↔ formSat (.cnf φ') a) ∧
          (formSat ((CKForm.cnf φ).restrictRho ρ) a ↔ formSat (.dnf ψ') a))
    rw [← hpred]
    exact hdnf

end Cslib.ExtendedSwitchingLemmaWanted
