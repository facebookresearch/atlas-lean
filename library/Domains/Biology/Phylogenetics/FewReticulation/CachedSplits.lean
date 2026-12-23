/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.PackedSplits

/-!
# A bottom-up table for the split recurrence

A legal unary head and each side of a split use strict subwords. Computing a component in
increasing mask order thus visits each of its subsets just once, including when many labelled
splits use the same subtree count.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalFast

open NormalCoreCensus NormalForestCensus

private theorem below_iff {s t : Word} : s &&& t = s ↔ decode s ⊆ decode t := by
  rw [← decode_inj.eq_iff, decode_meet, Finset.inter_eq_left]

private theorem below_lt {s t : Word} (h : decode s ⊂ decode t) : s.val < t.val := by
  have sm := below_iff.mpr (le_of_lt h)
  have le := Nat.and_le_right (n := s.val) (m := t.val)
  rw [← Fin.and_val s t, sm] at le
  exact lt_of_le_of_ne le fun e => (ne_of_lt h) (congrArg decode (Fin.ext e))

private theorem node_congr (x : ℕ) (ban : Mark 3 → Word) (s : Word) {f g : Word → ℕ}
    (agree : ∀ t, decode t ⊂ decode s → f t = g t) : node x ban s f = node x ban s g := by
  unfold node
  congr 1
  · congr 2
    apply List.map_congr_left
    intro a ha
    have mem : a ∈ decode s := List.mem_toFinset.mpr ha
    have ss : decode (minus s (oneBit a)) ⊂ decode s := by
      rw [decode_minus, decode_single, Finset.sdiff_singleton_eq_erase]
      exact Finset.erase_ssubset mem
    simp only [agree _ ss]
  · congr 1
    apply List.map_congr_left
    intro t ht
    obtain ⟨hs, ne, right⟩ := Finset.mem_filter.mp (mem_subwords.mp ht)
    have sub := Finset.mem_powerset.mp hs
    have left : decode t ⊂ decode s := Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq => by
      rw [eq, Finset.sdiff_self] at right
      exact Finset.not_nonempty_empty right⟩
    have comp : decode (minus s t) ⊂ decode s := by
      rw [decode_minus]
      exact Finset.sdiff_ssubset sub ne
    rw [agree t left, agree _ comp]

private def target (x : ℕ) (ban : Mark 3 → Word) (s : Word) :=
  evaluate x ban (decode s).card s

private theorem stable (x : ℕ) (ban : Mark 3 → Word) {s : Word} {d : ℕ} (h : (decode s).card ≤ d) :
    evaluate x ban d s = target x ban s := by
  classical
  simp only [target, evaluate_eq, ← tally_correct x _ d _ h,
    ← tally_correct x _ (decode s).card _ (le_refl _)]
  congr 1
  ext t
  rw [enumerate_correct h, enumerate_correct (le_refl _)]

private theorem fixed (x : ℕ) (ban : Mark 3 → Word) (s : Word) :
    target x ban s = node x ban s (target x ban) := by
  rw [← stable x ban (Nat.le_succ (decode s).card), evaluate]
  apply node_congr
  intro t ht
  exact stable x ban (Finset.card_le_card (le_of_lt ht))

/-- Cache the values for masks below `n` in ascending order. Skip masks not used in `top`. -/
def cache (x : ℕ) (ban : Mark 3 → Word) (top : Word) : ℕ → Array ℕ
  | 0 => #[]
  | n+1 =>
    let prev := cache x ban top n
    let s := Fin.ofNat 64 n
    prev.push (if s &&& top = s then node x ban s (fun w => prev.getD w.val 0) else 0)

private theorem cache_size (x : ℕ) (ban : Mark 3 → Word) (top : Word) (n : ℕ) :
    (cache x ban top n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cache, Array.size_push, ih]

private theorem cached (x : ℕ) (ban : Mark 3 → Word) (top : Word) (n : ℕ) (s : Word)
    (lt : s.val < n) (sub : decode s ⊆ decode top) : (cache x ban top n).getD s.val 0 =
      target x ban s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [cache, Array.getD_eq_getD_getElem?, Array.getElem?_push, cache_size]
    by_cases eq : s.val = n
    · subst n
      have ident : Fin.ofNat 64 s.val = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
      rw [ite_eq_left rfl, Option.getD_some, ident, ite_eq_left (below_iff.mpr sub), fixed x ban s]
      apply node_congr
      intro t ht
      exact ih t (below_lt ht) ((le_of_lt ht).trans sub)
    · rw [ite_eq_right eq, ← Array.getD_eq_getD_getElem?]
      exact ih _ (by omega) sub

/-- Evaluate an optional component by fetching its last computed subword value. -/
def tabulated (x : ℕ) (ban : Mark 3 → Word) (s : Word) :=
  if s = 0 then 1 else (cache x ban s (s.val + 1)).getD s.val 0

/-- Bottom-up retrieval agrees with the optional core count, not merely its small values. -/
theorem tabulated_eq (x : ℕ) (ban : Mark 3 → Word) (s : Word) :
    tabulated x ban s = optValue x ban s := by
  simp only [tabulated, optValue, cached x ban s _ s (Nat.lt_succ_self _) (le_refl _), target]
  rw [show (decode s).card = (members s).length from List.toFinset_card_of_nodup (members_nodup _)]

end Domains.Biology.Phylogenetics.FewReticulation.NormalFast
