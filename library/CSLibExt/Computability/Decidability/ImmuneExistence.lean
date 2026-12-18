/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.SpecialSets
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-!
# Existence of an immune set

There are only countably many recursively enumerable sets `W_0, W_1, …`. Choose, for every
infinite `W_e`, one element `x_e > 2 e` of it, and let `P` be the complement of the set of chosen
elements. Every infinite recursively enumerable set meets the chosen elements, so `P` contains
no infinite recursively enumerable subset. Since `x_i > 2 i`, at most `e` of the `2 e + 1` numbers
up to `2 e` are chosen, so `P` is infinite.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Ch. I, §5.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.ImmuneSetExistenceWanted

open Cslib.Decidability

/-- Every recursively enumerable set of naturals is one of the sets `W_e`. -/
private theorem exists_enumRE_of_rePred {A : ℕ → Prop} (hA : REPred A) :
    ∃ e, ∀ n, enumRE e n ↔ A n := by
  have hRE' : Partrec (fun a : ℕ ↦ Part.assert (A a) (fun _ ↦ Part.some ())) := hA
  have hf' : Partrec (fun a : ℕ ↦
      (Part.assert (A a) (fun _ ↦ Part.some ())).map (fun _ ↦ (0 : ℕ))) :=
    hRE'.map (Computable.const (0 : ℕ)).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hf')
  refine ⟨Encodable.encode c, fun n ↦ ?_⟩
  change (Nat.Partrec.Code.eval
    (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode c)) n).Dom ↔ A n
  rw [Denumerable.ofNat_encode, hc]
  change ((Part.assert (A n) (fun _ ↦ Part.some ())).map (fun _ ↦ (0 : ℕ))).Dom ↔ A n
  rw [Part.map_Dom]
  constructor
  · intro hDom
    obtain ⟨z, hz⟩ := Part.dom_iff_mem.1 hDom
    obtain ⟨h, -⟩ := Part.mem_assert_iff.1 hz
    exact h
  · intro h
    exact Part.dom_iff_mem.2 ⟨(), Part.mem_assert h (Part.mem_some_iff.2 rfl)⟩

/-- **An immune set exists**: there is an infinite set with no infinite RE
subset, by a finite-injury priority construction (in fact every simple
set's complement is immune). Source: Soare, *Recursively Enumerable Sets
and Degrees*, Ch. I, §5; Rogers, *Theory of Recursive Functions and
Effective Computability*, §8.5. -/
theorem immune_exists : ∃ P : ℕ → Prop, Cslib.Decidability.Immune P := by
  classical
  -- A chosen element above `2 e` for each infinite `W_e`.
  have hchoice : ∀ e : ℕ, ∃ x : ℕ, Set.Infinite {n | enumRE e n} → enumRE e x ∧ 2 * e < x := by
    intro e
    by_cases h : Set.Infinite {n | enumRE e n}
    · obtain ⟨x, hx, hxe⟩ := Set.Infinite.exists_gt h (2 * e)
      exact ⟨x, fun _ => ⟨hx, hxe⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose x hx using hchoice
  -- The chosen elements.
  let X : Set ℕ := {n | ∃ e, Set.Infinite {m | enumRE e m} ∧ x e = n}
  refine ⟨fun n => n ∉ X, ?_, ?_⟩
  · -- Infinitely many numbers are not chosen.
    have hcount : ∀ e : ℕ, (((Finset.range (2 * e + 1)).filter (fun n => n ∈ X)).card ≤ e) := by
      intro e
      have hsub : (Finset.range (2 * e + 1)).filter (fun n => n ∈ X) ⊆
          (Finset.range e).image x := by
        intro n hn
        obtain ⟨hnr, ⟨i, hi, rfl⟩⟩ := Finset.mem_filter.mp hn
        have hlt := (hx i hi).2
        rw [Finset.mem_range] at hnr
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    intro hfin
    obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ n, n ∉ X → n < c := by
      obtain ⟨c, hc⟩ := Set.Finite.bddAbove (s := {n | n ∉ X}) hfin
      exact ⟨c + 1, fun n hn => Nat.lt_succ_of_le (hc hn)⟩
    have hge : 2 * c + 1 - c ≤ (((Finset.range (2 * c + 1)).filter (fun n => n ∈ X)).card) := by
      have hnot : (Finset.range (2 * c + 1)).filter (fun n => n ∉ X) ⊆ Finset.range c := by
        intro n hn
        obtain ⟨-, hnX⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_range.mpr (hc n hnX)
      have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * c + 1))
        (fun n => n ∈ X)
      have h1 := Finset.card_le_card hnot
      simp only [Finset.card_range] at hsplit h1
      omega
    have := hcount c
    omega
  · -- Every recursively enumerable subset is finite.
    intro A hA hAP
    obtain ⟨e, he⟩ := exists_enumRE_of_rePred hA
    by_contra hinf
    have hinf' : Set.Infinite {m | enumRE e m} := by
      have : {m | enumRE e m} = {n | A n} := Set.ext fun n => he n
      rw [this]
      exact hinf
    obtain ⟨hxe, -⟩ := hx e hinf'
    exact hAP _ ((he _).mp hxe) ⟨e, hinf', rfl⟩

end Cslib.ImmuneSetExistenceWanted
