/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.InfinitaryRationalTm2DecidableFunctionalContinuous

/-!
# Deciding functionality and continuity on the domain

The same multi-stack machine accepts the binary identity transducer and rejects
every table with two distinct outputs on a common input. It also rejects any table
that maps the all-zero word to itself and every word of the form `0ⁿ1ω` to `1ω`.
These inputs converge to the all-zero word while the first output letter differs.
-/

namespace CSLibExtTest.TheoryOfComputation.InfinitaryRationalTm2DecidableFunctionalContinuous

open Cslib Cslib.Automata BuchiTransducer
open Computability Encodable MetaMathlibExt.TM2Recursive Turing

private def binaryIdentity : BuchiTransducer ℕ ℕ :=
  ⟨0, [0], [(0, ([0], [0]), 0), (0, ([1], [1]), 0)]⟩

private theorem binaryIdentity_eq {x y : ωSequence ℕ} (h : binaryIdentity.Realizes x y) :
    x = y := by
  obtain ⟨l, ⟨ss, hr, _⟩, hi, ho⟩ := h
  have heq : l.map Prod.fst = l.map Prod.snd := by
    apply ωSequence.ext
    intro n
    have he : ((ss n).val, l n, (ss (n + 1)).val) ∈ binaryIdentity.edges := hr.trans n
    simp only [binaryIdentity, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    change (l n).1 = (l n).2
    rcases he with h | h <;> rw [h.2.1]
  rw [heq] at hi
  exact hi.eq_of_spells ho

private theorem binaryIdentity_functional : binaryIdentity.Functional := by
  intro x y z hy hz
  exact (binaryIdentity_eq hy).symm.trans (binaryIdentity_eq hz)

private theorem binaryIdentity_continuous :
    Continuous (binaryIdentity.value binaryIdentity_functional) := by
  have h : binaryIdentity.value binaryIdentity_functional =
      (Subtype.val : binaryIdentity.domain → ωSequence ℕ) := by
    funext x
    exact (binaryIdentity_eq ((value_eq_iff binaryIdentity_functional x _).mp rfl)).symm
  rw [h]
  exact continuous_subtype_val

private def switchAt (n : ℕ) : ωSequence ℕ :=
  fun i => if i < n then 0 else 1

example : ∃ f : ℕ → ℕ, Nonempty (TM2Computable encodeNat encodeNat f) ∧
    f (encode binaryIdentity) = 1 ∧
    (∀ (t : BuchiTransducer ℕ ℕ) (x y z : ωSequence ℕ),
      t.Realizes x y → t.Realizes x z → y ≠ z → f (encode t) ≠ 1) ∧
    (∀ t : BuchiTransducer ℕ ℕ, t.Realizes (.const 0) (.const 0) →
      (∀ n, t.Realizes (switchAt n) (.const 1)) → f (encode t) ≠ 1) := by
  obtain ⟨f, hf, h⟩ := tm2Decidable_functional_continuous
  refine ⟨f, hf, (h binaryIdentity).mpr
    ⟨binaryIdentity_functional, binaryIdentity_continuous⟩, ?_, ?_⟩
  · intro t x y z hy hz hne ht
    obtain ⟨hf', _⟩ := (h t).mp ht
    exact hne (hf' hy hz)
  · intro t hz hs ha
    obtain ⟨ht, hc⟩ := (h t).mp ha
    let x : t.domain := ⟨.const 0, .const 0, hz⟩
    obtain ⟨k, hk⟩ :=
      (ωSequence.continuousAt_subtype_iff_prefix (t.value ht) x).mp hc.continuousAt 1
    let y : t.domain := ⟨switchAt k, .const 1, hs k⟩
    have hy : y.val ∈ x.val.cylinder k := by
      rw [ωSequence.cylinder_def, Set.mem_ofPred_eq]
      exact fun i hi => ite_eq_left_iff.mpr fun h => absurd hi h
    have ho := hk y hy
    rw [(value_eq_iff ht y _).mpr (hs k), (value_eq_iff ht x _).mpr hz,
      ωSequence.cylinder_def, Set.mem_ofPred_eq] at ho
    exact Nat.one_ne_zero (ho 0 Nat.zero_lt_one)

end CSLibExtTest.TheoryOfComputation.InfinitaryRationalTm2DecidableFunctionalContinuous
