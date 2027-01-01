/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.SpeculativeNoninterference.Noninterference

/-! Tests for the μASM policy and the distinction between missing and completed traces. -/

namespace Cslib.Security.MuASM.Tests

variable {R : Type*} (p : Program R) (O : PredictionOracle R)

-- When the ordinary trace function is available, compare it directly and check each kind
-- of public location separately.
example (P : Finset (Reg R ⊕ ℕ)) (term : p.Terminates) :
    p.SpeculativeNoninterference O P ↔
      ∀ (σ σ' : Config R) (i : σ.Initial) (i' : σ'.Initial),
        (∀ r, Sum.inl r ∈ P → σ.read r = σ'.read r) →
        (∀ n, Sum.inr n ∈ P → σ.mem n = σ'.mem n) →
        p.trace term σ i = p.trace term σ' i' → p.specTrace O σ = p.specTrace O σ' := by
  constructor
  · intro h σ σ' i i' regs mem equal
    obtain ⟨s, hs⟩ := (p.trace_eq_iff term σ i _).mp equal
    obtain ⟨s', hs'⟩ := (p.trace_eq_iff term σ' i' _).mp rfl
    apply h hs hs'
    rintro (r | n) hx
    · exact regs r hx
    · exact mem n hx
  · intro h σ σ' τ s s' hs hs' agree
    have left := (p.trace_eq_iff term σ hs.1 τ).mpr ⟨s, hs⟩
    have right := (p.trace_eq_iff term σ' hs'.1 τ).mpr ⟨s', hs'⟩
    exact h σ σ' hs.1 hs'.1 (fun r hr => agree hr) (fun n hn => agree hn)
      (left.trans right.symm)

-- With no public locations, even completion alone must agree for a shared ordinary trace.
example (h : p.SpeculativeNoninterference O ∅) {σ σ' s s' : Config R} {τ : List Observation}
    (hs : (σ, τ, s) ∈ p.runs) (hs' : (σ', τ, s') ∈ p.runs)
    (complete : ∃ t f, (σ, t, f) ∈ p.specRuns O) : ∃ t f, (σ', t, f) ∈ p.specRuns O := by
  have equal := h hs hs' (by simp)
  by_contra missing
  simp [Program.specTrace, complete, missing] at equal

end Cslib.Security.MuASM.Tests
