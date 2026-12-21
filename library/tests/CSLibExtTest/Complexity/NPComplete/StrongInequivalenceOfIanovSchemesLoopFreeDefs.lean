/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemesLoopFreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemesLoopFree

open StrongInequivalenceOfIanovSchemes
  (IanovScheme StrongInequivalenceOfIanovSchemesInstance StrongInequivalenceOfIanovSchemesFeasible
    IsScheme step HaltsWith)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : StrongInequivalenceOfIanovSchemesInstance) :
    strongInequivalenceOfIanovSchemesLoopFreeDec (bitEncode i) = true ↔
      WellFormed i ∧ StrongInequivalenceOfIanovSchemesFeasible i := by
  simp [strongInequivalenceOfIanovSchemesLoopFreeDec, bitDecode_bitEncode]

/-- The scheme that halts at once. -/
private abbrev haltS : IanovScheme := [(2, 0, 0, 0)]

/-- The scheme `x ← f₀(x); halt`. -/
private abbrev applyS : IanovScheme := [(0, 0, 0, 0), (2, 0, 0, 0)]

/-- A scheme whose first instruction is a halt, or a test jumping back to itself, stays at its
first instruction forever. -/
private theorem iterate_stuck {D : Type} (S : IanovScheme) (F : ℕ → D → D) (P : ℕ → D → Bool)
    (x : D) (h : step S F P (0, x) = (0, x)) (n : ℕ) : (step S F P)^[n] (0, x) = (0, x) :=
  Function.iterate_fixed h n

/-- The halting scheme halts with its input only. -/
private theorem haltS_halts {D : Type} (F : ℕ → D → D) (P : ℕ → D → Bool) (x v : D) :
    HaltsWith haltS F P x v ↔ v = x := by
  constructor
  · rintro ⟨n, -, hv⟩
    rw [iterate_stuck haltS F P x rfl n] at hv
    exact hv.symm
  · rintro rfl
    exact ⟨0, rfl, rfl⟩

/-- `haltS` is a scheme. -/
private theorem haltS_isScheme (nF nP : ℕ) : IsScheme nF nP haltS :=
  ⟨by simp, fun c hc => by
    obtain rfl : c = 0 := by simpa using hc
    exact Or.inr (Or.inr rfl)⟩

/-- `applyS` is a scheme when there is at least one function. -/
private theorem applyS_isScheme (nP : ℕ) : IsScheme 1 nP applyS :=
  ⟨by simp, fun c hc => by
    change c < 2 at hc
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · exact Or.inl ⟨0, by decide, rfl, by decide⟩
    · exact Or.inr (Or.inr rfl)⟩

/-- With `f₀ = succ`, `applyS` halts with `1` on input `0` while `haltS` halts with `0`. -/
private theorem halt_apply_feasible (nP : ℕ) :
    StrongInequivalenceOfIanovSchemesFeasible (1, nP, applyS, haltS) :=
  ⟨ℕ, fun _ => Nat.succ, fun _ _ => true, 0,
    Or.inl ⟨1, 0, ⟨1, rfl, rfl⟩, (haltS_halts _ _ _ _).2 rfl, by decide⟩⟩

/-- Every `Next` arc of a scheme with no test goes forward, so such a scheme is loop-free. -/
private theorem loopFree_of_forward (S : IanovScheme) (h : ∀ c d, Next S c d → c < d) :
    LoopFree S := by
  intro c hc
  have key : ∀ {a b}, Relation.TransGen (Next S) a b → a < b := by
    intro a b hab
    induction hab with
    | single h' => exact h _ _ h'
    | tail _ h' ih => exact ih.trans (h _ _ h')
  exact lt_irrefl _ (key hc)

/-- `haltS` has no `Next` arc. -/
private theorem haltS_loopFree : LoopFree haltS :=
  loopFree_of_forward _ fun c d h => by
    rcases h with ⟨r, hr, -⟩ | ⟨r, j, k, hr, -⟩ <;>
      (match c, hr with
       | 0, hr | _ + 1, hr => simp at hr)

/-- `applyS` only falls through. -/
private theorem applyS_loopFree : LoopFree applyS :=
  loopFree_of_forward _ fun c d h => by
    rcases h with ⟨r, hr, rfl⟩ | ⟨r, j, k, hr, -⟩
    · omega
    · match c, hr with
      | 0, hr | 1, hr | _ + 2, hr => simp at hr

/-- A test jumping to itself (target `1` is instruction `0`) is a loop. -/
example : ¬ LoopFree [(1, 0, 1, 1)] :=
  fun h => h 0 (Relation.TransGen.single (Or.inr ⟨0, 1, 1, rfl, Or.inl rfl⟩))

/-- A loop-free scheme that applies `f₀` differs from halting, and the decision problem accepts
the pair. -/
example : strongInequivalenceOfIanovSchemesLoopFreeDec (bitEncode ((1, 1, applyS, haltS) :
    StrongInequivalenceOfIanovSchemesInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨⟨applyS_isScheme 1, haltS_isScheme 1 1⟩, applyS_loopFree,
    haltS_loopFree, rfl⟩, halt_apply_feasible 1⟩

/-- Two halting schemes agree on every interpretation. -/
private theorem halt_halt_infeasible :
    ¬ StrongInequivalenceOfIanovSchemesFeasible ((1, 1, haltS, haltS) :
      StrongInequivalenceOfIanovSchemesInstance) := by
  rintro ⟨D, F, P, x, ⟨v, w, hv, hw, hne⟩ | ⟨-, hn⟩ | ⟨hn, -⟩⟩
  · exact hne (((haltS_halts F P x v).1 hv).trans ((haltS_halts F P x w).1 hw).symm)
  · exact hn ⟨x, (haltS_halts F P x x).2 rfl⟩
  · exact hn ⟨x, (haltS_halts F P x x).2 rfl⟩

/-- The decision problem rejects the well-formed pair of halting schemes. -/
example : WellFormed ((1, 1, haltS, haltS) : StrongInequivalenceOfIanovSchemesInstance) ∧
    strongInequivalenceOfIanovSchemesLoopFreeDec (bitEncode ((1, 1, haltS, haltS) :
      StrongInequivalenceOfIanovSchemesInstance)) = false :=
  ⟨⟨⟨haltS_isScheme 1 1, haltS_isScheme 1 1⟩, haltS_loopFree, haltS_loopFree, rfl⟩,
    by simp [strongInequivalenceOfIanovSchemesLoopFreeDec, bitDecode_bitEncode,
      halt_halt_infeasible]⟩

/-- The second scheme must be the halting scheme: swapping the pair gives a well-formed,
inequivalent instance of the parent that the restriction rejects. -/
example : StrongInequivalenceOfIanovSchemes.WellFormed (1, 1, haltS, applyS) ∧
    StrongInequivalenceOfIanovSchemesFeasible (1, 1, haltS, applyS) ∧
    ¬ WellFormed ((1, 1, haltS, applyS) : StrongInequivalenceOfIanovSchemesInstance) :=
  ⟨⟨haltS_isScheme 1 1, applyS_isScheme 1⟩,
    ⟨ℕ, fun _ => Nat.succ, fun _ _ => true, 0,
      Or.inl ⟨0, 1, (haltS_halts _ _ _ _).2 rfl, ⟨1, rfl, rfl⟩, by decide⟩⟩,
    fun h => absurd h.2.2.2 (by decide)⟩

/-- A test looping on itself never halts, so it is inequivalent to halting in the parent, but
the restriction to loop-free schemes rejects it. -/
example : StrongInequivalenceOfIanovSchemes.WellFormed (1, 1, [(1, 0, 1, 1)], haltS) ∧
    StrongInequivalenceOfIanovSchemesFeasible (1, 1, [(1, 0, 1, 1)], haltS) ∧
    ¬ WellFormed ((1, 1, [(1, 0, 1, 1)], haltS) : StrongInequivalenceOfIanovSchemesInstance) := by
  refine ⟨⟨⟨by simp, fun c hc => ?_⟩, haltS_isScheme 1 1⟩,
    ⟨Unit, fun _ x => x, fun _ _ => true, (), Or.inr (Or.inr ⟨?_, (), (haltS_halts _ _ _ _).2
      rfl⟩)⟩, fun h => h.2.1 0 (Relation.TransGen.single (Or.inr ⟨0, 1, 1, rfl, Or.inl rfl⟩))⟩
  · obtain rfl : c = 0 := by simpa using hc
    exact Or.inr (Or.inl ⟨0, by decide, 1, 1, rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩)
  · rintro ⟨v, n, hn, -⟩
    rw [iterate_stuck _ _ _ _ rfl n] at hn
    simp at hn

/-- A lone continuation bit is a truncated instance encoding. -/
example : strongInequivalenceOfIanovSchemesLoopFreeDec [true] = false := by
  have h : bitDecode (α := StrongInequivalenceOfIanovSchemesInstance) [true] = none := rfl
  simp [strongInequivalenceOfIanovSchemesLoopFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemesLoopFree
