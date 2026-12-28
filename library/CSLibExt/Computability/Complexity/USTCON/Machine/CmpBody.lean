/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.DigitRead
import Mathlib.Tactic

/-! # One comparison iteration updates the low-prefix ordering

For two fitting spans with protected end registers and correct stride advances, a paired digit
read extends the known ordering of the low prefixes by one position. Register 34 records whether
either numeral still contributed a digit; registers outside comparison scratch and the logical
coin cursor are unchanged.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan Cslib.Complexity.FOTC.Internal

variable {x : List Bool}

/-- **Comparator scratch.** The two input-reader registers and comparison registers 28
through 35 may change. In particular the tag for the current label is never scratch. -/
def cmpScratch : Finset Reg := {7, 8, 28, 29, 30, 31, 32, 33, 34, 35}

/-- **State of the unsigned comparison after a prefix.** The raw cursors and implicit-bit
flags describe the next canonical bits after $j$ iterations. The accumulated comparison is
that of the two unsigned low-$j$-bit prefixes. -/
structure CmpInv {x : List Bool} (s : Frame 48 x) (f g : Span) (j : ℕ) : Prop where
  /-- First physical cursor. -/
  left : s.reg 28 = digitPos f j
  /-- Second physical cursor. -/
  right : s.reg 29 = digitPos g j
  /-- First pending implicit bit. -/
  leftExtra : s.reg 30 = (pending x f j).toNat
  /-- Second pending implicit bit. -/
  rightExtra : s.reg 31 = (pending x g j).toNat
  /-- Comparison of the consumed prefixes. -/
  order : s.reg 35 = cmpCode (bitsVal (digit x f) j) (bitsVal (digit x g) j)

/-- **Unsigned comparison iteration.** The two digit lanes share an activity flag. When the
bits differ, remember which lane read one; otherwise preserve the current order. -/
def cmpBody (b d : Reg) (advA advB : Reg → Block) : Block := series [clear 34,
  numeralBit 28 b 30 32 advA, numeralBit 29 d 31 33 advB,
  .branch (eqR 32 33) nop (.branch (eqR 33 1) (copy 1 35) (copy 2 35))]

private theorem put_preserve (s : Frame 48 x) (i : Reg) (v : ℕ) : Preserves s (s.put i v) {i} :=
  ⟨rfl, rfl, fun a ha => Frame.put_reg_ne _ (by simpa using ha) _⟩

/-- **Two lanes advance in lockstep.** One iteration preserves the prefix invariant while
increasing the bit index by one. The activity flag is set exactly before the longer canonical
length, including a single implicit high bit for a noncanonical encoding. -/
theorem eval_cmpBody (r : ℕ → Bool) {F : ℕ} (s : Frame 48 x) (f g : Span)
    (fitA : f.Fits x) (fitB : g.Fits x) (j : ℕ) (b d : Reg) (advA advB : Reg → Block)
    (ha : Advances r F f.stride (s.reg 19) advA x) (hb : Advances r F g.stride (s.reg 19) advB x)
    (cs : Constants s) (inv : CmpInv s f g j) (hf : x.length < F)
    (bFree : b ∉ cmpScratch) (dFree : d ∉ cmpScratch)
    (eb : s.reg b = f.stop) (ed : s.reg d = g.stop) :
    ∃ u, (cmpBody b d advA advB).eval r F s = some (.ok u) ∧ Preserves s u cmpScratch ∧
      CmpInv u f g (j+1) ∧ u.reg 34 = if j < max (canonLen x f) (canonLen x g) then 1 else 0 := by
  let s₀ := s.put 34 0
  have k₀ : Preserves s s₀ {34} := put_preserve ..
  have k₀' := k₀.mono (by decide : ({34} : Finset Reg) ⊆ cmpScratch)
  have same₀ (a : Reg) (h : a ∉ ({34} : Finset Reg)) := k₀.2.2 a h
  obtain ⟨u, hu, ku, cu, pu, bu, au⟩ := eval_numeralBit r s₀ f fitA j 28 b 30 32 (by decide)
    advA (same₀ 19 (by decide) ▸ ha) (cs.transport k₀ (by decide) (by decide) (by decide))
    ((same₀ _ (by decide)).trans inv.left) ((k₀'.2.2 _ bFree).trans eb)
    ((same₀ _ (by decide)).trans inv.leftExtra) hf
  have k₁ := k₀'.trans (ku.mono (by decide : digitScratch 28 30 32 ⊆ cmpScratch))
  have k₁' : Preserves s u cmpScratch := k₁.mono (by simp)
  have same₁ (a : Reg) (h : a ∉ (insert 34 (digitScratch 28 30 32))) : u.reg a = s.reg a := by
    simp only [Finset.mem_insert, not_or] at h
    exact (ku.2.2 _ h.2).trans (same₀ _ (by simpa using h.1))
  obtain ⟨v, hv, kv, cv, pv, bv, av⟩ := eval_numeralBit r u g fitB j 29 d 31 33 (by decide)
    advB ((k₁'.2.2 19 (by decide)) ▸ hb)
    (cs.transport k₁' (by decide) (by decide) (by decide)) ((same₁ _ (by decide)).trans inv.right)
    ((k₁'.2.2 _ dFree).trans ed) ((same₁ _ (by decide)).trans inv.rightExtra) hf
  have k₂ : Preserves s v cmpScratch := (k₁'.trans
    (kv.mono (by decide : digitScratch 29 31 33 ⊆ cmpScratch))).mono (by simp)
  have l (i : Reg) (h : i ∉ digitScratch 29 31 33) := kv.2.2 i h
  have c₂ := cs.transport k₂ (by decide) (by decide) (by decide)
  have leftBit := (l 32 (by decide)).trans bu
  have order := ((l 35 (by decide)).trans (same₁ _ (by decide))).trans inv.order
  have active : v.reg 34 = if j < max (canonLen x f) (canonLen x g) then 1 else 0 := by
    simp only [av, au, lt_max_iff]
    by_cases a : j < canonLen x f <;> by_cases b : j < canonLen x g <;> simp [a, b, s₀]
  let update := if digit x f j = digit x g j then v else v.put 35 (if digit x g j then 1 else 2)
  have upd : Preserves v update {35} := by
    unfold update; split
    · exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · exact put_preserve ..
  have hbranch : (Code.branch (eqR 32 33) nop
      (.branch (eqR 33 1) (copy 1 35) (copy 2 35))).eval r F v = some (.ok update) := by
    have one := c₂.2.2.1
    have two := c₂.2.2.2
    cases a : digit x f j <;> cases b : digit x g j <;>
      simp [Code.eval, tick, eqR, thenExit, leftBit, bv, a, b, one, two, update, nop, copy,
        inputTapeAt] <;> split <;> rfl
  refine ⟨update, ?_, (k₂.trans (upd.mono (by decide : ({35} : Finset Reg) ⊆ cmpScratch))).mono
    (by simp), ⟨(upd.2.2 28 (by decide)).trans ((l _ (by decide)).trans cu),
      (upd.2.2 29 (by decide)).trans cv,
      (upd.2.2 30 (by decide)).trans ((l _ (by decide)).trans pu),
      (upd.2.2 31 (by decide)).trans pv, ?_⟩, (upd.2.2 34 (by decide)).trans active⟩
  · change (series [clear 34, numeralBit 28 b 30 32 advA, numeralBit 29 d 31 33 advB,
      _]).eval _ _ _ = _
    change (numeralBit 28 b 30 32 advA).eval r F (s.put 34 0) = _ at hu
    simp only [series, Code.eval_seq, eval_clear, thenExit, hu, hv, hbranch]
  · rw [cmp_prefix_succ]; unfold update
    split <;> simp [order]

end Cslib.Complexity.USTCON.Machine.Blocks
