/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.LocalDrawing
public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Seams
public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.ForbiddenPaths
import Mathlib.Algebra.CharP.Two

/-!
# Assembling the parity equations

Lift each local function by zero off its block. A seam meets the block only
at ports, so its endpoints see zero there. Conversely, the correction for a
seam is constant within the block and contributes twice.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free.Drawing

open Cell

variable {n a b c d : ℕ} {f g : ℕ → ZMod 2}

/-- An edge function is either a certified mask on the endpoints' common block, using
its row parity at width `n` and zero outside the block, or the wire function of a seam
from `a` to `b` with the corresponding sign. -/
public inductive Span (n : ℕ) (a b : ℕ) : (ℕ → ZMod 2) → Prop
  | inner (p : ℕ) (ha : a / 311 = p) (hb : b / 311 = p) (u : ℕ → ZMod 2)
      (h : Certified (decide (p / n % 2 = 1)) (a % 311) (b % 311) u) :
      Span n a b (fun x => if x / 311 = p then u (x % 311) else 0)
  | seam (s : Bool) (h : Seam n s a b) : Span n a b (wire s a b)

/-- An edge in either orientation, retaining the same function. -/
@[expose] public def Drawn (n a b : ℕ) (f : ℕ → ZMod 2) : Prop :=
  Span n a b f ∨ Span n b a f

private theorem across {p q : ℕ} (ha : a / 311 = p) (hb : b / 311 = p)
    (hc : c / 311 = q) (hd : d / 311 = q) (hne : p ≠ q) :
    alternation before a b c d = 0 := by
  have h (x y : ℕ) (hx : x / 311 = p) (hy : y / 311 = q) :
      before x y = before p q := by
    unfold before
    split_ifs <;> first | rfl | omega
  rw [alternation, h a c ha hc, h a d ha hd, h b c hb hc, h b d hb hd, CharTwo.add_self_eq_zero]

private theorem inside {p : ℕ} (ha : a / 311 = p) (hb : b / 311 = p) :
    before a b = before (a % 311) (b % 311) := by
  unfold before
  split_ifs <;> first | rfl | omega

private theorem span_add (h : Span n a b f) (k : Span n c d g)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    f c + f d + (g a + g b) = alternation before a b c d := by
  cases h with
  | inner p ha hb u hu =>
    cases k with
    | inner q hc hd v hv =>
      by_cases hp : p = q
      · subst hp
        simp only [hc, hd, ha, hb, ↓reduceIte]
        rw [alternation, inside ha hc, inside ha hd, inside hb hc, inside hb hd]
        exact hu.add hv (by omega) (by omega) (by omega) (by omega)
      · simp [ha, hb, hc, hd, hp, Ne.symm hp, across ha hb hc hd hp]
    | seam t hk =>
      simp only [hu.zero hk.bounds.2.1, hu.zero hk.bounds.2.2, ite_self, zero_add]
      rw [wire_add hk had.symm hbd.symm (ha.trans hb.symm), swap hac had hbc hbd]
  | seam s hs =>
    cases k with
    | inner q hc hd v hv =>
      simp only [hv.zero hs.bounds.2.1, hv.zero hs.bounds.2.2, ite_self, add_zero]
      exact wire_add hs hbc hbd (hc.trans hd.symm)
    | seam t ht => exact seams_add hs ht hac had hbc hbd

private theorem drawn_add (h : Drawn n a b f) (k : Drawn n c d g)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    f c + f d + (g a + g b) = alternation before a b c d := by
  rcases h with h | h <;> rcases k with k | k
  · exact span_add h k hac had hbc hbd
  · simpa only [alternation, add_comm (f d), add_comm (before a d), add_comm (before b d)]
      using span_add h k had hac hbd hbc
  · rw [add_comm (g a), span_add h k hbc hbd hac had, alternation, alternation, add_comm]
  · rw [add_comm (f c), add_comm (g a), span_add h k hbd hbc had hac, alternation, alternation,
      add_comm (before b d), add_comm (before a d), add_comm]

/-- Fix a width `n` and an injective numbering `r` of the vertices of `G` by natural numbers.
If for every ordered adjacent pair `x, y` there exists a function `f : ℕ → ZMod 2` satisfying
`Drawn n (r x) (r y) f`, then `G` has no subdivision of K₃,₃. -/
public theorem excludes {V : Type*} {G : SimpleGraph V} (n : ℕ) (r : V → ℕ)
    (hr : Function.Injective r) (he : ∀ x y, G.Adj x y → ∃ f, Drawn n (r x) (r y) f) :
    ¬ HasK33Subdivision G := by
  classical
  have total (x y : V) : ∃ f, G.Adj x y → Drawn n (r x) (r y) f := by
    by_cases h : G.Adj x y
    · obtain ⟨f, hf⟩ := he x y h
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun hxy => (h hxy).elim⟩
  choose A hA using total
  apply noSubdivision (fun x y => before (r x) (r y)) (fun x y z => A x y (r z))
  · exact fun _ _ h => before_add (hr.ne h)
  · intro x y u v hxy huv hxu hxv hyu hyv
    exact drawn_add (hA x y hxy) (hA u v huv) (hr.ne hxu) (hr.ne hxv) (hr.ne hyu) (hr.ne hyv)

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free.Drawing
