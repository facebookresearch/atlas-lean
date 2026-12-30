/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Raw polynomial-time maps for succinct 3SAT

Closure properties of `Cslib.Complexity.PolynomialEncoding.PolyRaw`: comparisons and bits of natural
numbers, entries of lists of Booleans, and tests of some or of all elements of a list. `PolyNat`
collects the maps to natural numbers with polynomially bounded values, whose ranges are raw
polynomial-time (`PolyNat.range`).
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.TM2Composition (eval_mono)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- A raw polynomial-time map applied to the first component of a pair.
theorem polyRaw_fst {g : α → γ} (hg : PolyRaw g) : PolyRaw (fun p : α × β => g p.1) :=
  PolyRaw.comp PolyRaw.fst hg

-- A raw polynomial-time map applied to the second component of a pair.
theorem polyRaw_snd {g : β → γ} (hg : PolyRaw g) : PolyRaw (fun p : α × β => g p.2) :=
  PolyRaw.comp PolyRaw.snd hg

theorem polyRaw_lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) :=
  PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natLt

theorem polyRaw_eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) :=
  PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natEq

theorem polyRaw_ite {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PolyRaw fun a => decide (p a)) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if p a then f a else g a :=
  (PolyRaw.ite hp hf hg).congr fun a => by simp only [decide_eq_true_eq]

-- Entry of a list of Booleans at a binary index, false past the end.
theorem polyRaw_getD {f : α → List Bool} {g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => (f a).getD (g a) false) := by
  have hhead : PolyRaw (fun l : List Bool => l.headD false) :=
    PolyRaw.of_bits (polyHead polyId)
  refine (PolyRaw.comp (PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.dropTakeOne) hhead).congr
    fun a => ?_
  rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases (f a).drop (g a) <;> rfl

private theorem getD_encodeNat (n i : ℕ) :
    (Computability.encodeNat n).getD i false = n.testBit i := by
  induction i generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst hn
      rfl
    · rw [TM2Recursive.encodeNat_eq_cons hn, List.getD_cons_zero, Nat.testBit_zero]
  | succ i ih =>
    by_cases hn : n = 0
    · subst hn
      simp [show Computability.encodeNat 0 = [] from rfl]
    · rw [TM2Recursive.encodeNat_eq_cons hn, List.getD_cons_succ, ih, Nat.testBit_succ]

theorem polyRaw_testBit {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => (f a).testBit (g a)) := by
  have hbits : PolyRaw (fun n : ℕ => Computability.encodeNat n) :=
    PolyRaw.of_nat ComplexityTheory.PolyTime.natBits
  exact (polyRaw_getD (PolyRaw.comp hf hbits) hg).congr fun a => getD_encodeNat _ _

/-! ### Lists -/

-- Some element of a list passes a test.
theorem polyRaw_any {h : α → List β} {p : α → β → Bool} (hh : PolyRaw h)
    (hp : PolyRaw (fun q : α × β => p q.1 q.2)) : PolyRaw (fun a => (h a).any (p a)) := by
  have h₁ : PolyRaw (fun a => (h a).flatMap fun b => if p a b then [true] else []) :=
    PolyRaw.listFlatMap (f := fun a b => if p a b then [true] else []) hh
      (PolyRaw.ite hp (PolyRaw.const [true]) (PolyRaw.const []))
  refine (polyRaw_getD h₁ (PolyRaw.const 0)).congr fun a => ?_
  induction h a with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, List.any_cons]
    cases p a b
    · simpa using ih
    · simp

-- All elements of a list pass a test.
theorem polyRaw_all {h : α → List β} {p : α → β → Bool} (hh : PolyRaw h)
    (hp : PolyRaw (fun q : α × β => p q.1 q.2)) : PolyRaw (fun a => (h a).all (p a)) := by
  have hn : PolyRaw (fun q : α × β => !p q.1 q.2) := PolyRaw.boolOp (fun b _ => !b) hp hp
  have h₁ := polyRaw_any (p := fun a b => !p a b) hh hn
  refine (PolyRaw.boolOp (fun b _ => !b) h₁ h₁).congr fun a => ?_
  rw [List.any_eq_not_all_not]
  simp

-- The values of finitely many raw polynomial-time maps.
theorem polyRaw_constMap {κ : Type*} (l : List κ) {f : κ → α → β} (hf : ∀ k, PolyRaw (f k)) :
    PolyRaw (fun a => l.map fun k => f k a) := by
  induction l with
  | nil => exact PolyRaw.nil
  | cons k l ih => exact PolyRaw.cons (hf k) ih

/-! ### Numbers of polynomial size -/

-- A map to the natural numbers that is raw polynomial-time and whose values are bounded by a
-- polynomial in the length of the encoded argument.
structure PolyNat (f : α → ℕ) : Prop where
  -- The value is computed in binary.
  raw : PolyRaw f
  -- The value is polynomially bounded.
  bound : ∃ r : Polynomial ℕ, ∀ a, f a ≤ r.eval (bitEncode a).length

namespace PolyNat

protected theorem const (k : ℕ) : PolyNat (fun _ : α => k) :=
  ⟨PolyRaw.const k, Polynomial.C k, fun a => by simp⟩

protected theorem add {f g : α → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    PolyNat (fun a => f a + g a) := by
  obtain ⟨hf, r, hr⟩ := hf
  obtain ⟨hg, s, hs⟩ := hg
  exact ⟨PolyRaw.natAdd hf hg, r + s, fun a => by
    rw [Polynomial.eval_add]
    exact Nat.add_le_add (hr a) (hs a)⟩

protected theorem fst {f : α → ℕ} (hf : PolyNat f) : PolyNat (fun p : α × β => f p.1) := by
  obtain ⟨hf, r, hr⟩ := hf
  refine ⟨PolyRaw.comp PolyRaw.fst hf, r, fun p => (hr p.1).trans (eval_mono r ?_)⟩
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

protected theorem length {f : α → List β} (hf : PolyRaw f) : PolyNat (fun a => (f a).length) := by
  refine ⟨PolyRaw.comp hf PolyRaw.length, ?_⟩
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨r, hr⟩ := ComplexityTheory.IsPolyTime.length_bound hF
  exact ⟨r, fun a => (PolyRaw.length_le_encode_list _).trans (he a ▸ hr _)⟩

-- The value of a polynomial at the length of a bit string.
protected theorem eval (q : Polynomial ℕ) : PolyNat (fun x : List Bool => q.eval x.length) := by
  have h := PolyNat.length (PolyRaw.of_bits (polyReplicate q))
  simpa using h

theorem range {f : α → ℕ} (hf : PolyNat f) : PolyRaw (fun a => List.range (f a)) := by
  obtain ⟨hf, r, hr⟩ := hf
  exact PolyRaw.range hf r hr

theorem rangeMap {f : α → ℕ} {g : α → ℕ → β} (hf : PolyNat f)
    (hg : PolyRaw (fun p : α × ℕ => g p.1 p.2)) : PolyRaw (fun a => (List.range (f a)).map (g a)) :=
  PolyRaw.listMap hf.range hg

end PolyNat

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal
