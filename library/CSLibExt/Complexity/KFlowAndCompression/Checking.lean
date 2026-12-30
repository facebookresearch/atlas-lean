/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KFlowAndCompression.Certificates
public import CSLibExt.Complexity.KFlowAndCompression.Advice
import CSLibExt.Computability.Complexity.Karp.CliqueVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Tactic

/-!
# Checking binary arrays and affine equations

Rows include the constant term first. All scans, even those on incorrect certificates,
are bounded by the lists on the input tapes rather than by decoded numeric values.
-/

@[expose] public section

namespace Cslib.Complexity.AndCompression
open MetaMathlibExt MetaMathlibExt.BitstringEncoding PolynomialEncoding FrameLoop
open MathlibExt.Complexity.AffineHash Finset

/-- Store one coefficient of an affine map. -/
def bit (z : ZMod 2) : Bool := decide (z = 1)

/-- Store a vector in coordinate order. -/
def tape {d : ℕ} (x : Bits d) : Tape := List.ofFn (fun i => bit (x i))

/-- Each row stores its offset and then its coefficients. -/
def matrixTape {d k : ℕ} (h : Seed d k) := List.ofFn fun i => bit (h.2 i) :: tape (h.1 i)

/-- The parity check for one row, with a leading one for the offset. -/
def zeroRow (p : Tape × Tape) : Bool :=
  decide ((((true :: p.1).zip p.2).map (fun b => b.1 && b.2)).count true % 2 = 0)

/-- All row equations at once. -/
def zeroTest (p : Tape × List Tape) := p.2.all fun row => zeroRow (p.1, row)

private theorem raw_zeroRow : PolyRaw zeroRow := by
  have hz : PolyRaw (fun p : Tape × Tape => (true :: p.1).zip p.2) :=
    (((PolyRaw.const true).cons PolyRaw.fst).pair PolyRaw.snd).comp PolyRaw.zip
  have hm := PolyRaw.listMap (f := fun _ b => b.1 && b.2) hz
    (PolyRaw.boolOp (· && ·) (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.snd))
  have hmod : PolyRaw (fun p : ℕ × ℕ => p.1 % p.2) := BinaryNatArith.natMod_raw
  exact ((((hm.comp raw_count).pair (PolyRaw.const 2)).comp hmod).pair
    (PolyRaw.const 0)).comp PolyRaw.natEq

/-- Evaluating the list of affine equations runs in polynomial time. -/
theorem raw_zeroTest : PolyRaw zeroTest :=
  PolyRaw.all_comp (p := fun (p : Tape × List Tape) row => zeroRow (p.1, row)) PolyRaw.snd
    (((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd).comp raw_zeroRow)

private theorem zeroRow_iff {d : ℕ} (x a : Bits d) (b : ZMod 2) :
    zeroRow (tape x, bit b :: tape a) ↔ a ⬝ᵥ x + b = 0 := by
  let v := fun i => bit (x i) && bit (a i)
  have hc : ((List.ofFn v).count true : ZMod 2) = a ⬝ᵥ x := by
    rw [Karp.KGVerify.count_ofFn, card_filter]
    push_cast
    unfold dotProduct
    apply sum_congr rfl
    intro i _
    exact (by decide : ∀ u w : ZMod 2, (if bit w && bit u then (1 : ZMod 2) else 0) = u * w)
      (a i) (x i)
  unfold zeroRow tape
  simp only [List.zip_cons_cons, zip_words, List.map_cons, List.map_ofFn, Bool.true_and,
    decide_eq_true_eq, List.count_cons, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  change (((List.ofFn v).count true + (if bit b == true then 1 else 0) : ℕ) : ZMod 2) = 0 ↔ _
  rw [Nat.cast_add, hc]
  have hb : ((if bit b == true then 1 else 0 : ℕ) : ZMod 2) = b := by revert b; decide
  rw [hb]

/-- On encoded rows, the parity checks say exactly that the affine image vanishes. -/
theorem zeroTest_iff {d k : ℕ} (x : Bits d) (h : Seed d k) :
    zeroTest (tape x, matrixTape h) ↔ eval h x = 0 := by
  simp only [zeroTest, matrixTape, List.all_eq_true, List.forall_mem_ofFn_iff, zeroRow_iff]
  exact ⟨fun he => funext he, fun he i => congrFun he i⟩

/-- A block of 64 binary words in order. -/
def block {t : ℕ} (r : Fin 64 → Word t) := List.ofFn fun i => List.ofFn (r i)

/-- Flattening the block agrees with the input coordinate order of the inner equations. -/
theorem tape_rows {t : ℕ} (r : Fin 64 → Word t) : tape (rows r) = (block r).flatten := by
  unfold tape block
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have hlt : i.val * t + j.val < 64 * t := by
    simpa [finProdFinEquiv, mul_comm, add_comm] using (finProdFinEquiv (i, j)).isLt
  have hj : (⟨i.val * t + j.val, hlt⟩ : Fin (64 * t)) = finProdFinEquiv (i,j) := by
    ext; simp [finProdFinEquiv, mul_comm, add_comm]
  rw [rows, hj]
  simp only [Equiv.symm_apply_apply]
  exact (by decide : ∀ b : Bool, bit (if b then 1 else 0) = b) _

/-- Appending the padding agrees with the outer equations' input coordinate order. -/
theorem tape_paddedRows {m t : ℕ} (y : Fin 64 → Word m) (v : Word (64 * t)) :
    tape (paddedRows (t := t) (m := m) (y, v)) = (block y).flatten ++ List.ofFn v := by
  rw [← tape_rows]
  unfold tape paddedRows
  rw [List.ofFn_add]
  congr 1
  · simp
  · apply congrArg List.ofFn
    funext i
    simp only [Fin.append_right]
    exact (by decide : ∀ b : Bool, bit (if b then 1 else 0) = b) _

end Cslib.Complexity.AndCompression
