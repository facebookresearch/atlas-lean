/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AutFreeGroupPropertyT.Gram

/-!
# The sum of squares certificate

The kernel adds the sums of squares of all blocks to the empty tree, subtracts a combination of
inner products of transvections, and checks that all remaining coefficients are non-negative.

## Main results

* `class_ineq`: the inequality between inner products of an orbit map that the certificate proves.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AutFreeGroupPropertyT

open NielsenGeneration
open scoped InnerProductSpace

/- The blocks of the certificate. -/
private def blocks : List (List (ℕ × List (List ℕ))) :=
  [blM0, blM1, blM2, blM3, blM4p, blM4m, blM5, blM6, blT5]

/- Add the sums of squares of some blocks to the tree. -/
private noncomputable def quads (L : List (List (ℕ × List (List ℕ)))) :
    CTree → (CTree → Bool) → Bool :=
  List.rec (fun t f => f t) (fun b _ ih t f => quad (pnts b) t fun t => ih t f) L

/- The final check: all coefficients are non-negative and their sum is `s`. -/
private noncomputable def closed (s : ℕ) (t : CTree) : Bool :=
  both t.nonneg (Int.rec (fun a => Nat.beq a s) (fun _ => false) t.sum)

set_option maxRecDepth 100000 in
private theorem certificate_ok : quads blocks (zeroT 8) (fun t =>
    addT sBT (-64000000000000) 64 t fun t =>
    addT sCT (-96000000000000) 64 t fun t => t.upd (Nat.mod 1 256) 20472000000000000
      (closed 10232000000000000)) = true := by
  decide +kernel

variable {n : ℕ} (hn : 6 ≤ n) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : MulAut (FreeGroup (Fin n)) → E} (hu : IsOrbitMap u)
include hn hu

private theorem quads_adds (L : List (List (ℕ × List (List ℕ)))) :
    Adds (cls u) (quads L) (L.map fun b => sq u (pnts b)).sum := by
  induction L with
  | nil => exact adds_id _
  | cons b L ih =>
    rw [List.map_cons, List.sum_cons]
    exact (quad_adds hn hu (pnts b)).comp ih

/-- **The inequality of the certificate** between inner products of an orbit map. For `n ≥ 6` and an
orbit map `u`, `2559 * cls u 1 - 1279 * kk u 1` is at most `8` times the sum of the values of the
classes in the first `64` entries of the table `sBT` plus `12` times the same sum for the table
`sCT`. -/
theorem class_ineq : 2559 * cls u 1 - 1279 * kk u 1 ≤
    8 * ∑ i ∈ Finset.range 64, cls u (item sBT i % 256) +
      12 * ∑ i ∈ Finset.range 64, cls u (item sCT i % 256) := by
  obtain ⟨T₁, f₁, h₁, e₁⟩ := quads_adds hn hu blocks (zeroT 8) _ (zeroT_full 8) certificate_ok
  obtain ⟨T₂, f₂, h₂, e₂⟩ := addT_adds (cls u) sBT _ 64 T₁ _ f₁ h₁
  obtain ⟨T₃, f₃, h₃, e₃⟩ := addT_adds (cls u) sCT _ 64 T₂ _ f₂ h₂
  obtain ⟨T₄, -, h₄, e₄⟩ := adds_upd (cls u) 1 _ T₃ _ f₃ h₃
  obtain ⟨h₅, h₆⟩ := of_both h₄
  have hs : T₄.sum = 10232000000000000 := by
    revert h₆
    cases T₄.sum with
    | ofNat a => intro h; exact congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
    | negSucc a => intro h; exact absurd h (by simp)
  have hle := CTree.ev_le h₅ (φ := cls u) (M := kk u 1) fun q => hu.kk_le _
  have hsq : 0 ≤ (blocks.map fun b => sq u (pnts b)).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
      exact sq_nonneg _
  rw [e₄, e₃, e₂, e₁, zeroT_ev, hs, ← Finset.mul_sum, ← Finset.mul_sum] at hle
  push_cast at hle
  change _ + 20472000000000000 * cls u 1 ≤ _ at hle
  linarith

end MathlibExt.GroupTheory.AutFreeGroupPropertyT
