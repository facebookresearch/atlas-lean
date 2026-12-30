/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.FlatCoins
public import CSLibExt.Computability.Complexity.USTCON.Machine.CoinSchedule
import Mathlib.Tactic

/-! # Transferring the walk count to the concrete machine

An output refinement proof for the on-demand execution suffices. Spare suffix bits multiply
every walk-word count by the same factor. The schedule theorem then transfers counts, not
just the existence of successful paths, to the physical clock used by randomized logspace.
-/

public section

namespace Cslib.Complexity.USTCON.Machine

open _root_.Turing Cslib.Complexity.Classes MetaMathlibExt.Complexity.KeyTheorems.USTCONInL
open Finset

private theorem card_words {k : ℕ} (A : (Fin k → Bool) → Prop) [DecidablePred A] :
    Set.ncard {r | A r} = ∑ r, if A r then 1 else 0 := by
  have h : {r | A r} = ↑(univ.filter A) := by ext; simp
  rw [h, Set.ncard_coe_finset, card_filter]

private theorem prefix_card {b T : ℕ} (hb : b ≤ T) (A : (Fin b → Bool) → Prop) :
    Set.ncard {r : Fin T → Bool | A (fun i => r (i.castLE hb))} =
      Set.ncard {r | A r} * 2 ^ (T - b) := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [card_words, card_words, ← (Fin.appendEquiv b d).sum_comp, Fintype.sum_prod_type]
  change (∑ a : Fin b → Bool, ∑ s : Fin d → Bool,
    if A (fun i => Fin.append a s (i.castAdd d)) then 1 else 0) = _
  simp only [Fin.append_left, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, Nat.add_sub_cancel_left, ← mul_sum]
  exact Nat.mul_comm _ _

private theorem physical_of_logical {x : List Bool} {T : ℕ} (A : Cfg 48 Bool WalkState x → Prop)
    (h : ∀ r, A (logicalRun x T r)) (r : Fin T → Bool) : A (coinRun .initScan walkTable x
      (fun i => if h : i < T then r ⟨i, h⟩ else false) T) := by
  have hc := logicalRun_count x T (fun c => ¬ A c)
  have hz : {w | ¬ A (logicalRun x T w)} = ∅ := by ext; simp [h]
  rw [hz, Set.ncard_empty] at hc
  have he := (Set.ncard_eq_zero (Set.toFinite _)).mp hc
  by_contra bad
  exact Set.notMem_empty r (he ▸ bad)

/-- **From on-demand output refinement to randomized logspace.** Fix a polynomial clock
long enough to supply the walk word. Suppose that, on every input and every on-demand coin
string, the concrete table has emitted exactly the one bit prescribed by the walk on the
required prefix by that clock. Then the same physical table witnesses membership of the
encoded undirected connectivity language in randomized logarithmic space. -/
theorem mem_rl_of_output_refinement (p : Polynomial ℕ)
    (capacity : ∀ N, walkHorizon N * N.size ≤ p.eval N)
    (sim : ∀ (x : List Bool) (r : Fin (p.eval x.length) → Bool),
      (logicalRun x (p.eval x.length) r).output =
        [runWalk x (fun i => r (i.castLE (capacity _)))]) :
    ustconDec ∈ RL := by
  classical
  refine ⟨48, WalkState, inferInstance, .initScan, walkTable, p, 144, fun x => ?_⟩
  dsimp only
  refine ⟨fun r => ?_, fun hx => ?_, fun hx r => ?_⟩
  · have hout := physical_of_logical (x := x) (T := p.eval x.length)
      (fun c => ∃ b : Bool, c.output = [b]) (fun w => ⟨_, sim x w⟩) r
    refine ⟨(halted_iff_singleton (P := walkCode.program) (hR := by decide)).mpr hout, ?_,
      walkTable_space x _ _⟩
    obtain ⟨b, hb⟩ := hout
    cases b <;> simp [hb]
  · rw [logicalRun_count x (p.eval x.length) (fun c => c.output = [true])]
    simp only [sim, List.cons.injEq, and_true]
    rw [prefix_card (capacity _ ) (fun w => runWalk x w = true)]
    have h := Nat.mul_le_mul_right (2 ^ (p.eval x.length - walkHorizon x.length * x.length.size))
      (runWalk_count x hx)
    simpa only [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (capacity _)] using h
  · apply physical_of_logical (fun c => c.output = [false]) _ r
    intro w
    rw [sim, runWalk_reject x hx]

end Cslib.Complexity.USTCON.Machine
