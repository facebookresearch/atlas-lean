/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import
CSLibExt.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclicDirectedSteinerTreePlanarAcyclicMemNP

/-!
# Bounded witnesses for directed Steiner tree

Adding the reverse arc preserves the path to the sink but violates acyclicity.
The same verifier must accept the forward arc alone and reject the two-cycle.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace DirectedSteinerTreePlanarAcyclicDirectedSteinerTreePlanarAcyclicMemNP

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclic

private def forward : DirectedSteinerTreePlanarAcyclicInstance := (2, [(0, 1)], 0, [1], 1)

private def cycle : DirectedSteinerTreePlanarAcyclicInstance := (2, [(0, 1), (1, 0)], 0, [1], 1)

private theorem yes : directedSteinerTreePlanarAcyclicDec (bitEncode forward) := by
  simp only [directedSteinerTreePlanarAcyclicDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩,
    [(0, 1)], List.Sublist.refl _, by decide, ?_⟩
  · have inc {a b : ℕ} (h : Relation.TransGen (ArcRel [(0, 1)]) a b) : a < b := by
      induction h with
      | single h => simp [ArcRel] at h; omega
      | tail _ h ih => simp [ArcRel] at h; omega
    exact fun _ h => lt_irrefl _ (inc h)
  · let f := fun v : Fin 2 => ((v.val : ℝ), (0 : ℝ))
    have hi : Function.Injective f :=
      fun _ _ h => Fin.ext (Nat.cast_injective (congrArg Prod.fst h))
    refine .inr ⟨f, hi, fun _ _ h => hi.ne h.ne, ?_⟩
    intro a b c d ab cd ne
    exfalso
    apply ne
    have allPairs : ∀ a b c d v : Fin 2, a ≠ b → c ≠ d →
        ((v = a ∨ v = b) ↔ (v = c ∨ v = d)) := by decide
    exact Set.ext (fun v => allPairs a b c d v ab.ne cd.ne)
  intro t ht
  have : t = 1 := List.mem_singleton.mp ht
  subst t
  exact .tail .refl (by simp [forward, ArcRel])

private theorem no : ¬directedSteinerTreePlanarAcyclicDec (bitEncode cycle) := by
  simp only [directedSteinerTreePlanarAcyclicDec, bitDecode_bitEncode, decide_eq_true_eq]
  intro h
  have f : ArcRel cycle.2.1 0 1 := by simp [cycle, ArcRel]
  have r : ArcRel cycle.2.1 1 0 := by simp [cycle, ArcRel]
  exact h.1.2.2.1 0 (.tail (.single f) r)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode forward).length ∧ R (bitEncode forward, w)) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode cycle).length → ¬R (bitEncode cycle, w)) ∧
    ∀ w : List Bool, w.length ≤ p.eval 0 → ¬R ([], w) := by
  obtain ⟨p, R, hr, spec⟩ := directedSteinerTreePlanarAcyclic_mem_NP
  refine ⟨p, R, hr, (spec _).mp yes, fun w hw h => no ((spec _).mpr ⟨w, hw, h⟩), ?_⟩
  intro w hw h
  have bad : directedSteinerTreePlanarAcyclicDec [] = false := rfl
  exact Bool.false_ne_true (bad.symm.trans ((spec []).mpr ⟨w, hw, h⟩))

end DirectedSteinerTreePlanarAcyclicDirectedSteinerTreePlanarAcyclicMemNP
end CSLibExtTest.Complexity.NPComplete
