/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TwoSidedMatching
public import MathlibExt.GameTheory.Matching.StableMechanism
public import Mathlib.Data.Fintype.Option

/-! A mutually acceptable matching of maximum size is blocked, and the unique stable matching
leaves agents unmatched. Numbers 0 and 1 denote A,B on the left and x,y on the right.
The graph of mutual acceptability contains Ax, Ay and Bx, but not By. -/
@[expose] public section

namespace MatchingMarketsObjective
open MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)
abbrev prefs : MPrefsSingle (Fin 2) (Fin 2) := fun i =>
  rankOrder (fun p => if i = 0 then p.elim 2 ![0,1] else p.elim 1 ![0,2]) (by revert i; decide)
abbrev single : Fin 2 ≃. Fin 2 :=
  ⟨![some 0,none], ![some 0,none], by decide⟩
abbrev full := (Equiv.swap (0 : Fin 2) 1).toPEquiv

theorem single_stable : IsStableSingle prefs prefs single
    := by unfold IsStableSingle; decide +kernel

theorem full_ir : (∀ s, ¬ (prefs s).lt none (full s)) ∧ (∀ p, ¬ (prefs p).lt none
    (full.symm p)) := by
  decide +kernel

theorem full_blocked : ¬ IsStableSingle prefs prefs full := fun h =>
  h.2.2 0 0 ⟨by decide +kernel, by decide +kernel⟩

theorem unique_stable {μ : Fin 2 ≃. Fin 2} (h : IsStableSingle prefs prefs μ) : μ = single := by
  have top (p : Option (Fin 2)) (hp : p ≠ some 0) : (prefs 0).lt (some 0) p := by
    revert p; decide +kernel
  have hAx : μ 0 = some 0 := by
    by_contra hn
    exact h.2.2 0 0 ⟨top _ hn, top _ (fun e => hn (μ.eq_some_iff.mp e))⟩
  have hB : μ 1 = none := by
    cases hb : μ 1 with
    | none => rfl
    | some p =>
      have hp : p = 0 ∨ p = 1 := by omega
      rcases hp with rfl | rfl
      · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (μ.inj hAx hb))
      · have hir := h.1 1; rw [hb] at hir
        exact False.elim (hir (by decide))
  apply PEquiv.ext
  intro i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [hAx]; rfl
  · rw [hB]; rfl

def paired (μ : Fin 2 ≃. Fin 2) := (Finset.univ.filter fun i => (μ i).isSome).card

theorem cardinality_contrast : paired single = 1 ∧ paired full = 2
    ∧ ∀ μ, paired μ ≤ paired full := by
  refine ⟨by decide +kernel, by decide +kernel, fun μ => ?_⟩
  exact (Finset.card_le_univ _).trans_eq (by decide +kernel : Fintype.card (Fin 2) = paired full)

#print axioms single_stable
#print axioms full_ir
#print axioms full_blocked
#print axioms unique_stable
#print axioms cardinality_contrast
end MatchingMarketsObjective
