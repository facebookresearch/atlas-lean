/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Defs

/-!
# Immerman-Vardi: fresh relation symbols in FO + LFP formulas

The symbol bound of a formula exceeds every relation symbol in it, free or bound by a
least-fixed-point operator. A symbol at or above the bound is fresh: it occurs neither
positively nor negatively, and neither well-formedness nor truth depends on its arity or its
interpretation. More generally, well-formedness and truth depend only on the arities and the
interpretations of the symbols below the bound.

Wrapping a formula in a least-fixed-point operator that binds a fresh symbol substitutes
variables: the iteration runs at least one stage on a nonempty structure, and the body ignores
the recursive relation, so the wrapped formula is evaluated at the argument variables.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.FOLFP

open Function

/-- **Symbol bound of a formula.** For a formula $\varphi$ of first-order logic with least fixed
points, its symbol bound is the least natural number exceeding every relation symbol of
$\varphi$: the symbols of its atomic formulas and the symbols bound by its least-fixed-point
subformulas. It is $0$ when $\varphi$ has no relation symbol. -/
def symBound : OGFO → ℕ
  | .eq _ _ => 0
  | .rel i _ => i + 1
  | .not φ => symBound φ
  | .and φ ψ => max (symBound φ) (symBound ψ)
  | .or φ ψ => max (symBound φ) (symBound ψ)
  | .exists φ => symBound φ
  | .lfp R _ φ _ => max (R + 1) (symBound φ)

-- A fresh symbol occurs only positively and only negatively.
theorem positiveIn_and_negativeIn_of_symBound_le {R : ℕ} (φ : OGFO) (h : symBound φ ≤ R) :
    PositiveIn R φ ∧ NegativeIn R φ := by
  induction φ with
  | eq => exact ⟨trivial, trivial⟩
  | rel i _ =>
    simp only [symBound] at h
    exact ⟨trivial, by simpa [NegativeIn] using (by omega : i ≠ R)⟩
  | not φ ih => exact (ih h).symm
  | and φ ψ ihφ ihψ =>
    simp only [symBound, max_le_iff] at h
    exact ⟨⟨(ihφ h.1).1, (ihψ h.2).1⟩, ⟨(ihφ h.1).2, (ihψ h.2).2⟩⟩
  | or φ ψ ihφ ihψ =>
    simp only [symBound, max_le_iff] at h
    exact ⟨⟨(ihφ h.1).1, (ihψ h.2).1⟩, ⟨(ihφ h.1).2, (ihψ h.2).2⟩⟩
  | «exists» φ ih => exact ih h
  | lfp R' a φ args ih =>
    simp only [symBound, max_le_iff] at h
    exact ih h.2

-- Well-formedness depends only on the arities of the symbols below the bound.
theorem wellFormed_congr {env env' : ℕ → Option ℕ} (φ : OGFO)
    (h : ∀ i < symBound φ, env i = env' i) : OGWellFormed env φ ↔ OGWellFormed env' φ := by
  induction φ generalizing env env' with
  | eq => exact Iff.rfl
  | rel i args =>
    simp only [OGWellFormed]
    rw [h i (by simp [symBound])]
  | not φ ih => exact ih h
  | and φ ψ ihφ ihψ =>
    simp only [symBound, lt_max_iff] at h
    exact and_congr (ihφ fun i hi => h i (Or.inl hi)) (ihψ fun i hi => h i (Or.inr hi))
  | or φ ψ ihφ ihψ =>
    simp only [symBound, lt_max_iff] at h
    exact and_congr (ihφ fun i hi => h i (Or.inl hi)) (ihψ fun i hi => h i (Or.inr hi))
  | «exists» φ ih => exact ih h
  | lfp R a φ args ih =>
    simp only [symBound, lt_max_iff] at h
    refine and_congr Iff.rfl (and_congr Iff.rfl (ih fun i hi => ?_))
    rcases eq_or_ne i R with rfl | hiR
    · simp
    · simp only [update_of_ne hiR, h i (Or.inr hi)]

-- Truth depends only on the interpretations of the symbols below the bound.
theorem ogEval_congr {G : OrderedGraph} {S S' : ℕ → List (Fin G.1) → Prop} (φ : OGFO)
    (h : ∀ i < symBound φ, S i = S' i) (ρ : ℕ → Fin G.1) :
    ogEval G ρ S φ ↔ ogEval G ρ S' φ := by
  induction φ generalizing ρ S S' with
  | eq => simp only [ogEval]
  | rel i args =>
    simp only [ogEval]
    rw [h i (by simp [symBound])]
  | not φ ih =>
    simp only [ogEval]
    exact not_congr (ih h ρ)
  | and φ ψ ihφ ihψ =>
    simp only [symBound, lt_max_iff] at h
    simp only [ogEval]
    exact and_congr (ihφ (fun i hi => h i (Or.inl hi)) ρ) (ihψ (fun i hi => h i (Or.inr hi)) ρ)
  | or φ ψ ihφ ihψ =>
    simp only [symBound, lt_max_iff] at h
    simp only [ogEval]
    exact or_congr (ihφ (fun i hi => h i (Or.inl hi)) ρ) (ihψ (fun i hi => h i (Or.inr hi)) ρ)
  | «exists» φ ih =>
    simp only [ogEval]
    exact exists_congr fun a => ih h _
  | lfp R a φ args ih =>
    simp only [symBound, lt_max_iff] at h
    simp only [ogEval]
    suffices hI : ∀ t, ogEval.ogLFPIter G ρ S R a φ t = ogEval.ogLFPIter G ρ S' R a φ t by
      rw [hI]
    intro t
    induction t with
    | zero => simp only [ogEval.ogLFPIter]
    | succ t iht =>
      funext tuple
      simp only [ogEval.ogLFPIter, iht]
      refine propext (ih (fun i hi => ?_) _)
      rcases eq_or_ne i R with rfl | hiR
      · simp
      · simp only [update_of_ne hiR, h i (Or.inr hi)]

-- A least-fixed-point operator binding a fresh symbol substitutes the argument variables: on a
-- nonempty structure the iteration runs at least one stage, and the body ignores the recursion.
theorem ogEval_lfp_of_symBound_le {G : OrderedGraph} (hn : 0 < G.1) (ρ : ℕ → Fin G.1)
    (S : ℕ → List (Fin G.1) → Prop) {R a : ℕ} {φ : OGFO} (hR : symBound φ ≤ R)
    (args : List ℕ) :
    ogEval G ρ S (.lfp R a φ args) ↔
      ogEval G (fun j => if j < a then ρ (args.getD j 0) else ρ (j - a)) S φ := by
  obtain ⟨t, ht⟩ : ∃ t, G.1 ^ a = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (pow_pos hn a)).symm⟩
  simp only [ogEval, ht, ogEval.ogLFPIter]
  rw [ogEval_congr φ (fun i hi => update_of_ne (by omega) _ _)]
  simp only [List.getD_map]

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.FOLFP
