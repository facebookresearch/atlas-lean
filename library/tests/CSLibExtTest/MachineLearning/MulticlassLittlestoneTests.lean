/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.MulticlassLittlestone

/-!
# Tests for the multiclass Littlestone theorem

The class of all maps from a one-point set to a set of three labels has Littlestone dimension
$1$, so its optimal mistake bound is $1$; the empty class has dimension $0$. In a class of infinite
dimension whose functions all take the value false at $0$ and true at $1$, the standard optimal
algorithm predicts these two values. No example assumes a hypothesis.
-/

@[expose] public section

open Cslib.MachineLearning.Littlestone Cslib.MachineLearning.PACLearning

namespace CSLibExtTest.MachineLearning.MulticlassLittlestone

/-- All maps from a one-point set to three labels. -/
def allMaps : ConceptClass Unit (Fin 3) := Set.univ

/-- The class has a mistake tree of depth $1$. -/
theorem hasMistakeTree_one : HasMistakeTree allMaps 1 := by
  refine hasMistakeTree_succ_iff.2 ⟨(), 0, 1, by decide, ?_, ?_⟩
  · exact hasMistakeTree_zero_iff.2 ⟨fun _ => 0, trivial, rfl⟩
  · exact hasMistakeTree_zero_iff.2 ⟨fun _ => 1, trivial, rfl⟩

/-- The class has no mistake tree of depth $2$: once the label of the only point is fixed, the
functions with that label take a single value there. -/
theorem not_hasMistakeTree_two : ¬ HasMistakeTree allMaps 2 := by
  intro h
  obtain ⟨r, y₀, y₁, -, h₀, -⟩ := hasMistakeTree_succ_iff.1 h
  obtain ⟨r', z₀, z₁, hz, h₀₀, h₀₁⟩ := hasMistakeTree_succ_iff.1 h₀
  obtain ⟨c, ⟨⟨-, hc⟩, hc'⟩⟩ := hasMistakeTree_zero_iff.1 h₀₀
  obtain ⟨d, ⟨⟨-, hd⟩, hd'⟩⟩ := hasMistakeTree_zero_iff.1 h₀₁
  have hr : r = r' := rfl
  subst hr
  exact hz (hc'.symm.trans (hc.trans (hd.symm.trans hd')))

/-- The Littlestone dimension of the class is $1$. -/
theorem multiclassLittlestoneDimension_allMaps : multiclassLittlestoneDimension allMaps = 1 :=
  le_antisymm (multiclassLittlestoneDimension_le_iff.2 not_hasMistakeTree_two)
    (le_multiclassLittlestoneDimension hasMistakeTree_one)

/-- The optimal mistake bound of the class is $1$. -/
example : optimalMistakeBound allMaps = 1 := by
  rw [optimalMistakeBound_eq, multiclassLittlestoneDimension_allMaps]

/-- The empty class has Littlestone dimension $0$. -/
example : multiclassLittlestoneDimension (∅ : ConceptClass Unit (Fin 3)) = 0 :=
  multiclassLittlestoneDimension_empty

/-- The functions $\mathbb{N} \to \{\text{false}, \text{true}\}$ that are false at $0$ and true at
$1$. -/
def twoFixed : ConceptClass ℕ Bool := {c | c 0 = false ∧ c 1 = true}

/-- The functions with given values below $m$ have mistake trees of every depth: query the
instances $m, m + 1, \dots$ in turn. -/
theorem hasMistakeTree_prefix (n : ℕ) : ∀ (m : ℕ) (g : ℕ → Bool),
    HasMistakeTree {c : ℕ → Bool | ∀ i < m, c i = g i} n := by
  induction n with
  | zero => exact fun m g => hasMistakeTree_zero_iff.2 ⟨g, fun _ _ => rfl⟩
  | succ n ih =>
    intro m g
    have key : ∀ b, HasMistakeTree {c ∈ {c : ℕ → Bool | ∀ i < m, c i = g i} | c m = b} n := by
      intro b
      refine (ih (m + 1) (Function.update g m b)).mono ?_
      intro c hc
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [hc i (by omega), Function.update_of_ne (by omega)]
      · rw [hc m (by omega), Function.update_self]
    exact hasMistakeTree_succ_iff.2 ⟨m, false, true, by decide, key false, key true⟩

/-- The class has infinite Littlestone dimension. -/
theorem multiclassLittlestoneDimension_twoFixed : multiclassLittlestoneDimension twoFixed = ⊤ := by
  refine ENat.eq_top_iff_forall_ge.2 fun n => le_multiclassLittlestoneDimension
    ((hasMistakeTree_prefix n 2 fun i => decide (i = 1)).mono fun c hc => ?_)
  exact ⟨hc 0 (by omega), hc 1 (by omega)⟩

/-- At an instance where all functions of the class agree, the standard optimal algorithm predicts
their common value before the first example. -/
theorem standardOptimal_eq_of_forall {C : ConceptClass ℕ Bool} (hC : C.Nonempty) {x : ℕ} {b : Bool}
    (h : ∀ c ∈ C, c x = b) : standardOptimal C [] x = b := by
  obtain ⟨c₀, hc₀⟩ := hC
  have hmax : IsMaximalLabel C [] x b := by
    refine ⟨⟨c₀, ⟨hc₀, by simp⟩, h c₀ hc₀⟩, fun y' ⟨c, hc, hcx⟩ => ?_⟩
    rw [show y' = b from hcx.symm.trans (h c hc.1)]
  obtain ⟨⟨c, hc, hcx⟩, -⟩ := isStandardOptimal_standardOptimal C [] x ⟨b, hmax⟩
  exact hcx.symm.trans (h c hc.1)

/-- The two labels that the class forces are predicted, although its dimension is infinite. -/
example : standardOptimal twoFixed [] 0 = false ∧ standardOptimal twoFixed [] 1 = true := by
  have hC : twoFixed.Nonempty := ⟨fun n => decide (n = 1), by simp [twoFixed]⟩
  exact ⟨standardOptimal_eq_of_forall hC fun c hc => hc.1,
    standardOptimal_eq_of_forall hC fun c hc => hc.2⟩

end CSLibExtTest.MachineLearning.MulticlassLittlestone
