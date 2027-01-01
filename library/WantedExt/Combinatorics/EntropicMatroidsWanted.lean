/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.InformationTheory.StationaryEntropyRate
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Basic.Real.ENatENNReal

/-! # Entropic representability of finite matroids -/

@[expose] public section

namespace MathlibExt.Combinatorics.EntropicMatroidsWanted

open scoped BigOperators ENNReal

/-- On a finite alphabet, discrete entropy agrees with the finite Shannon entropy in bits. -/
theorem countableShannonEntropy_eq_shannonEntropy {α : Type*} [Fintype α] (p : PMF α) :
    InformationTheory.entropyBits p = ENNReal.ofReal (InformationTheory.shannonEntropy p) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  rw [InformationTheory.entropyBits, tsum_fintype,
    ← InformationTheory.crossEntropy,
    InformationTheory.crossEntropy_eq_shannonEntropy_add_klDiv]
  simp [InformationTheory.klDiv_self]

/-- **Entropic matroids.** A finite matroid is entropic precisely when its rank on every
subset of its ground set is a positive real multiple of the joint entropy of countable-valued
random variables on one common discrete probability space. The joint law is the image of `p`
under the tuple of observations, and entropy is in bits with values in `[0, ∞]`.
The payload specifies the proposition of entropicness by this equivalence.

Source: L. Kühne and G. Yashfe, *On entropic and almost multilinear representability of matroids*,
Duke Mathematical Journal 175 (2026), no. 8, 1363–1451, doi:10.1215/00127094-2025-0047;
arXiv:2206.03465v3, Section 2.2, Definition 2.3 and Problem 1.1. -/
def_wanted entropic {α : Type*} (M : Matroid α) [M.Finite] :
    {P : Prop // P ↔
      ∃ (Ω : Type) (hΩ : Countable Ω) (p : PMF Ω)
        (A : M.E → Type) (hA : ∀ e, Countable (A e))
        (X : (e : M.E) → Ω → A e) (c : ℝ),
        0 < c ∧ ∀ (S : Set α) (hS : S ⊆ M.E),
          (M.eRk S).toENNReal = ENNReal.ofReal c *
            InformationTheory.entropyBits (p.map (fun ω (e : S) => X ⟨e, hS e.property⟩ ω))}

end MathlibExt.Combinatorics.EntropicMatroidsWanted
