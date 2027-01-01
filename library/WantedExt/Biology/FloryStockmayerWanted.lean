/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace WantedExt.Biology.FloryStockmayerWanted

open Filter Topology

/-- **Flory–Stockmayer percolation criterion for two heterotypically interacting species.**
Let `s₁, s₂ ≥ 2` be sticker counts and `f₁, f₂ ∈ [0, 1]` their bound fractions. In the
loop-free mean-field model, binding at different available stickers is independent. A molecule
reached along a bond has `sᵢ - 1` available stickers, each producing an opposite-species
descendant with probability `fᵢ`. Thus `q n` gives the two probabilities of reaching generation
`n` from a molecule reached along a bond, with `q 0 = (1, 1)` and the binomial survival
recurrences in `hstep`. If `f₁ * f₂ * (s₁ - 1) * (s₂ - 1) > 1`, these probabilities converge
to strictly positive limits. Percolation here means positive survival probability at infinite
depth in this branching approximation; no concentration-space boundary or binodal is asserted.

Sources: J.-M. Choi, F. Dar and R. V. Pappu, "LASSI: A lattice model for simulating phase
transitions of multivalent proteins", PLoS Computational Biology 15(10) (2019), e1007028,
Results, "Percolation lines have parabolic shapes",
https://doi.org/10.1371/journal.pcbi.1007028; P. J. Flory, "Molecular size distribution in three
dimensional polymers. I. Gelation", Journal of the American Chemical Society 63 (1941),
3083–3090. -/
theorem_wanted percolation_of_supercritical
    (s₁ s₂ : ℕ) (f₁ f₂ : ℝ) (q : ℕ → ℝ × ℝ)
    (hs₁ : 2 ≤ s₁) (hs₂ : 2 ≤ s₂)
    (hf₁ : f₁ ∈ Set.Icc (0 : ℝ) 1) (hf₂ : f₂ ∈ Set.Icc (0 : ℝ) 1)
    (hzero : q 0 = (1, 1))
    (hstep : ∀ n : ℕ, q (n + 1) =
      (1 - (1 - f₁ * (q n).2) ^ (s₁ - 1),
       1 - (1 - f₂ * (q n).1) ^ (s₂ - 1)))
    (hsupercritical : 1 < f₁ * f₂ * ((s₁ : ℝ) - 1) * ((s₂ : ℝ) - 1)) :
    ∃ p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ Tendsto q atTop (𝓝 p)

end WantedExt.Biology.FloryStockmayerWanted
