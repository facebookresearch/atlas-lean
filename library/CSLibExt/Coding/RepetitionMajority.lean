/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.BoundedDistanceBSC
public import CSLibExt.Complexity.BPPAmplification

/-!
# Repetition coding on the binary symmetric channel

-/

public section

namespace Cslib.CodingTheory

open Finset BoundedDistanceBSC ProbabilityTheory Cslib.Complexity.BPPAmplification

/-- **Error probability of majority decoding.** Repeat a bit $b$ an odd number $N$ of times,
flip each copy independently with probability $0\le f\le1$, and decode by majority vote.
For either value of $b$, the resulting bit error probability is
$\sum_{j=(N+1)/2}^N \binom Nj f^j(1-f)^{N-j}$.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, author edition of August 16, 2024, §17.2, p. 345, uses majority voting for binary
repetition and expresses its bit error as a binomial upper tail in the worked channel with
crossover 0.11. The odd-length formula for either bit at every crossover in [0,1] is proved
here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The statement and proof
here are this formalization’s own. -/
theorem repetition_majority_error {N : ℕ} (hN : Odd N) (b : Bool) (f : ℝ)
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1) :
    (bscMeasure N f hf₀ hf₁).real
      {e | majority (fun i ↦ if e i = 0 then b else !b) ≠ b} =
      binomTail N ((N + 1) / 2) f := by
  rw [← bsc_real_weight_ge_eq_binomTail _ _ _ hf₀ hf₁]
  congr 1
  ext e
  obtain ⟨k, hk⟩ := hN
  have h := univ.card_filter_add_card_filter_not (fun i ↦ e i = 0)
  rw [card_univ, Fintype.card_fin] at h
  cases b <;> simp [majority, hammingNorm] <;> omega

end Cslib.CodingTheory
