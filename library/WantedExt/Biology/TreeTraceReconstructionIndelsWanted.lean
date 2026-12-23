/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TreeTraceReconstructionIndels
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.TuringMachine.Computable

/-!
# Reconstruction with a positive site-error target

The root length is known, as in Remark 1.4. For fixed arity the ordered leaf list determines
the complete leaf-labelled tree. Use `none` as a separator: first encode the root length in
unary, then each leaf word in its original order. No internal word, alignment or mutation
history is part of the input.
-/

@[expose] public section

namespace Phylogenetics.TreeTrace

open MeasureTheory
open scoped unitInterval

-- The joint sample space is countable; all events, including decoder agreement, are measurable.
local instance (k n : ℕ) : MeasurableSpace ((Fin k → Bool) × (Fin n → List Bool)) := ⊤

private def observations {n : ℕ} (k : ℕ) (y : Fin n → List Bool) : List (Option Bool) :=
  List.replicate k (some true) ++ [none] ++
    (List.ofFn y).flatMap (fun w => w.map some ++ [none])

/-- **Sitewise reconstruction on a complete regular tree (positive error rate).**
For `0 < χ < 1`, a positive coefficient `c` and a positive polynomial degree `m`, there is a
positive substitution threshold constant `Φ` such that for each sufficiently large odd `d`
there are positive `Φ', Φ''` and a polynomial-time algorithm on the known root length and
ordered leaf words. For any positive height `H`, put `n = d^H`. Suppose the positive mutation
probabilities `s, δ, ι ∈ (0,1]` have `s < 1/2`, `(1 − 2s)^2 > Φ log(d)/d`,
`δ + ι < Φ'/(k^(2/3) log n)` and `Φ'' (log n)^3 < k < n^m`.
There is a good part of the joint root/leaf law of mass at least `1 − χ`. On that part, the
output has length `k` almost surely, and at every root site the conditional probability of
agreement exceeds `1 − c log(d)/d`. The good submeasure is bounded by the joint law; this
allows the good event to involve hidden indel histories rather than only observed words.
Sources: Andoni, Daskalakis, Hassidim and Roch, *Global Alignment of Molecular Sequences via
Ancestral State Reconstruction*, arXiv:0912.2577v1, Theorem 1.3, Remark 1.4, §§3, 5.2 and
Appendix B (the positive-correlation argument gives an adversarial error of at most `1/d`).
This is the fixed-large-arity, positive-error regime, not a universal assertion for every
function bounded above by `O(log(d)/d)`. The paper describes partial alignment as a by-product;
this statement asserts only reconstruction. -/
theorem_wanted exists_polyTime_sitewise_reconstruction :
    ∀ (χ c : ℝ), 0 < χ → χ < 1 → 0 < c → ∀ m : ℕ, 0 < m →
    ∃ Φ : ℝ, 0 < Φ ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, Odd d →
      ∃ Φ' Φ'' : ℝ, 0 < Φ' ∧ 0 < Φ'' ∧
      ∃ A : List (Option Bool) → List Bool,
      (∃ t : Turing.TM2ComputableInPolyTime id id A, ∀ i, Finite (t.tm.Γ i)) ∧
      ∀ (H k : ℕ) (s δ ι : I), 0 < H → 0 < (s : ℝ) → 0 < (δ : ℝ) → 0 < (ι : ℝ) →
        (s : ℝ) < 1 / 2 →
        let n := d ^ H
        Φ * Real.log d / d < (1 - 2 * (s : ℝ)) ^ 2 →
        (δ : ℝ) + (ι : ℝ) < Φ' / ((k : ℝ) ^ (2 / 3 : ℝ) * Real.log n) →
        Φ'' * (Real.log n) ^ 3 < k → k < n ^ m →
        ∃ G : Measure ((Fin k → Bool) × (Fin n → List Bool)),
          G ≤ (rootLeafLaw s δ ι d H k).toMeasure ∧ 1 - χ ≤ G.real Set.univ ∧
          (∀ᵐ z ∂G, (A (observations k z.2)).length = k) ∧
          ∀ j : Fin k, (1 - c * Real.log d / d) * G.real Set.univ <
            G.real {z | (A (observations k z.2))[j.val]? = some (z.1 j)}

end Phylogenetics.TreeTrace
