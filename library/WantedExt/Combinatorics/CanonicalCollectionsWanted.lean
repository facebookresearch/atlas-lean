/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.ModEq
public import MathlibExt.Combinatorics.Additive.AdditiveSystem

@[expose] public section

namespace MathlibExt.Combinatorics.Additive.CanonicalCollectionsWanted

/-- The weight of place `i` in the ordered mixed-radix presentation. -/
def placeWeight (b : ℕ → ℤ) (i : ℕ) : ℤ :=
  (Finset.range i).prod b

/-- The canonical collection consists of the digit sets scaled by their place weights. -/
def canonicalCollection (b : ℕ → ℤ) (T : ℕ → Set ℤ) (i : ℕ) : Set ℤ :=
  (fun t => placeWeight b i * t) '' T i

/-- Summation of finitely supported admissible choices from the canonical collection. -/
def canonicalSum (b : ℕ → ℤ) (T : ℕ → Set ℤ)
    (a : {a : ℕ →₀ ℤ // ∀ i, a i ∈ canonicalCollection b T i}) : ℤ :=
  a.val.sum fun _ x => x

/-- The sumset uses only finitely supported choices. -/
def canonicalSumset (b : ℕ → ℤ) (T : ℕ → Set ℤ) : Set ℤ :=
  Set.range (canonicalSum b T)

/-- The unique digit at place `i` congruent to `n` modulo `b i`. -/
noncomputable def canonicalDigit (b : ℕ → ℤ) (T : ℕ → Set ℤ)
    (hT : ∀ i n, ∃! t : ℤ, t ∈ T i ∧ AddCommGroup.ModEq (b i) t n)
    (i : ℕ) (n : ℤ) : ℤ :=
  Classical.choose (hT i n).exists

/-- The canonical quotient map at place `i`. -/
noncomputable def canonicalSystem (b : ℕ → ℤ) (T : ℕ → Set ℤ)
    (hT : ∀ i n, ∃! t : ℤ, t ∈ T i ∧ AddCommGroup.ModEq (b i) t n)
    (i : ℕ) (n : ℤ) : ℤ :=
  (n - canonicalDigit b T hT i n) / b i

/-- The trajectory successively applies the maps of the ordered presentation. -/
noncomputable def canonicalTrajectory (b : ℕ → ℤ) (T : ℕ → Set ℤ)
    (hT : ∀ i n, ∃! t : ℤ, t ∈ T i ∧ AddCommGroup.ModEq (b i) t n)
    (n : ℤ) : ℕ → ℤ
  | 0 => n
  | i + 1 => canonicalSystem b T hT i (canonicalTrajectory b T hT n i)

/-- **Canonical collections and termination.** For integer bases greater than one and
zero-containing complete residue systems, an integer belongs to the canonical sumset exactly
when its canonical trajectory is eventually zero. The sum map is injective, so all such
representations are unique; consequently, the collection is an additive system for the integers
exactly when every trajectory is eventually zero.

The canonical system retains the ordered bases and digit sets. Ordinary nonnegative digits
have sumset the nonnegative integers. Alternating signed binary digits and balanced ternary
digits instead give complete canonical collections.

Source: Andrei Zabolotskii, *Additive systems for ℤ are undecidable*, Journal of Combinatorial
Mathematics and Combinatorial Computing 130 (2026), 241–253, doi:10.61091/jcmcc130-16;
arXiv:2508.17285v2, Definition 4 and Fact 1, Equation (2), Definition 5, Proposition 1
(the membership criterion), and Corollary 1 (the completeness refinement); see also Fact 5,
Non-example 1, and Examples 4 and 5. -/
public theorem_wanted canonical_collection_characterization (b : ℕ → ℤ) (T : ℕ → Set ℤ)
    (hb : ∀ i, 1 < b i) (h0 : ∀ i, (0 : ℤ) ∈ T i)
    (hT : ∀ i n, ∃! t : ℤ, t ∈ T i ∧ AddCommGroup.ModEq (b i) t n) :
    Function.Injective (canonicalSum b T) ∧
      (∀ n : ℤ, n ∈ canonicalSumset b T ↔
        ∃ N : ℕ, ∀ k : ℕ, N ≤ k → canonicalTrajectory b T hT n k = 0) ∧
      (IsAdditiveSystem (canonicalCollection b T) ↔
        ∀ n : ℤ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → canonicalTrajectory b T hT n k = 0)

end MathlibExt.Combinatorics.Additive.CanonicalCollectionsWanted
