/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 193
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosProblem193Wanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `EP-193`),
CC BY 4.0, checked against erdosproblems.com/193.

Erdős Problem 193 (Gerver–Ramsey: every infinite-range finite-step `ℤ³`-walk
contains three distinct collinear points) was reported disproved in September 2026:
Cambie and Kalviainen claim to have constructed an infinite small-step `ℤ³`-walk with no
collinear triple ("An infinite small-step ℤ³-walk with no collinear triple",
arXiv:2609.01766). The definition below records the historical statement. -/
/-- Three points p,q,r in Z^3 are collinear iff q-p and r-p are linearly
dependent, i.e. all 2x2 minors of the matrix with rows q-p and r-p vanish. -/
def CollinearInt (p q r : Fin 3 → ℤ) : Prop :=
  ∀ i j : Fin 3, (q i - p i) * (r j - p j) = (q j - p j) * (r i - p i)

/-- Historical statement of Erdős Problem 193, reported to be false (unrefereed). -/
def conjecture : Prop :=
  ∀ (S : Finset (Fin 3 → ℤ)) (a : ℕ → Fin 3 → ℤ),
    Set.Infinite (Set.range a) →
    (∀ n : ℕ, (fun i => a (n + 1) i - a n i) ∈ S) →
    ∃ i j k : ℕ, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      a i ≠ a j ∧ a i ≠ a k ∧ a j ≠ a k ∧
      CollinearInt (a i) (a j) (a k)

-- Carried source audit `UM-00001985-Q001` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): Cambie-Kalviainen's preprint constructs a walk in Z^3 with 16 fixed step vectors
(z-steps 1..7, so every vertex is distinct and the range is infinite) and no three collinear
vertices; their public Lean file proves exactly that statement (sorry-free text, not compiled
here). Our encoding (finite S, infinite range, distinct indices and points, collinearity via
vanishing 2x2 minors of q-p, r-p) is matched by that witness, so the target is claimed to be false.
erdosproblems.com and upstream FormalConjectures both record the negative answer. This records
external mathematics; no external Lean proof was replayed or imported by this migration. Source:
S. Cambie, E. Kalviainen, An infinite small-step Z^3-walk with no collinear triple,
arXiv:2609.01766 (2026), https://arxiv.org/abs/2609.01766; erdos193_unconditional (Lean),
https://github.com/ekalvi/erdos-193/blob/fca4e1bd2b423c000a6bef18cf2f3bc0f4bd363e/formal/Hilbert193/Hilbert193/Continuity.lean;
Erdos Problems #193, https://www.erdosproblems.com/193. Moved from
`OpenConjectures/Combinatorics/ErdosProblem193`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Combinatorics.ErdosProblem193Wanted
