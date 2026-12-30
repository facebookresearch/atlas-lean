/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008.SeparatedBranches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuum many non-isomorphic subspaces

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record `AMR-138-0008`, UM-00800745), CC BY 4.0.

Type failure gives arrays whose row maxima control coefficients, while cotype failure gives
basic families with small sign averages. Place the blocks successively in kernels of norming
functionals. Four orthogonal outgoing columns encode each binary choice and its two successors.
The trace increments are summable in both constructions, so finite approximations distinguish
the branches in each isomorphism class.
-/

@[expose] public section

namespace MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted

open SignBlocks

/-- Dodos–Lopez-Abad–Todorcevic, Problem 8: every separable real Banach space that, for some
`0 < ε < 1`, fails type `2 - ε` or fails cotype `2 + ε` contains continuum many pairwise
non-isomorphic closed subspaces. (The source asks this for some `ε > 0`, with classical type and
cotype. For that classical problem, restricting to `ε < 1` loses nothing for `1 ≤ ε < 2`: every
space has type `p` for `0 < p ≤ 1`, and failing cotype `2 + ε` implies failing cotype `2 + ε'` for
every `0 < ε' < ε`, for example `ε' = min (ε / 2) (1 / 2)`. The Lean predicates accept every real
exponent, so some upper bound on `ε` is needed: at `ε = 2` the type exponent is `0`, and
`HasType ℝ 0` fails.) -/
def continuumManyNonIsomorphicSubspaces : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X],
    (∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (¬ HasType X (2 - ε) ∨ ¬ HasCotype X (2 + ε))) →
      ∃ (ι : Type) (Y : ι → Submodule ℝ X), Cardinal.mk ι = Cardinal.continuum ∧
        (∀ i, IsClosed (Y i : Set X)) ∧ ∀ i j, i ≠ j → IsEmpty (Y i ≃L[ℝ] Y j)

/--
**Continuum many non-isomorphic subspaces if type $2-\epsilon$ or cotype $2+\epsilon$ fails.**
Every separable real Banach space that, for some $0 < \varepsilon < 1$, fails type $2 - \varepsilon$
or fails cotype $2 + \varepsilon$ has continuum many pairwise non-isomorphic closed linear
subspaces.

Source: P. Dodos, J. Lopez-Abad and S. Todorcevic, Banach spaces and Ramsey theory: some open
problems, RACSAM 104 (2010), doi:10.5052/RACSAM.2010.27, arXiv:1006.2668, Problem 8; W. Cuellar
Carrera, Non-ergodic Banach spaces are near Hilbert, Trans. Amer. Math. Soc. 370 (2018), 8691–8707,
doi:10.1090/tran/7319, arXiv:1611.05500, Section 1, Remark 7 and Theorem 16. The step from the
hypothesis above to not being near Hilbert is not stated in these sources.
-/
public theorem continuumManyNonIsomorphicSubspaces_holds :
    continuumManyNonIsomorphicSubspaces := by
  intro X _ _ _ _
  rintro ⟨ε, hε, hε', ht | hc⟩
  · have hp : 1 < 2 - ε := by linarith
    have hp' : 2 - ε < 2 := by linarith
    have h₁ : 1 / 2 < 1 / (2 - ε) := one_div_lt_one_div_of_lt (by linarith) hp'
    exact separated (low_traces (X := X) h₁
      fun K _ _ _ _ => low_block hp hp' (type_on_null hp hp' ht K)).some
  · have hq : 2 < 2 + ε := by linarith
    obtain ⟨b, hb, hb'⟩ := exists_between (one_div_lt_one_div_of_lt (by norm_num) hq)
    have h₀ : 0 < b := lt_trans (by positivity) hb
    exact separated (high_traces (X := X) h₀ hb' exists_mixing.some
      fun K _ _ => high_block h₀ hb' (weak_on_null hq hb hb' hc K)).some

end MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted
