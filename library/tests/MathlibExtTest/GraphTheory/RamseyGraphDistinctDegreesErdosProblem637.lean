/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RamseyGraphDistinctDegreesErdosProblem637

namespace MathlibExtTest.GraphTheory.RamseyGraphDistinctDegreesErdosProblem637

open MathlibExt.GraphTheory.RamseyGraphDistinctDegreesErdosProblem637Wanted

/-- Corollary: for every fixed `k`, every large enough graph with no clique and no independent set
of `10 log n` vertices has an induced subgraph with at least `k` distinct degrees. -/
example (k : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    (G.cliqueNum : ℝ) < 10 * Real.log n → (G.indepNum : ℝ) < 10 * Real.log n →
      ∃ U : Finset (Fin n), k ≤ inducedDistinctDegrees G U := by
  obtain ⟨c, hc, h⟩ := ramseyGraphInducedManyDegrees_holds 10 (by norm_num)
  have hsqrt : Filter.Tendsto (fun n : ℕ => c * √n) Filter.atTop Filter.atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  filter_upwards [h, hsqrt.eventually_ge_atTop (k : ℝ)] with n hn hk G hcl hin
  obtain ⟨U, -, hU⟩ := hn G hcl hin
  exact ⟨U, by exact_mod_cast hk.trans hU⟩

/-! `inducedDistinctDegrees` on the path `0 - 1 - 2`. -/

/-- The path `0 - 1 - 2`. -/
private def path : SimpleGraph (Fin 3) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private instance instDecidableRelPathAdj : DecidableRel path.Adj := fun a b =>
  inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))

private lemma inducedDistinctDegrees_path (U : Finset (Fin 3)) :
    inducedDistinctDegrees path U = (U.image fun v => (U.filter (path.Adj v)).card).card := by
  unfold inducedDistinctDegrees
  congr!

/-- The degrees are `1, 2, 1`. -/
example : inducedDistinctDegrees path Finset.univ = 2 := by
  rw [inducedDistinctDegrees_path]
  decide

/-- Degrees are taken in the induced subgraph: `0` and `1` have different degrees in the path, but
both have degree `1` in the subgraph induced by `{0, 1}`. -/
example : inducedDistinctDegrees path {0, 1} = 1 := by
  rw [inducedDistinctDegrees_path]
  decide

/-- The empty subgraph has no degrees. -/
example : inducedDistinctDegrees path ∅ = 0 := by
  rw [inducedDistinctDegrees_path]
  decide

end MathlibExtTest.GraphTheory.RamseyGraphDistinctDegreesErdosProblem637
