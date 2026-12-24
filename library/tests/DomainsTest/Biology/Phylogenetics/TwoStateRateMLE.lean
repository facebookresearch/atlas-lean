/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TwoStateRateMLE

/-!
# Tests for the two-state symmetric model on a phylogenetic tree

* For every real `μ`, the transition matrix at time `0` is the identity matrix, and `rateMatrix μ`
  has the entry `-μ` on the diagonal and `μ` off it.
* The cherry with the taxa `0` and `1` on branches of lengths `a` and `b`, for all reals `a`, `b`
  and `μ`: it is a phylogenetic tree; the likelihood of leaf states `Y` is `1/4 + e^{-2μ(a+b)}/4`
  when `Y 0 = Y 1` and `1/4 - e^{-2μ(a+b)}/4` otherwise; these likelihoods sum to `1`; and its
  short-edge sum is `f(μ a)^2 + f(μ b)^2`. A tree with one leaf has likelihood `1/2` for every
  rate and all leaf states.
* For positive `a` and `b`, the likelihoods on the cherry are positive for every `μ > 0`, and the
  log-likelihood has a maximizer over `[μlo, μhi]` whenever `0 < μlo ≤ μhi`.
* For leaf states that differ on the two leaves of the cherry and `μ(a + b) > 0`, the
  log-likelihood of the cherry minus those of its two one-leaf subtrees is
  `log (1 - e^{-2μ(a+b)})`; when moreover `μ(a + b) ≤ (log 2) / 2`, the absolute value of this
  difference equals `f(μ(a + b))`, the bound of `abs_logLik_node_sub_le`.
* The bound `abs_logLik_div_sub_le` on the cherry with unit branch lengths, for rates at least
  `1`: the log-likelihoods divided by its `2` leaves differ by at most `(2 / 1) |μ₁ - μ₂|`.
* The second assumption: the cherry satisfies it with `c = 1/4` and `d_lo = d_hi = a + b`, and the
  balanced tree `((0, 1), (2, 3))` with unit branch lengths satisfies it with `c = 1/4` and
  `d_lo = d_hi = 2`, through the paths between the two leaves of each of its cherries. On the
  balanced tree, the root lies on the path between the leaves `0` and `2`, which has length `4`,
  and not on the path between the leaves `0` and `1`.
* Non-vacuity: the cherry with unit branch lengths satisfies every condition that the consistency
  theorem puts on a tree, with `γ = 1`, `c₁ = 2 f(1)^2 + 1`, `c₂ = 1/4`, `d_lo = d_hi = 2` and the
  rates in `[1, 2]`.
-/

@[expose] public section

open Finset ProbabilityTheory Cslib.Bioinformatics.Phylogenetics FelsensteinPruning
open Domains.Biology.Phylogenetics.TwoStateRateMLE

namespace DomainsTest.Biology.Phylogenetics.TwoStateRateMLE

/-! ## The transition matrix -/

example (μ : ℝ) (i j : Fin 2) :
    ctmcTransition (rateMatrix μ) 0 i j = if i = j then 1 else 0 := by
  rw [ctmcTransition_rateMatrix]
  split_ifs <;> norm_num

example (μ : ℝ) (i j : Fin 2) : rateMatrix μ i j = if i = j then -μ else μ := by
  fin_cases i <;> fin_cases j <;> simp [rateMatrix]

/-! ## A cherry -/

/-- The cherry with the taxa `0` and `1` on branches of lengths `a` and `b`. -/
def cherryTree (a b : ℝ) : BranchLengthTree (Fin 2) :=
  .node a (.leaf 0) b (.leaf 1)

theorem isPhylogeny_cherryTree (a b : ℝ) : IsPhylogeny (cherryTree a b) :=
  ⟨by simp [cherryTree, leafLabels], fun x => by fin_cases x <;> simp [cherryTree, leafLabels]⟩

theorem lengthsPos_cherryTree {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (cherryTree a b).LengthsPos := by
  simp [cherryTree, BranchLengthTree.LengthsPos, ha, hb]

/-- For all reals `a`, `b` and `μ` and all leaf states `Y`, the likelihood of `Y` on the cherry is
`1/4 + e^{-2μ(a+b)}/4` when `Y 0 = Y 1` and `1/4 - e^{-2μ(a+b)}/4` otherwise. -/
theorem leafProb_cherryTree (a b μ : ℝ) (Y : Fin 2 → Fin 2) :
    leafProb (cherryTree a b) μ Y =
      if Y 0 = Y 1 then 1 / 4 + 1 / 4 * Real.exp (-2 * μ * (a + b))
      else 1 / 4 - 1 / 4 * Real.exp (-2 * μ * (a + b)) := by
  have hab : Real.exp (-2 * μ * (a + b)) = Real.exp (-2 * μ * a) * Real.exp (-2 * μ * b) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [leafProb, BranchLengthTree.columnLik, likelihood_eq_sum_prune, cherryTree,
    BranchLengthTree.toTree, prune, ctmcTransition_rateMatrix, Fin.sum_univ_two, hab]
  generalize Y 0 = y₀
  generalize Y 1 = y₁
  fin_cases y₀ <;> fin_cases y₁ <;> simp <;> ring

example (a b μ : ℝ) : ∑ Y : Fin 2 → Fin 2, leafProb (cherryTree a b) μ Y = 1 :=
  sum_leafProb (isPhylogeny_cherryTree a b) μ

example {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (Y : Fin 2 → Fin 2) :
    0 < leafProb (cherryTree a b) μ Y :=
  leafProb_pos hμ (lengthsPos_cherryTree ha hb) Y

example {a b μlo μhi : ℝ} (ha : 0 < a) (hb : 0 < b) (hlo : 0 < μlo) (hle : μlo ≤ μhi)
    (Y : Fin 2 → Fin 2) :
    ∃ μhat ∈ Set.Icc μlo μhi,
      IsMaxOn (fun μ => logLik (cherryTree a b) μ Y) (Set.Icc μlo μhi) μhat :=
  exists_isMaxOn_logLik hlo hle (lengthsPos_cherryTree ha hb) Y

/-- For every label `x`, every real `μ` and all leaf states `Y`, the tree with the single leaf `x`
has likelihood `1 / 2`. -/
theorem leafProb_leaf (x : Fin 2) (μ : ℝ) (Y : Fin 2 → Fin 2) :
    leafProb (.leaf x) μ Y = 1 / 2 := by
  simp only [leafProb, BranchLengthTree.columnLik, likelihood_eq_sum_prune,
    BranchLengthTree.toTree, prune, Fin.sum_univ_two]
  generalize Y x = y
  fin_cases y <;> simp

/-- For reals `a`, `b` and `μ` with `μ(a + b) > 0` and leaf states `Y` with `Y 0 ≠ Y 1`, the
log-likelihood of the cherry minus those of its two one-leaf subtrees is
`log (1 - e^{-2μ(a+b)})`. -/
theorem logLik_cherryTree_sub_of_ne {a b μ : ℝ} (h : 0 < μ * (a + b)) (Y : Fin 2 → Fin 2)
    (hY : Y 0 ≠ Y 1) :
    logLik (cherryTree a b) μ Y - logLik (.leaf 0) μ Y - logLik (.leaf 1) μ Y =
      Real.log (1 - Real.exp (-2 * μ * (a + b))) := by
  have h4 : (1 / 4 - 1 / 4 * Real.exp (-2 * μ * (a + b))) =
      (1 - Real.exp (-2 * μ * (a + b))) * (1 / 2 * (1 / 2)) := by ring
  have h0 : 1 - Real.exp (-2 * μ * (a + b)) ≠ 0 := by
    have : Real.exp (-2 * μ * (a + b)) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    rw [Real.exp_zero] at this
    linarith
  simp only [logLik, leafProb_cherryTree, hY, ↓reduceIte, leafProb_leaf, h4]
  rw [Real.log_mul h0 (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  ring

/-- For reals `a`, `b` and `μ` with `0 < μ(a + b) ≤ (log 2) / 2` and leaf states `Y` with
`Y 0 ≠ Y 1`, the bound of `abs_logLik_node_sub_le` is attained on the cherry: the absolute value
of its log-likelihood minus those of its two one-leaf subtrees equals `f(μ(a + b))`. -/
example {a b μ : ℝ} (h : 0 < μ * (a + b)) (h2 : μ * (a + b) ≤ Real.log 2 / 2)
    (Y : Fin 2 → Fin 2) (hY : Y 0 ≠ Y 1) :
    |logLik (cherryTree a b) μ Y - logLik (.leaf 0) μ Y - logLik (.leaf 1) μ Y| =
      shortEdgeTerm (μ * (a + b)) := by
  have hx : -2 * μ * (a + b) = -2 * (μ * (a + b)) := by ring
  rw [logLik_cherryTree_sub_of_ne h Y hY, hx]
  set x := μ * (a + b)
  have he1 : Real.exp (-2 * x) < 1 := by
    have : Real.exp (-2 * x) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_zero] at this
  have he2 : 1 / 2 ≤ Real.exp (-2 * x) := by
    have : Real.exp (-Real.log 2) ≤ Real.exp (-2 * x) := Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_neg, Real.exp_log (by norm_num), ← one_div] at this
  have hpos : 0 < 1 - Real.exp (-2 * x) := by linarith
  have hneg : Real.log (1 - Real.exp (-2 * x)) < 0 := Real.log_neg hpos (by linarith)
  have hle : Real.log 2 ≤ Real.log (1 / (1 - Real.exp (-2 * x))) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hpos).mpr (by linarith))
  rw [abs_of_neg hneg, shortEdgeTerm, max_eq_right hle, one_div, Real.log_inv]

/-- For rates `μ₁, μ₂ ≥ 1` and all leaf states `Y`, the log-likelihoods of the cherry with unit
branch lengths, divided by its `2` leaves, differ by at most `(2 / 1) |μ₁ - μ₂|`. -/
example {μ₁ μ₂ : ℝ} (h₁ : 1 ≤ μ₁) (h₂ : 1 ≤ μ₂) (Y : Fin 2 → Fin 2) :
    |logLik (cherryTree 1 1) μ₁ Y / 2 - logLik (cherryTree 1 1) μ₂ Y / 2| ≤
      2 / 1 * |μ₁ - μ₂| := by
  simpa [cherryTree, leafLabels] using
    abs_logLik_div_sub_le one_pos h₁ h₂ (lengthsPos_cherryTree one_pos one_pos) Y

example (a b μ : ℝ) :
    shortEdgeSum (cherryTree a b) μ = shortEdgeTerm (μ * a) ^ 2 + shortEdgeTerm (μ * b) ^ 2 := by
  simp [shortEdgeSum, cherryTree, branches]

theorem pathLength_cherryTree (a b : ℝ) :
    pathLength (cherryTree a b) [false] [true] = a + b := by
  simp [pathLength, cherryTree, branches, List.filter, List.isPrefixOf]

/-- For all reals `a` and `b`, the cherry satisfies the second assumption with `c = 1/4` and
`d_lo = d_hi = a + b`: its two leaves form one pair, more than a quarter of its two leaves, joined
by a path of length `a + b`. -/
theorem hasDisjointLeafPairs_cherryTree (a b : ℝ) :
    HasDisjointLeafPairs (cherryTree a b) (1 / 4) (a + b) (a + b) := by
  refine ⟨1, fun _ => [false], fun _ => [true], ?_, fun _ => ?_,
    fun k l hkl => absurd (Subsingleton.elim k l) hkl⟩
  · norm_num [cherryTree, leafLabels]
  · rw [pathLength_cherryTree]
    simp [leaves, cherryTree]

/-- The cherry with unit branch lengths satisfies the conditions that the consistency theorem
puts on a tree, with `γ = 1`, `c₁ = 2 f(1)^2 + 1`, `c₂ = 1/4`, `d_lo = d_hi = 2` and the rates in
`[1, 2]`: it is a phylogenetic tree with positive branch lengths, its short-edge sum is below
`c₁ n^γ` for `n = 2` and every rate in `[1, 2]`, and its two leaves form one pair, more than
`c₂ n`, joined by a path of length `2`. -/
example : IsPhylogeny (cherryTree 1 1) ∧ (cherryTree 1 1).LengthsPos ∧
    (∀ μ ∈ Set.Icc (1 : ℝ) 2,
      shortEdgeSum (cherryTree 1 1) μ < (2 * shortEdgeTerm 1 ^ 2 + 1) * (2 : ℝ) ^ (1 : ℝ)) ∧
    HasDisjointLeafPairs (cherryTree 1 1) (1 / 4) 2 2 := by
  refine ⟨isPhylogeny_cherryTree 1 1, lengthsPos_cherryTree one_pos one_pos, fun μ hμ => ?_,
    by simpa [one_add_one_eq_two] using hasDisjointLeafPairs_cherryTree (1 : ℝ) 1⟩
  have hf : shortEdgeTerm μ ≤ shortEdgeTerm 1 :=
    shortEdgeTerm_antitoneOn (show (1 : ℝ) ∈ Set.Ioi 0 from one_pos)
      (show μ ∈ Set.Ioi 0 from lt_of_lt_of_le one_pos hμ.1) hμ.1
  have h0 : 0 ≤ shortEdgeTerm μ :=
    (Real.log_nonneg (by norm_num)).trans (log_two_le_shortEdgeTerm μ)
  have hsq : shortEdgeTerm μ ^ 2 ≤ shortEdgeTerm 1 ^ 2 := pow_le_pow_left₀ h0 hf 2
  have hS : shortEdgeSum (cherryTree 1 1) μ = shortEdgeTerm μ ^ 2 + shortEdgeTerm μ ^ 2 := by
    simp [shortEdgeSum, cherryTree, branches]
  rw [hS, Real.rpow_one]
  linarith [sq_nonneg (shortEdgeTerm 1)]

/-! ## Paths on the balanced tree with four leaves -/

/-- The balanced tree `((0, 1), (2, 3))` with unit branch lengths. -/
def quartetTree : BranchLengthTree (Fin 4) :=
  .node 1 (.node 1 (.leaf 0) 1 (.leaf 1)) 1 (.node 1 (.leaf 2) 1 (.leaf 3))

/-- For a bit `b` and binary words `p`, `q` and `u`: if `u` names a node on the path between the
nodes named `b :: p` and `b :: q`, then `u` starts with `b`. -/
theorem eq_cons_of_onPath {b : Bool} {p q u : List Bool} (h : OnPath (b :: p) (b :: q) u) :
    ∃ u', u = b :: u' := by
  obtain ⟨hpre, hlen⟩ := h
  have h1 : 1 ≤ u.length := hlen [b] (by simp) (by simp)
  obtain ⟨c, u', rfl⟩ : ∃ c u', u = c :: u' := by
    cases u with
    | nil => simp at h1
    | cons c u' => exact ⟨c, u', rfl⟩
  refine ⟨u', ?_⟩
  rcases hpre with hp | hp <;> simp [List.cons_prefix_cons] at hp <;> simp [hp.1]

/-- The root lies on the path between the leaves `0` and `2`, which are in different cherries. -/
example : OnPath [false, false] [true, false] [] := by
  refine ⟨Or.inl (List.nil_prefix), fun v hv hv' => ?_⟩
  cases v with
  | nil => simp
  | cons c v => simp [List.cons_prefix_cons] at hv hv'; simp_all

/-- The root does not lie on the path between the leaves `0` and `1` of one cherry. -/
example : ¬ OnPath [false, false] [false, true] [] := fun h => by
  obtain ⟨u', hu'⟩ := eq_cons_of_onPath h
  simp at hu'

example : pathLength quartetTree [false, false] [true, false] = 4 := by
  norm_num [pathLength, quartetTree, branches, List.filter, List.isPrefixOf]

/-- The balanced tree satisfies the second assumption with `c = 1/4` and `d_lo = d_hi = 2`, through
the two within-cherry paths: the path between the leaves `0` and `1` and the path between the
leaves `2` and `3` each have length `2`, no node lies on both, and these `2` pairs are more than a
quarter of the `4` leaves. -/
theorem hasDisjointLeafPairs_quartetTree : HasDisjointLeafPairs quartetTree (1 / 4) 2 2 := by
  refine ⟨2, ![[false, false], [true, false]], ![[false, true], [true, true]], ?_, ?_, ?_⟩
  · norm_num [quartetTree, leafLabels]
  · intro k
    fin_cases k <;>
      norm_num [leaves, quartetTree, pathLength, branches, List.filter, List.isPrefixOf]
  · intro k l hkl u ⟨hk, hl⟩
    fin_cases k <;> fin_cases l
    · exact hkl rfl
    · obtain ⟨u₁, rfl⟩ := eq_cons_of_onPath hk
      obtain ⟨u₂, hu₂⟩ := eq_cons_of_onPath hl
      simp at hu₂
    · obtain ⟨u₁, rfl⟩ := eq_cons_of_onPath hk
      obtain ⟨u₂, hu₂⟩ := eq_cons_of_onPath hl
      simp at hu₂
    · exact hkl rfl

end DomainsTest.Biology.Phylogenetics.TwoStateRateMLE
