/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.SOOInvariance
import CSLibExt.MachineLearning.OptimisticOptimization.DOO
import CSLibExtTest.MachineLearning.OptimisticOptimization.AssumptionsTests
import CSLibExtTest.MachineLearning.OptimisticOptimization.SOODepthTests
import CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalCellsTests
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for the invariance of SOO

The identity and the exponential as changes of scale; a constant function; the loss bound of SOO
recovered for the identity, and applied to the one-point fixture after the exponential; DOO on
the dyadic partition of `[0, 1)` with `f(x) = -|x - 3/4|` and `δ(h) = 2^{-h}`, whose third
expansion has depth `2` for `f` and is the node `(1, 0)` for `f / 10`, although SOO has the same
runs on both; the function with a slow peak.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.SOOInvarianceTests

open Set Finset Cslib.MachineLearning.OptimisticOptimization
open Cslib.MachineLearning.OptimisticOptimization.HierarchicalPartition
open CSLibExtTest.MachineLearning.OptimisticOptimization

/-! ## Changes of scale -/

/-- The identity changes no run. -/
example {X : Type*} {K : ℕ} (P : HierarchicalPartition X K) (f : X → ℝ) (hmax : ℕ → ℕ) (n : ℕ)
    (e : ℕ → Node K) (r : Node K) :
    P.IsSOORun (id ∘ f) hmax n e r ↔ P.IsSOORun f hmax n e r :=
  isSOORun_comp_iff (strictMono_id.strictMonoOn _)

/-- The exponential changes no run. -/
example {X : Type*} {K : ℕ} (P : HierarchicalPartition X K) (f : X → ℝ) (hmax : ℕ → ℕ) (n : ℕ)
    (e : ℕ → Node K) (r : Node K) :
    P.IsSOORun (Real.exp ∘ f) hmax n e r ↔ P.IsSOORun f hmax n e r :=
  isSOORun_comp_iff (Real.exp_strictMono.strictMonoOn _)

/-- A run of SOO on a constant function is a run on every other constant function. -/
example {X : Type*} {K : ℕ} (P : HierarchicalPartition X K) (c c' : ℝ) (hmax : ℕ → ℕ) (n : ℕ)
    (e : ℕ → Node K) (r : Node K) :
    P.IsSOORun (fun _ ↦ c') hmax n e r ↔ P.IsSOORun (fun _ ↦ c) hmax n e r :=
  isSOORun_iff_of_le_iff fun _ _ _ _ ↦ by simp

/-! ## The loss bound -/

/-- For the identity, the theorem gives the loss bound of SOO under its hypotheses. -/
example {X : Type*} {K : ℕ} {P : HierarchicalPartition X K} {ℓ : SemiMetric X} {f : X → ℝ}
    (hf : IsLocallySmoothAroundMax ℓ f) {δ : ℕ → ℝ} (hδ : P.BoundsDiameters ℓ δ) {ν d C : ℝ}
    (hshape : P.WellShaped ℓ δ ν) (hcond : NearOptimalityCondition ℓ f ν (δ 0) d C)
    (hd : 0 ≤ d) (hC : 0 < C) {H n : ℕ} (hH : 1 ≤ H) {e : ℕ → Node K} {r : Node K}
    (hrun : P.IsSOORun f (fun _ ↦ H) n e r) :
    ∃ hn, IsLeast {h : ℕ | (n : ℝ) ≤ C * H * ∑ l ∈ range (h + 1), Real.rpow (δ l) (-d)} hn ∧
      loss f (P.center r.1 r.2) ≤ δ (min hn (H + 1)) := by
  obtain ⟨hn, hleast, ⟨xstar, hxs⟩, hbound⟩ :=
    hrun.loss_comp_le (φ := id) (strictMono_id.strictMonoOn _) hf hδ hshape hcond hd hC hH
  refine ⟨hn, hleast, ?_⟩
  rw [loss_eq_max_sub hxs]
  exact (hbound xstar hxs).1

/-- After the exponential, on the one-point fixture of the loss bound of SOO (constant objective
`0`, `δ = 1`, `H = 1`, budget `2`): the theorem applies to `exp ∘ f`, and its first conclusion
bounds the difference of the exponentials at the maximizer and at the returned point by
`δ (min (h(2)) 2) = 1`. -/
example : Real.exp (SOODepthTests.f ()) - Real.exp (SOODepthTests.f
      (NearOptimalCellsTests.unitPartition.center (Node.root : Node 1).1
        (Node.root : Node 1).2)) ≤ 1 := by
  have hg : IsLocallySmoothAroundMax NearOptimalCellsTests.unitMetric
      (Real.exp ∘ SOODepthTests.f) :=
    ⟨(), fun x ↦ ⟨le_rfl, by simp [SOODepthTests.f]⟩⟩
  obtain ⟨hn, hleast, -, hbound⟩ := SOODepthTests.isSOORun.loss_comp_le
    (Real.exp_strictMono.strictMonoOn _) hg SOODepthTests.boundsDiameters
    (NearOptimalCellsTests.unit_wellShaped SOODepthTests.δ 1)
    (NearOptimalCellsTests.unit_nearOptimalityCondition _) le_rfl one_pos le_rfl
  exact (hbound () fun _ ↦ le_rfl).1

/-! ## DOO changes under a change of scale -/

/-- The objective `x ↦ c (-|x - 3/4|)` on `[0, 1)`, for a real `c`. -/
noncomputable def peak (c : ℝ) (x : Ico (0 : ℝ) 1) : ℝ := c * -|(x : ℝ) - 3 / 4|

/-- `δ(h) = 2^{-h}`. -/
noncomputable def δ (h : ℕ) : ℝ := 1 / 2 ^ h

/-- The center of the dyadic cell `(h, i)` is `(2 i + 1) / 2^{h+1}`. -/
theorem center_val (h : ℕ) (i : Fin (2 ^ h)) :
    (dyadic.center h i : ℝ) = (2 * (i : ℝ) + 1) / 2 ^ (h + 1) := by
  have h1 := two_pow_mul_dyadicCenter h i
  rw [dyadic_center, eq_div_iff (by positivity), pow_succ]
  linear_combination 2 * h1

/-- The b-value of a node for the objective `peak c`. -/
theorem bValue_peak (c : ℝ) (m : Node 2) :
    dyadic.bValue (peak c) δ m =
      c * -|(2 * (m.2 : ℝ) + 1) / 2 ^ (m.1 + 1) - 3 / 4| + 1 / 2 ^ m.1 := by
  simp only [HierarchicalPartition.bValue, peak, δ, center_val]

/-- The leaves of the tree after `s` expansions are its nodes that were not expanded. -/
theorem isLeaf_iff {e : ℕ → Node 2} {s : ℕ} {m : Node 2} :
    IsLeaf (expansionTrees e s) m ↔
      (m = Node.root ∨ ∃ s' < s, ∃ k, (e s').child k = m) ∧ ∀ s' < s, e s' ≠ m := by
  rw [isLeaf_expansionTrees_iff (by norm_num), mem_expansionTrees]

/-- In every run of DOO with budget `3` for `peak c` with `c > 0`, the first two expansions are
the root and the node `(1, 1)` of the cell `[1/2, 1)`. -/
theorem first_two {c : ℝ} (hc : 0 < c) {e : ℕ → Node 2} {r : Node 2}
    (h : dyadic.IsDOORun (peak c) δ 3 e r) :
    e 0 = Node.root ∧ e 1 = Node.root.child 1 := by
  have he0 : e 0 = Node.root := by
    have := (h.isLeaf (by norm_num : 0 < 3)).1
    rwa [expansionTrees_zero, mem_singleton_iff] at this
  refine ⟨he0, ?_⟩
  have hleaf1 : IsLeaf (expansionTrees e 1) (Node.root.child 1) := by
    refine isLeaf_iff.2 ⟨Or.inr ⟨0, by norm_num, 1, by rw [he0]⟩, fun s' hs' ↦ ?_⟩
    obtain rfl : s' = 0 := by omega
    rw [he0]
    exact (Node.child_ne_root _ _).symm
  have hle := h.bValue_le (by norm_num : 1 < 3) hleaf1
  obtain ⟨hmem, hne⟩ := isLeaf_iff.1 (h.isLeaf (by norm_num : 1 < 3))
  rcases hmem with hroot | ⟨s', hs', k, hk⟩
  · exact absurd hroot.symm (by rw [← he0]; exact hne 0 (by norm_num))
  · obtain rfl : s' = 0 := by omega
    rw [he0] at hk
    rw [← hk] at hle ⊢
    fin_cases k
    · rw [bValue_peak, bValue_peak] at hle
      simp only [Node.child, Node.root] at hle
      norm_num at hle
      linarith
    · rfl

/-- The leaves of the tree after `2` expansions, when the first two expansions are the root and
`(1, 1)`. -/
theorem leaf_two {e : ℕ → Node 2} (he0 : e 0 = Node.root) (he1 : e 1 = Node.root.child 1)
    {m : Node 2} (hm : IsLeaf (expansionTrees e 2) m) :
    m = Node.root.child 0 ∨ ∃ k, m = (Node.root.child 1).child k := by
  obtain ⟨hmem, hne⟩ := isLeaf_iff.1 hm
  rcases hmem with hroot | ⟨s', hs', k, hk⟩
  · exact absurd (he0.trans hroot.symm) (hne 0 (by norm_num))
  · rcases (show s' = 0 ∨ s' = 1 by omega) with rfl | rfl
    · rw [he0] at hk
      fin_cases k
      · exact Or.inl hk.symm
      · exact absurd (he1.trans hk) (hne 1 (by norm_num))
    · rw [he1] at hk
      exact Or.inr ⟨k, hk.symm⟩

/-- A node expanded by neither of the first two expansions is a leaf of the tree after `2`
expansions when it is a child of the root or of `(1, 1)`. -/
theorem isLeaf_two {e : ℕ → Node 2} (he0 : e 0 = Node.root) (he1 : e 1 = Node.root.child 1)
    {m : Node 2} (hm : m = Node.root.child 0 ∨ ∃ k, m = (Node.root.child 1).child k) :
    IsLeaf (expansionTrees e 2) m := by
  refine isLeaf_iff.2 ⟨?_, fun s' hs' ↦ ?_⟩
  · rcases hm with rfl | ⟨k, rfl⟩
    · exact Or.inr ⟨0, by norm_num, 0, by rw [he0]⟩
    · exact Or.inr ⟨1, by norm_num, k, by rw [he1]⟩
  · rcases (show s' = 0 ∨ s' = 1 by omega) with rfl | rfl
    · rw [he0]
      rcases hm with rfl | ⟨k, rfl⟩ <;> exact (Node.child_ne_root _ _).symm
    · rw [he1]
      rcases hm with rfl | ⟨k, rfl⟩
      · intro h
        exact absurd (Node.child_inj.1 h).2 (by decide)
      · intro h
        have := congrArg Sigma.fst h
        simp [Node.child] at this

/-- **For `f(x) = -|x - 3/4|`, the third node that DOO expands has depth `2`.** In every run of
DOO with budget `3` on the dyadic partition of `[0, 1)` with `δ(h) = 2^{-h}`, the third expanded
node has depth `2`: the b-values `-1/8 + 1/4 = 1/8` of the children of `(1, 1)` exceed the b-value
`0` of `(1, 0)`. -/
theorem third_expansion_depth_two {e : ℕ → Node 2} {r : Node 2}
    (h : dyadic.IsDOORun (peak 1) δ 3 e r) : (e 2).1 = 2 := by
  obtain ⟨he0, he1⟩ := first_two one_pos h
  have hle := h.bValue_le (by norm_num : 2 < 3)
    (isLeaf_two he0 he1 (Or.inr ⟨0, rfl⟩))
  rcases leaf_two he0 he1 (h.isLeaf (by norm_num : 2 < 3)) with h2 | ⟨k, h2⟩
  · rw [h2, bValue_peak, bValue_peak] at hle
    simp only [Node.child, Node.root] at hle
    norm_num at hle
  · rw [h2]
    rfl

/-- **For `f(x) / 10`, the third node that DOO expands is `(1, 0)`.** In every run of DOO with
budget `3` on the dyadic partition of `[0, 1)` with `δ(h) = 2^{-h}` for `x ↦ -|x - 3/4| / 10`,
the third expanded node is `(1, 0)`, of the cell `[0, 1/2)`: its b-value `-1/20 + 1/2 = 9/20`
exceeds the b-values `-1/80 + 1/4 = 19/80` of the children of `(1, 1)`. -/
theorem third_expansion_tenth {e : ℕ → Node 2} {r : Node 2}
    (h : dyadic.IsDOORun (peak (1 / 10)) δ 3 e r) : e 2 = Node.root.child 0 := by
  obtain ⟨he0, he1⟩ := first_two (by norm_num) h
  have hle := h.bValue_le (by norm_num : 2 < 3) (isLeaf_two he0 he1 (Or.inl rfl))
  rcases leaf_two he0 he1 (h.isLeaf (by norm_num : 2 < 3)) with h2 | ⟨k, h2⟩
  · exact h2
  · rw [h2, bValue_peak, bValue_peak] at hle
    fin_cases k <;> simp only [Node.child, Node.root] at hle <;> norm_num at hle

/-- Both statements are about runs that exist. -/
example (c : ℝ) : ∃ e r, dyadic.IsDOORun (peak c) δ 3 e r :=
  HierarchicalPartition.exists_isDOORun dyadic (peak c) δ 3

/-- SOO, in contrast, has the same runs on `-|x - 3/4|` and on `-|x - 3/4| / 10`. -/
example (hmax : ℕ → ℕ) (n : ℕ) (e : ℕ → Node 2) (r : Node 2) :
    dyadic.IsSOORun (peak (1 / 10)) hmax n e r ↔ dyadic.IsSOORun (peak 1) hmax n e r := by
  have hφ : StrictMonoOn (fun s : ℝ ↦ s / 10) (Set.range (peak 1)) := fun a _ b _ hab ↦ by
    simp only
    linarith
  have hfun : peak (1 / 10) = (fun s : ℝ ↦ s / 10) ∘ peak 1 := by
    funext x
    simp only [peak, Function.comp_apply]
    ring
  rw [hfun]
  exact isSOORun_comp_iff hφ

/-! ## The function with a slow peak -/

/-- At distance `2`, the value is `1 / log (1/e) = -1`. -/
example : slowPeak 0 2 = -1 := by
  have h : (2 : ℝ) / (2 * Real.exp 1) = Real.exp (-1) := by
    rw [Real.exp_neg]
    field_simp
  simp only [slowPeak, show (2 : ℝ) ≠ 0 by norm_num, ↓reduceIte, sub_zero, abs_two, h,
    Real.log_exp]
  norm_num

/-- No bound `100 |x|^{1/2}` holds near `0`: some `x` with `0 < |x| < 1/10` has
`s(0) - s(x) > 100 |x|^{1/2}`. -/
example : ∃ x : ℝ, 0 < |x - 0| ∧ |x - 0| < 1 / 10 ∧
    100 * |x - 0| ^ (1 / 2 : ℝ) < slowPeak 0 0 - slowPeak 0 x :=
  (slowPeak_rises_slowly 0).2.2 (1 / 2) (by norm_num) 100 (1 / 10) (by norm_num)

/-- The point `3/4` of `[0, 1)`. -/
noncomputable def xstar : Ico (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩

/-- The function with a slow peak at `3/4` on `[0, 1)`. -/
noncomputable def s (x : Ico (0 : ℝ) 1) : ℝ := slowPeak (3 / 4) x

/-- Every point of `[0, 1)` lies within distance `1` of `3/4`. -/
theorem abs_le_one (x : Ico (0 : ℝ) 1) : |(x : ℝ) - 3 / 4| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [x.2.1, x.2.2]

/-- On the dyadic partition of `[0, 1)`, the runs of SOO on `s` are those on `-|x - 3/4|`. -/
example (hmax : ℕ → ℕ) (n : ℕ) (e : ℕ → Node 2) (r : Node 2) :
    dyadic.IsSOORun s hmax n e r ↔ dyadic.IsSOORun (fun x ↦ -|(x : ℝ) - 3 / 4|) hmax n e r :=
  isSOORun_slowPeak_iff (S := Ico (0 : ℝ) 1) (fun x hx ↦ (abs_le_one ⟨x, hx⟩).trans (by norm_num))
    dyadic

/-- The value of `s` depends only on the distance to `3/4`. -/
theorem slowPeak_eq_abs (x : ℝ) : slowPeak (3 / 4) x = slowPeak 0 |x - 3 / 4| := by
  by_cases hx : x = 3 / 4
  · simp [slowPeak, hx]
  · have h : |x - 3 / 4| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hx)
    simp only [slowPeak, hx, h, ↓reduceIte, sub_zero, abs_abs]

/-- The change of scale `φ(v) = -2 e exp(1/v)` for `v ≠ 0`, `φ(0) = 0`. -/
noncomputable def φ (v : ℝ) : ℝ := if v = 0 then 0 else -(2 * Real.exp 1) * Real.exp (1 / v)

/-- `φ ∘ s = -|x - 3/4|`. -/
theorem φ_s (x : Ico (0 : ℝ) 1) : φ (s x) = -|(x : ℝ) - 3 / 4| := by
  by_cases hx : (x : ℝ) = 3 / 4
  · simp [φ, s, slowPeak, hx]
  · have ht : 0 < |(x : ℝ) - 3 / 4| := abs_pos.2 (sub_ne_zero.2 hx)
    have hlog : Real.log (|(x : ℝ) - 3 / 4| / (2 * Real.exp 1)) ≠ 0 := by
      have he : 1 < Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      refine (Real.log_neg (by positivity) ?_).ne
      rw [div_lt_one (by positivity)]
      linarith [abs_le_one x]
    have hs : s x = 1 / Real.log (|(x : ℝ) - 3 / 4| / (2 * Real.exp 1)) := by
      simp only [s, slowPeak, hx, ↓reduceIte]
    simp only [φ, hs, one_div_ne_zero hlog, ↓reduceIte, one_div_one_div]
    rw [Real.exp_log (by positivity)]
    field_simp

/-- `φ` is strictly increasing on the values of `s`. -/
theorem φ_strictMonoOn : StrictMonoOn φ (Set.range s) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  rw [φ_s, φ_s, neg_lt_neg_iff]
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have := (slowPeak_rises_slowly (3 / 4)).2.1 x y hlt (abs_le_one y |>.trans (by norm_num))
    simp only [s] at hxy
    linarith
  · simp only [s, slowPeak_eq_abs, heq] at hxy
    exact lt_irrefl _ hxy

/-- `-|x - 3/4|` is locally smooth around its maximizer `3/4` for `|x - y|`. -/
theorem smooth_s : IsLocallySmoothAroundMax absDist (φ ∘ s) :=
  ⟨xstar, fun x ↦ by
    simp only [Function.comp_apply, φ_s, absDist_apply, xstar]
    exact ⟨by simp [abs_nonneg], by simp⟩⟩

/-- `d = 0` and `C = 2` satisfy the `1`-near-optimality condition up to `δ(0) = 1/2` for
`-|x - 3/4|`: the `ε`-optimal points lie in an interval of length `2 ε`, and points whose open
balls of radius `ε` are disjoint are at least `2 ε` apart, so there are at most `2` of them. -/
theorem nearOptimality_s : NearOptimalityCondition absDist (φ ∘ s) 1 (halfLength 0) 0 2 := by
  intro ε hε _ S hS hdisj
  rw [neg_zero, Real.rpow_zero, mul_one]
  have hsup : (⨆ y, (φ ∘ s) y) = 0 := by
    rw [iSup_eq_of_isMaxOn (x₀ := xstar) (isMaxOn_univ_iff.2 fun y ↦ by
      simp only [Function.comp_apply, φ_s, xstar]
      simp [abs_nonneg])]
    simp [Function.comp_apply, φ_s, xstar]
  -- The points of `S` lie within `ε` of `3/4`.
  have hnear : ∀ x ∈ S, |(x : ℝ) - 3 / 4| ≤ ε := fun x hx ↦ by
    have := hS hx
    rw [mem_epsilonOptimalSet, hsup] at this
    simp only [Function.comp_apply, φ_s] at this
    linarith
  -- Two distinct points of `S` are at least `2 ε` apart.
  have hfar : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * ε ≤ |(x : ℝ) - y| := by
    intro x hx y hy hxy
    by_contra hlt
    push Not at hlt
    let z : Ico (0 : ℝ) 1 := ⟨((x : ℝ) + y) / 2, by linarith [x.2.1, y.2.1],
      by linarith [x.2.2, y.2.2]⟩
    have hz : ∀ w : Ico (0 : ℝ) 1, w = x ∨ w = y → absDist w z < 1 * ε := by
      rintro w (rfl | rfl) <;> rw [absDist_apply, one_mul] <;> simp only [z]
      · rw [show (w : ℝ) - (w + y) / 2 = (w - y) / 2 by ring, abs_div, abs_two]
        linarith
      · rw [show (w : ℝ) - (x + w) / 2 = (w - x) / 2 by ring, abs_div, abs_two, abs_sub_comm]
        linarith
    exact Set.disjoint_left.1 (hdisj hx hy hxy) (hz x (Or.inl rfl)) (hz y (Or.inr rfl))
  by_contra hcard
  push Not at hcard
  have h3 : 2 < S.card := by exact_mod_cast hcard
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h3
  have h1 := abs_le.1 (hnear a ha)
  have h2 := abs_le.1 (hnear b hb)
  have h4 := abs_le.1 (hnear c hc)
  rcases le_abs'.1 (hfar a ha b hb hab) with hab' | hab' <;>
  rcases le_abs'.1 (hfar a ha c hc hac) with hac' | hac' <;>
  rcases le_abs'.1 (hfar b hb c hc hbc) with hbc' | hbc' <;>
  linarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]

/-- The inverse change of scale `ψ(u) = s` at distance `min(-u, 2)`. -/
noncomputable def ψ (u : ℝ) : ℝ := slowPeak 0 (min (-u) 2)

/-- **Every run of SOO on `s` with a constant depth function `H ≥ 1` and budget `n` returns a point
`x(n)` at which `s` is at least its value at the distance `δ(min(h(n), H + 1))` from `3/4`, where
`δ(h) = 2^{-h-1}` and `h(n)` is the least `h` with `n ≤ 2 H (h + 1)`.** This is the loss bound in
the scale `-|x - 3/4|`, read back through `ψ`. It is an upper bound: here `3/4` is the center of a
cell of depth `1`, and the loss of the run can be smaller. -/
example {H n : ℕ} (hH : 1 ≤ H) {e : ℕ → Node 2} {r : Node 2}
    (hrun : dyadic.IsSOORun s (fun _ ↦ H) n e r) :
    ∃ hn, IsLeast {h : ℕ | (n : ℝ) ≤ 2 * H * ∑ l ∈ range (h + 1),
        Real.rpow (halfLength l) (-0)} hn ∧
      slowPeak 0 (halfLength (min hn (H + 1))) ≤ s (dyadic.center r.1 r.2) := by
  obtain ⟨hn, hleast, -, hbound⟩ := hrun.loss_comp_le φ_strictMonoOn smooth_s
    dyadic_boundsDiameters dyadic_wellShaped nearOptimality_s le_rfl two_pos hH
  refine ⟨hn, hleast, ?_⟩
  have hmax : ∀ y, s y ≤ s xstar := fun y ↦ by
    have h1 : φ (s y) ≤ φ (s xstar) := by rw [φ_s, φ_s]; simp [xstar, abs_nonneg]
    exact (φ_strictMonoOn.le_iff_le (mem_range_self _) (mem_range_self _)).1 h1
  have hψmono : MonotoneOn ψ (Set.Iic (φ (s xstar))) := by
    intro u hu v hv huv
    have hv0 : v ≤ 0 := by simpa [φ_s, xstar] using hv
    simp only [ψ]
    have h0 : 0 ≤ min (-v) 2 := le_min (by linarith) (by norm_num)
    have hle : min (-v) 2 ≤ min (-u) 2 := min_le_min_right _ (by linarith)
    rcases hle.lt_or_eq with hlt | heq
    · have := (slowPeak_rises_slowly 0).2.1 (min (-v) 2) (min (-u) 2)
        (by rwa [sub_zero, sub_zero, abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)])
        (by rw [sub_zero, abs_of_nonneg (h0.trans hle)]; exact min_le_right _ _)
      exact this.le
    · rw [heq]
  have hψφ : ∀ y, ψ (φ (s y)) = s y := fun y ↦ by
    rw [φ_s, ψ, neg_neg, min_eq_left ((abs_le_one y).trans (by norm_num)), s, slowPeak_eq_abs]
  have h := (hbound xstar hmax).2 ψ hψmono hψφ
  have hδ2 : halfLength (min hn (H + 1)) ≤ 2 := by
    have := antitone_nat_of_succ_le dyadic_boundsDiameters.2.1 (Nat.zero_le (min hn (H + 1)))
    have h0 := two_pow_mul_halfLength 0
    rw [pow_zero, one_mul] at h0
    linarith
  rwa [φ_s, ψ, show (xstar : ℝ) - 3 / 4 = 0 by simp [xstar], abs_zero, neg_zero, zero_sub,
    neg_neg, min_eq_left hδ2] at h

end CSLibExtTest.MachineLearning.OptimisticOptimization.SOOInvarianceTests
