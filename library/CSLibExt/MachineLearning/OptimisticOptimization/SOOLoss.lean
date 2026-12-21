/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.Assumptions
public import CSLibExt.MachineLearning.OptimisticOptimization.Loss
public import CSLibExt.MachineLearning.OptimisticOptimization.SOO
import CSLibExt.MachineLearning.OptimisticOptimization.NearOptimalCells
import CSLibExt.MachineLearning.OptimisticOptimization.SOODepth
import Mathlib.Order.Nat

/-!
# The loss of SOO

Let `f` be locally smooth around a maximizer `x*` with respect to a semi-metric `ℓ`, let `δ` bound
the diameters of the cells of a hierarchical partition, let the cells be well shaped for `ℓ` and
`δ` with constant `ν`, and let `d ≥ 0` and `C > 0` satisfy the `ν`-near-optimality condition up to
`δ(0)` for `f`. For integers `H ≥ 1` and `n`, let `h(n)` be the least `h` with
`n ≤ C H ∑_{l ≤ h} δ(l)^{-d}`. Every run of SOO with budget `n` and the constant depth function `H`
returns a point `x(n)` with loss at most `δ(min(h(n), H + 1))`.

## Main statements

* `HierarchicalPartition.IsSOORun.exists_isLeast_and_loss_le`: the loss of SOO.

## Implementation notes

`h(n)` is stated as the least element (`IsLeast`) of the set of the integers `h` with
`n ≤ C H ∑_{l ≤ h} δ(l)^{-d}`, and the theorem proves that it exists. The proof is that of the
sources through the depth reached by SOO along an optimal branch
(`IsSOORun.exists_lt_mem_cell_and_le_fst`), which is stated for a constant depth function, and
the number of near-optimal cells (`card_nearOptimalCells_le`).

## References

* R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its
  smoothness*, Advances in Neural Information Processing Systems 24 (NeurIPS 2011), Theorem 2 and
  Remark 2.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 4.1.1, Theorem 4.2 and its proof.
-/

@[expose] public section

open Set Finset

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} {K : ℕ}

namespace HierarchicalPartition

variable {P : HierarchicalPartition X K}

/-- **Loss of SOO.** Let `P` be a hierarchical partition of `X` with branching factor `K`, `ℓ` a
semi-metric on `X`, and `f : X → ℝ` locally smooth around a maximizer `x*` with respect to `ℓ`
(`IsLocallySmoothAroundMax ℓ f`), with maximum `f* = f x*`. Let `δ` bound the diameters of the
cells (`P.BoundsDiameters ℓ δ`), let the cells be well shaped for `ℓ` and `δ` with a real constant
`ν` (`P.WellShaped ℓ δ ν`), and let `d ≥ 0` and `C > 0` satisfy the `ν`-near-optimality condition
up to `δ 0` for `f` (`NearOptimalityCondition ℓ f ν (δ 0) d C`). Let `H ≥ 1` and `n ≥ 0` be
integers, and let `h(n)` be the smallest integer `h ≥ 0` such that
`n ≤ C * H * ∑_{l=0}^{h} δ l ^ (-d)`, the sum over `Finset.range (h + 1)` of real powers
(`Real.rpow`); it exists. Then every run of SOO with budget `n` and the constant depth function
`h_max(t) = H` (`P.IsSOORun f (fun _ ↦ H) n e r`) returns the point `x(n) = P.center r.1 r.2`,
whose loss `r_n = loss f (x(n))`, which is `f* - f (x(n))` (`loss_eq_max_sub`), satisfies
`r_n ≤ δ (min (h(n)) (H + 1))`.

The conclusion reads: some `hn` is the least element (`IsLeast`) of the set of the integers `h`
with `n ≤ C * H * ∑_{l=0}^{h} δ l ^ (-d)`, and `loss f (x(n)) ≤ δ (min hn (H + 1))`. A least
element is unique, so `hn` is `h(n)` and the bound holds at `h(n)`.

SOO uses neither `ℓ` nor `δ`, so the bound holds at once for every semi-metric `ℓ` and every
`δ`, `ν`, `d` and `C` that satisfy the hypotheses. As `δ` is nonincreasing, the bound implies
`r_n ≤ δ (min (h(n) - 1) H)` when `h(n) ≥ 1`, the form of Theorem 4.2 of the 2014 monograph.

The sources state the bound for a depth function `t ↦ h_max(t)`, with `h_max(n)` in place of `H`;
with a depth function that varies along the run, that bound can fail. On `X = [0, 1)` with
`K = 100`, the `100`-adic cells and their midpoints, `ℓ(x, y) = |x - y|` and
`f(x) = 1 - |x - 3/10|` (so that `δ(h) = K^{-h}/2`, `ν = 1`, `d = 0` and `C = 2` satisfy the
hypotheses), the depth function with `h_max(t) = 1` for `t < 49` and `h_max(t) = 5` for `t ≥ 49`
and the budget `n = 49` give `r_49 ≥ δ(2)`, whereas the bound with `h_max(49) = 5` in place of `H`
gives `δ(4)`.

The statement allows every real `ν` and every integer `n ≥ 0`; for `n = 0`, `h(0) = 0` and the run
returns the root, whose loss is at most `δ 0`. -/
theorem IsSOORun.exists_isLeast_and_loss_le {ℓ : SemiMetric X} {f : X → ℝ}
    (hf : IsLocallySmoothAroundMax ℓ f) {δ : ℕ → ℝ} (hδ : P.BoundsDiameters ℓ δ) {ν d C : ℝ}
    (hshape : P.WellShaped ℓ δ ν) (hcond : NearOptimalityCondition ℓ f ν (δ 0) d C)
    (hd : 0 ≤ d) (hC : 0 < C) {H n : ℕ} (hH : 1 ≤ H) {e : ℕ → Node K} {r : Node K}
    (hrun : P.IsSOORun f (fun _ ↦ H) n e r) :
    ∃ hn, IsLeast {h : ℕ | (n : ℝ) ≤ C * H * ∑ l ∈ range (h + 1), Real.rpow (δ l) (-d)} hn ∧
      loss f (P.center r.1 r.2) ≤ δ (min hn (H + 1)) := by
  classical
  obtain ⟨xstar, hxs⟩ := hf
  have hmax : ∀ y, f y ≤ f xstar := fun y ↦ (hxs y).1
  have hsup : (⨆ y, f y) = f xstar := iSup_eq_of_isMaxOn (isMaxOn_univ_iff.2 hmax)
  have hδpos : ∀ l, 0 < δ l := hδ.1
  have hδanti : Antitone δ := antitone_nat_of_succ_le hδ.2.1
  have hδ0 : ∀ l, δ l ≤ δ 0 := fun l ↦ hδanti (Nat.zero_le l)
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hCH : 0 < C * H := mul_pos hC (by linarith)
  -- `h(n)` exists: every term of the sum is at least `δ(0)^(-d) > 0`.
  have hterm : ∀ l, Real.rpow (δ 0) (-d) ≤ Real.rpow (δ l) (-d) := fun l ↦
    Real.rpow_le_rpow_of_nonpos (hδpos l) (hδ0 l) (by linarith)
  have hpos0 : 0 < Real.rpow (δ 0) (-d) := Real.rpow_pos_of_pos (hδpos 0) _
  have hne : {h : ℕ | (n : ℝ) ≤ C * H * ∑ l ∈ range (h + 1), Real.rpow (δ l) (-d)}.Nonempty := by
    obtain ⟨h, hh⟩ := exists_nat_ge ((n : ℝ) / (C * H * Real.rpow (δ 0) (-d)))
    refine ⟨h, ?_⟩
    have hsum : ((h : ℝ) + 1) * Real.rpow (δ 0) (-d) ≤
        ∑ l ∈ range (h + 1), Real.rpow (δ l) (-d) := by
      have := Finset.sum_le_sum (s := range (h + 1)) fun l _ ↦ hterm l
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
    have hpos : 0 < C * H * Real.rpow (δ 0) (-d) := mul_pos hCH hpos0
    have hn : (n : ℝ) ≤ h * (C * H * Real.rpow (δ 0) (-d)) := (div_le_iff₀ hpos).1 hh
    change (n : ℝ) ≤ C * H * _
    nlinarith
  have hleast := hne.isLeast_natFind
  refine ⟨Nat.find hne, hleast, ?_⟩
  rw [loss_eq_max_sub hmax]
  -- A node whose cell contains `x*` has a value at least `f* - δ` of its depth.
  have hval : ∀ m : Node K, xstar ∈ P.cell m.1 m.2 → f xstar - δ m.1 ≤ f (P.center m.1 m.2) :=
    fun m hm ↦ by
      have h₁ := (hxs (P.center m.1 m.2)).2
      have h₂ := hδ.2.2 m.1 m.2 xstar hm
      linarith
  rcases Nat.eq_zero_or_pos (Nat.find hne) with h0 | hpos
  · -- `h(n) = 0`: the root is a node of the final tree, and its cell contains `x*`.
    have h₁ := hrun.value_le (root_mem_expansionTrees e n)
    have h₂ := hval Node.root ((P.cell_zero _).symm ▸ Set.mem_univ xstar)
    have h₃ : δ (Node.root : Node K).1 = δ 0 := rfl
    rw [h0, Nat.zero_min]
    linarith
  -- `h(n) ≥ 1`: let `h' = min (h(n) - 1) H < h(n)`, so that `n > C H ∑_{l ≤ h'} δ(l)^(-d)`.
  set h' := min (Nat.find hne - 1) H with hh'
  have hnot : ¬ (n : ℝ) ≤ C * H * ∑ l ∈ range (h' + 1), Real.rpow (δ l) (-d) := fun hmem ↦ by
    have := hleast.2 hmem
    omega
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have hn0 : n = 0 := by omega
    have hmem : (0 : ℕ) ∈
        {h : ℕ | (n : ℝ) ≤ C * H * ∑ l ∈ range (h + 1), Real.rpow (δ l) (-d)} := by
      change (n : ℝ) ≤ C * H * ∑ l ∈ range (0 + 1), Real.rpow (δ l) (-d)
      rw [hn0, Finset.sum_range_one, Nat.cast_zero]
      exact (mul_pos hCH hpos0).le
    have := hleast.2 hmem
    omega
  -- `H ∑_{l ≤ h'} |I_l| ≤ C H ∑_{l ≤ h'} δ(l)^(-d) < n`, with the near-optimal cells `I_l`.
  have hcount : H * ∑ l ∈ range (h' + 1),
      (univ.filter fun i : Fin (K ^ l) ↦ f xstar ≤ f (P.center l i) + δ l).card ≤ n := by
    have hreal : ((H * ∑ l ∈ range (h' + 1),
        (univ.filter fun i : Fin (K ^ l) ↦ f xstar ≤ f (P.center l i) + δ l).card : ℕ) : ℝ) ≤
        C * H * ∑ l ∈ range (h' + 1), Real.rpow (δ l) (-d) := by
      push_cast
      calc (H : ℝ) * ∑ l ∈ range (h' + 1),
            ((univ.filter fun i : Fin (K ^ l) ↦ f xstar ≤ f (P.center l i) + δ l).card : ℝ)
          ≤ H * ∑ l ∈ range (h' + 1), C * Real.rpow (δ l) (-d) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by linarith)
            have := P.card_nearOptimalCells_le ℓ f hshape hcond (hδpos l) (hδ0 l)
            rwa [hsup] at this
        _ = C * H * ∑ l ∈ range (h' + 1), Real.rpow (δ l) (-d) := by
            rw [← Finset.mul_sum, ← mul_assoc, mul_comm (H : ℝ) C]
    exact_mod_cast (lt_of_le_of_lt hreal (not_le.1 hnot)).le
  -- The depth reached by SOO: an expanded node `e s`, `s < n`, contains `x*` and has depth at
  -- least `h'`.
  obtain ⟨s, hs, hsx, hsd⟩ :=
    hrun.exists_lt_mem_cell_and_le_fst hxs hδ hH hn1 le_rfl (min_le_right _ _) hcount
  -- Its child whose cell contains `x*` is a node of the final tree.
  have hsx' := hsx
  rw [← P.iUnion_children (e s).1 (e s).2, Set.mem_iUnion] at hsx'
  obtain ⟨k, hk⟩ := hsx'
  have hchild : (e s).child k ∈ expansionTrees e n :=
    expansionTrees_mono e (Nat.succ_le_of_lt hs) (child_mem_expand _ _ k)
  have h₁ := hrun.value_le hchild
  have h₂ := hval ((e s).child k) hk
  have hmin : min (Nat.find hne) (H + 1) = h' + 1 := by omega
  have h₃ : δ ((e s).child k).1 ≤ δ (h' + 1) := hδanti (by simp only [Node.fst_child]; omega)
  rw [hmin]
  linarith

end HierarchicalPartition

end Cslib.MachineLearning.OptimisticOptimization
