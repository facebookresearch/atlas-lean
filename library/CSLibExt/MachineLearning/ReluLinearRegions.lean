/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DepthSeparationPieces
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Connected.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

/-!
# Upper bound on linear regions of deep ReLU networks

A feedforward ReLU network on `ℝ ^ n₀` with `L` hidden layers of widths `n₁, …, n_L` has at most
`∏_{ℓ=1}^L ∑_{j=0}^{d_ℓ} C(n_ℓ, j)` linear regions, where `d_ℓ = min(n₀, …, n_{ℓ-1})` is the
bottleneck dimension (`bottleneckDim`) and a linear region (`IsLinearRegion`) is a maximal
connected open set on which the active/inactive state of every hidden neuron is constant
(`ActPatternConstOn`). The ReLU activation `σ(t) = max(t, 0)` is the `posPart` in
`IsReluNetUpTo`.

## Main results

* `linearRegions_finite_and_ncard_le`: for every number `L` of hidden ReLU layers and all widths,
  zero included, the set of linear regions is finite and its cardinality is at most the product
  above.
* `relu_linear_regions_le`: the bound for positive input dimension and `L ≥ 1` hidden layers of
  positive widths, with its constant-width form `(∑_{j=0}^{n₀} C(n, j))^L` for widths `n ≥ n₀`,
  which is `O(n ^ (L * n₀))` as `n → ∞`.

## Proof outline

The activation pattern of an input lists the active neurons of each hidden layer. The inputs
with a given pattern form a convex set: along a segment between two such inputs, every
pre-activation is the convex combination of its values at the endpoints. A linear region is
therefore the interior of the set of inputs sharing the pattern of any of its points, so
distinct regions have distinct patterns, and it suffices to count the realized patterns.

On the inputs sharing the patterns of the first `ℓ - 1` hidden layers, the forward pass to layer
`ℓ - 1` is affine, with a linear part of rank at most `d_ℓ`. Among any `d_ℓ + 1` neurons of
layer `ℓ`, the pre-activations then satisfy a nontrivial linear relation with constant value,
which excludes one of their activation patterns. So the family of activation sets of layer `ℓ`
on such a set of inputs has VC dimension at most `d_ℓ`, and the Sauer–Shelah lemma
(`Finset.card_shatterer_le_sum_vcDim`) bounds its size by `∑_{j=0}^{d_ℓ} C(n_ℓ, j)`. Counting
the patterns layer by layer gives the product. The source instead bounds the regions inside each
region of the previous layers by a hyperplane-arrangement count (its Lemmas 4 and 5, which tighten
Zaslavsky's bound).

## References

* [T. Serra, C. Tjandraatmadja and S. Ramalingam, *Bounding and counting linear regions of deep
  neural networks* (§3: the product bound, credited there to Montúfar (2017); §3.1: Theorem 1,
  Lemmas 4–6 and the proof of Theorem 1)][serra2018bounding]
* [M. Raghu, B. Poole, J. Kleinberg, S. Ganguli and J. Sohl-Dickstein, *On the expressive power
  of deep neural networks* (Theorem 1: the constant-width bound)][raghu2017expressive]
-/

set_option autoImplicit false

namespace Cslib.MachineLearning.DepthSeparationPieces

open Cslib.MachineLearning.Backpropagation

/-- Bottleneck dimension `d_ℓ = min(n₀, …, n_{ℓ-1})`: the minimum width
over the input layer and the hidden layers below layer `ℓ`. For `ℓ = 0`
this is the minimum over the empty set, defined as `0`; the bound only
evaluates it at `1 ≤ ℓ`. -/
@[expose] public def bottleneckDim (d : ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  WithTop.untopD 0 (Finset.min (Finset.image d (Finset.range ℓ)))

/-- Activation-pattern constancy on `S`: every hidden neuron is active at
`x` iff it is active at `y`, for all `x, y ∈ S`. A hidden unit is active
when its output is positive. -/
@[expose] public def ActPatternConstOn (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (d 0)))) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ k < L, ∀ j : Fin (d (k + 1)),
    (0 < (Nnet.forward (k + 1) x) j ↔ 0 < (Nnet.forward (k + 1) y) j)

/-- Linear region of a ReLU network with `L` hidden layers: a maximal
connected open set on which the active/inactive state of every hidden
neuron is constant. -/
@[expose] public def IsLinearRegion (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (d 0)))) : Prop :=
  IsOpen S ∧ IsConnected S ∧ ActPatternConstOn d Nnet L S ∧
    ∀ T : Set (EuclideanSpace ℝ (Fin (d 0))),
      IsOpen T → IsConnected T → S ⊆ T → ActPatternConstOn d Nnet L T → T ⊆ S

/-- The active neurons of hidden layer `k + 1` at the input `x`. -/
private noncomputable def activeSet (d : ℕ → ℕ) (Nnet : Net d) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (d 0))) : Finset (Fin (d (k + 1))) :=
  Finset.univ.filter fun j => 0 < Nnet.forward (k + 1) x j

/-- Two inputs have the same active neurons in hidden layer `k + 1` iff each of its neurons is
active at both or at neither. -/
private theorem activeSet_eq_iff (d : ℕ → ℕ) (Nnet : Net d) (k : ℕ)
    (x y : EuclideanSpace ℝ (Fin (d 0))) :
    activeSet d Nnet k y = activeSet d Nnet k x ↔ ∀ j : Fin (d (k + 1)),
      (0 < Nnet.forward (k + 1) y j ↔ 0 < Nnet.forward (k + 1) x j) := by
  simp [activeSet, Finset.ext_iff]

/-- On a segment between two inputs with the same activation pattern on the first `m` hidden
layers, the pattern is constant and the forward pass to layer `m` is affine. -/
private theorem forward_convexComb (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ)
    (hN : IsReluNetUpTo d Nnet L) (x y : EuclideanSpace ℝ (Fin (d 0))) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (m : ℕ) (hm : m ≤ L)
    (hxy : ∀ k < m, ∀ j : Fin (d (k + 1)),
      (0 < Nnet.forward (k + 1) x j ↔ 0 < Nnet.forward (k + 1) y j)) :
    (∀ k < m, ∀ j : Fin (d (k + 1)),
      (0 < Nnet.forward (k + 1) (a • x + b • y) j ↔ 0 < Nnet.forward (k + 1) x j)) ∧
    ∀ j : Fin (d m), Nnet.forward m (a • x + b • y) j =
      a * Nnet.forward m x j + b * Nnet.forward m y j := by
  induction m with
  | zero => exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun j => by simp [Net.forward]⟩
  | succ m ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (by omega) fun k hk => hxy k (by omega)
    obtain ⟨W, β, hWβ⟩ := hN m (by omega)
    have hfw (z : EuclideanSpace ℝ (Fin (d 0))) (j : Fin (d (m + 1))) :
        Nnet.forward (m + 1) z j = (∑ i, W j i * Nnet.forward m z i + β j)⁺ :=
      hWβ _ j
    have key (j : Fin (d (m + 1))) :
        (0 < Nnet.forward (m + 1) (a • x + b • y) j ↔ 0 < Nnet.forward (m + 1) x j) ∧
        Nnet.forward (m + 1) (a • x + b • y) j =
          a * Nnet.forward (m + 1) x j + b * Nnet.forward (m + 1) y j := by
      have hj := hxy m (Nat.lt_succ_self m) j
      have e : ∑ i, W j i * Nnet.forward m (a • x + b • y) i + β j =
          a * (∑ i, W j i * Nnet.forward m x i + β j) +
            b * (∑ i, W j i * Nnet.forward m y i + β j) := by
        have e₁ : ∑ i, W j i * Nnet.forward m (a • x + b • y) i =
            a * ∑ i, W j i * Nnet.forward m x i + b * ∑ i, W j i * Nnet.forward m y i := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [ih₂ i]; ring
        linear_combination e₁ - β j * hab
      rw [hfw, hfw, posPart_pos_iff, posPart_pos_iff] at hj
      rw [hfw, hfw, hfw, posPart_pos_iff, posPart_pos_iff, e]
      set p := ∑ i, W j i * Nnet.forward m x i + β j
      set q := ∑ i, W j i * Nnet.forward m y i + β j
      by_cases hp : 0 < p
      · have hq : 0 < q := hj.mp hp
        have hpq : 0 < a * p + b * q := by
          rcases ha.eq_or_lt with h | h
          · rw [← h, zero_mul, zero_add, show b = 1 by linarith, one_mul]
            exact hq
          · exact add_pos_of_pos_of_nonneg (mul_pos h hp) (mul_nonneg hb hq.le)
        rw [posPart_eq_self.mpr hpq.le, posPart_eq_self.mpr hp.le, posPart_eq_self.mpr hq.le]
        exact ⟨iff_of_true hpq hp, rfl⟩
      · have hq : q ≤ 0 := not_lt.mp fun h => hp (hj.mpr h)
        replace hp : p ≤ 0 := not_lt.mp hp
        have hpq : a * p + b * q ≤ 0 :=
          add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp) (mul_nonpos_of_nonneg_of_nonpos hb hq)
        rw [posPart_eq_zero.mpr hpq, posPart_eq_zero.mpr hp, posPart_eq_zero.mpr hq]
        exact ⟨iff_of_false (not_lt.mpr hpq) (not_lt.mpr hp), by ring⟩
    refine ⟨fun k hk j => ?_, fun j => (key j).2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih₁ k hk j
    · exact (key j).1

/-- The inputs with the activation pattern of `x₀` form a convex set. -/
private theorem convex_setOf_pattern (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ)
    (hN : IsReluNetUpTo d Nnet L) (x₀ : EuclideanSpace ℝ (Fin (d 0))) :
    Convex ℝ {y : EuclideanSpace ℝ (Fin (d 0)) | ∀ k < L, ∀ j : Fin (d (k + 1)),
      (0 < Nnet.forward (k + 1) y j ↔ 0 < Nnet.forward (k + 1) x₀ j)} := by
  intro x hx y hy a b ha hb hab k hk j
  exact ((forward_convexComb d Nnet L hN x y ha hb hab L le_rfl
    fun k hk j => (hx k hk j).trans (hy k hk j).symm).1 k hk j).trans (hx k hk j)

/-- A linear region is the interior of the set of inputs with the activation pattern of any of
its points. -/
private theorem eq_interior_of_isLinearRegion (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ)
    (hN : IsReluNetUpTo d Nnet L) {S : Set (EuclideanSpace ℝ (Fin (d 0)))}
    (hS : IsLinearRegion d Nnet L S) {x₀ : EuclideanSpace ℝ (Fin (d 0))} (hx₀ : x₀ ∈ S) :
    S = interior {y | ∀ k < L, ∀ j : Fin (d (k + 1)),
      (0 < Nnet.forward (k + 1) y j ↔ 0 < Nnet.forward (k + 1) x₀ j)} := by
  obtain ⟨hSo, -, hSp, hSmax⟩ := hS
  have hSC : S ⊆ interior {y | ∀ k < L, ∀ j : Fin (d (k + 1)),
      (0 < Nnet.forward (k + 1) y j ↔ 0 < Nnet.forward (k + 1) x₀ j)} :=
    interior_maximal (fun y hy k hk j => hSp y hy x₀ hx₀ k hk j) hSo
  refine hSC.antisymm (hSmax _ isOpen_interior
    ((convex_setOf_pattern d Nnet L hN x₀).interior.isConnected ⟨x₀, hSC hx₀⟩) hSC ?_)
  intro x hx y hy k hk j
  exact ((interior_subset hx :) k hk j).trans ((interior_subset hy :) k hk j).symm

/-- On the inputs with the activation pattern of `x₀` on the first `m` hidden layers, the
forward pass to layer `m` is affine, with a linear part of rank at most `d i` for each `i ≤ m`. -/
private theorem exists_affine_forward (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ)
    (hN : IsReluNetUpTo d Nnet L) (x₀ : EuclideanSpace ℝ (Fin (d 0))) (m : ℕ) (hm : m ≤ L) :
    ∃ (A : EuclideanSpace ℝ (Fin (d 0)) →ₗ[ℝ] Fin (d m) → ℝ) (c : Fin (d m) → ℝ),
      (∀ i ≤ m, Module.finrank ℝ (LinearMap.range A) ≤ d i) ∧
      ∀ y, (∀ k < m, ∀ j : Fin (d (k + 1)),
        (0 < Nnet.forward (k + 1) y j ↔ 0 < Nnet.forward (k + 1) x₀ j)) →
        ∀ j, Nnet.forward m y j = A y j + c j := by
  induction m with
  | zero =>
    refine ⟨(WithLp.linearEquiv 2 ℝ (Fin (d 0) → ℝ)).toLinearMap, 0, fun i hi => ?_,
      fun y _ j => by simp [Net.forward]⟩
    rw [Nat.le_zero.mp hi]
    exact (LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace_fin
  | succ m ih =>
    obtain ⟨A, c, hA, hAc⟩ := ih (by omega)
    obtain ⟨W, β, hWβ⟩ := hN m (by omega)
    let M : Matrix (Fin (d (m + 1))) (Fin (d m)) ℝ :=
      Matrix.of fun j i => if 0 < Nnet.forward (m + 1) x₀ j then W j i else 0
    refine ⟨M.mulVecLin ∘ₗ A,
      fun j => if 0 < Nnet.forward (m + 1) x₀ j then ∑ i, W j i * c i + β j else 0,
      fun i hi => ?_, fun y hy j => ?_⟩
    · rw [LinearMap.range_comp]
      rcases Nat.le_succ_iff.mp hi with hi | rfl
      · exact (Submodule.finrank_map_le _ _).trans (hA i hi)
      · exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
    · have hfw : Nnet.forward (m + 1) y j = (∑ i, W j i * Nnet.forward m y i + β j)⁺ :=
        hWβ _ j
      have hpre : ∑ i, W j i * Nnet.forward m y i + β j =
          ∑ i, W j i * A y i + (∑ i, W j i * c i + β j) := by
        simp only [hAc y (fun k hk => hy k (by omega)), mul_add, Finset.sum_add_distrib]
        ring
      have hj := hy m (Nat.lt_succ_self m) j
      rw [hfw] at hj
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M,
        Matrix.of_apply]
      split_ifs with h
      · rw [hfw, posPart_eq_self.mpr ((posPart_pos_iff.mp (hj.mpr h)).le), hpre]
      · rw [hfw, posPart_eq_zero.mpr (not_lt.mp fun h' => h (hj.mp (posPart_pos_iff.mpr h')))]
        simp

/-- The bottleneck dimension of layer `k + 1` is the width of some layer `i ≤ k`. -/
private theorem exists_bottleneckDim_eq (d : ℕ → ℕ) (k : ℕ) :
    ∃ i ≤ k, bottleneckDim d (k + 1) = d i := by
  obtain ⟨a, ha⟩ := Finset.min_of_nonempty
    (s := Finset.image d (Finset.range (k + 1))) (by simp)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_min ha)
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), by
    rw [bottleneckDim, ha, WithTop.untopD_coe]⟩

/-- If `∑ j, α j * g y j` is constant on the inputs `y` satisfying `P` and some `α j` is
positive, the sets `{j | 0 < g y j}` for these inputs do not cover all subsets. -/
private theorem false_of_sum_eq {ι Y : Type*} [Fintype ι] (P : Y → Prop) (g : Y → ι → ℝ)
    (α : ι → ℝ) (K : ℝ) (hα : ∃ j, 0 < α j) (hK : ∀ y, P y → ∑ j, α j * g y j = K)
    (hT : ∀ T : Finset ι, ∃ y, P y ∧ ∀ j, (0 < g y j ↔ j ∈ T)) : False := by
  rcases le_or_gt K 0 with hK0 | hK0
  · obtain ⟨y, hy, hyT⟩ := hT (Finset.univ.filter fun j => 0 < α j)
    obtain ⟨j₀, hj₀⟩ := hα
    have : 0 < ∑ j, α j * g y j := by
      refine Finset.sum_pos' (fun j _ => ?_)
        ⟨j₀, Finset.mem_univ _, mul_pos hj₀ ((hyT j₀).mpr (by simp [hj₀]))⟩
      by_cases h : 0 < α j
      · exact (mul_pos h ((hyT j).mpr (by simp [h]))).le
      · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp h)
          (not_lt.mp fun hg => h (by simpa using (hyT j).mp hg))
    linarith [hK y hy]
  · obtain ⟨y, hy, hyT⟩ := hT (Finset.univ.filter fun j => α j < 0)
    have : ∑ j, α j * g y j ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      by_cases h : α j < 0
      · exact (mul_neg_of_neg_of_pos h ((hyT j).mpr (by simp [h]))).le
      · exact mul_nonpos_of_nonneg_of_nonpos (not_lt.mp h)
          (not_lt.mp fun hg => h (by simpa using (hyT j).mp hg))
    linarith [hK y hy]

/-- A set of neurons of hidden layer `k + 1` whose activation patterns are all realized on the
inputs with the activation pattern of `x₀` on the first `k` hidden layers has at most
`bottleneckDim d (k + 1)` elements. -/
private theorem card_le_bottleneckDim_of_shatters (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ)
    (hN : IsReluNetUpTo d Nnet L) (k : ℕ) (hk : k < L) (x₀ : EuclideanSpace ℝ (Fin (d 0)))
    (J : Finset (Fin (d (k + 1))))
    (hJ : ∀ T ⊆ J, ∃ y : EuclideanSpace ℝ (Fin (d 0)),
      (∀ i < k, ∀ j : Fin (d (i + 1)),
        (0 < Nnet.forward (i + 1) y j ↔ 0 < Nnet.forward (i + 1) x₀ j)) ∧
      ∀ j ∈ J, (0 < Nnet.forward (k + 1) y j ↔ j ∈ T)) :
    J.card ≤ bottleneckDim d (k + 1) := by
  by_contra hlt
  obtain ⟨A, c, hA, hAc⟩ := exists_affine_forward d Nnet L hN x₀ k hk.le
  obtain ⟨W, β, hWβ⟩ := hN k hk
  obtain ⟨i₀, hi₀, hb⟩ := exists_bottleneckDim_eq d k
  let Φ := (LinearMap.funLeft ℝ ℝ ((↑) : J → Fin (d (k + 1))) ∘ₗ (Matrix.of W).mulVecLin) ∘ₗ A
  have hΦ : Module.finrank ℝ (LinearMap.range Φ) < Module.finrank ℝ (J → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, LinearMap.range_comp]
    exact ((Submodule.finrank_map_le _ _).trans (hb ▸ hA i₀ hi₀)).trans_lt (not_le.mp hlt)
  obtain ⟨φ, hφ0, hφ⟩ :=
    Submodule.exists_le_ker_of_lt_top _ (Submodule.lt_top_of_finrank_lt_finrank hΦ)
  let α : J → ℝ := fun j => φ fun j' => if j = j' then 1 else 0
  have hφα (v : J → ℝ) : φ v = ∑ j, α j * v j := by
    rw [LinearMap.pi_apply_eq_sum_univ φ v]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]
  let g : EuclideanSpace ℝ (Fin (d 0)) → J → ℝ :=
    fun y j => ∑ i, W j i * Nnet.forward k y i + β j
  let P : EuclideanSpace ℝ (Fin (d 0)) → Prop := fun y => ∀ i < k, ∀ j : Fin (d (i + 1)),
    (0 < Nnet.forward (i + 1) y j ↔ 0 < Nnet.forward (i + 1) x₀ j)
  have hK (y) (hy : P y) : ∑ j, α j * g y j = ∑ j, α j * (∑ i, W j i * c i + β j) := by
    have h0 : φ (Φ y) = 0 := hφ (LinearMap.mem_range_self Φ y)
    have hg (j : J) : g y j = Φ y j + (∑ i, W j i * c i + β j) := by
      simp only [g, Φ, LinearMap.comp_apply, LinearMap.funLeft_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, hAc y hy, mul_add, Finset.sum_add_distrib]
      ring
    simp only [hg, mul_add, Finset.sum_add_distrib, ← hφα, h0, zero_add]
  have hT (T : Finset J) : ∃ y, P y ∧ ∀ j, (0 < g y j ↔ j ∈ T) := by
    obtain ⟨y, hy, hyT⟩ := hJ (T.map (Function.Embedding.subtype _)) fun j hj => by
      obtain ⟨j', -, rfl⟩ := Finset.mem_map.mp hj
      exact j'.2
    refine ⟨y, hy, fun j => ?_⟩
    rw [← posPart_pos_iff, ← hWβ (Nnet.forward k y) j]
    refine (hyT j j.2).trans ?_
    simp
  obtain ⟨j₀, hj₀⟩ : ∃ j, α j ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ0 (LinearMap.ext fun v => by simp [hφα, h])
  rcases hj₀.lt_or_gt with hneg | hpos
  · exact false_of_sum_eq P g (-α) (-∑ j, α j * (∑ i, W j i * c i + β j)) ⟨j₀, by simpa⟩
      (fun y hy => by simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hK y hy]) hT
  · exact false_of_sum_eq P g α _ ⟨j₀, hpos⟩ hK hT

open scoped Classical in
/-- Sauer–Shelah step: on the inputs with the activation pattern of `x₀` on the first `k` hidden
layers, hidden layer `k + 1` realizes at most `∑_{j ≤ d_{k+1}} C(n_{k+1}, j)` activation sets. -/
private theorem card_layerPatterns_le (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ)
    (hN : IsReluNetUpTo d Nnet L) (k : ℕ) (hk : k < L) (x₀ : EuclideanSpace ℝ (Fin (d 0))) :
    (Finset.univ.filter fun t : Finset (Fin (d (k + 1))) => ∃ y,
      (∀ i < k, activeSet d Nnet i y = activeSet d Nnet i x₀) ∧ activeSet d Nnet k y = t).card ≤
      ∑ j ∈ Finset.range (bottleneckDim d (k + 1) + 1), Nat.choose (d (k + 1)) j := by
  set 𝒜 := Finset.univ.filter fun t : Finset (Fin (d (k + 1))) => ∃ y,
    (∀ i < k, activeSet d Nnet i y = activeSet d Nnet i x₀) ∧ activeSet d Nnet k y = t
  have hvc : 𝒜.vcDim ≤ bottleneckDim d (k + 1) := by
    refine Finset.sup_le fun J hJ => card_le_bottleneckDim_of_shatters d Nnet L hN k hk x₀ J
      fun T hT => ?_
    obtain ⟨u, hu, hJu⟩ := Finset.mem_shatterer.mp hJ hT
    obtain ⟨y, hy, rfl⟩ := (Finset.mem_filter.mp hu).2
    refine ⟨y, fun i hi => (activeSet_eq_iff d Nnet i x₀ y).mp (hy i hi), fun j hj => ?_⟩
    rw [← hJu, Finset.mem_inter, activeSet]
    simp [hj]
  calc 𝒜.card ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    _ ≤ ∑ j ∈ Finset.Iic 𝒜.vcDim, (Fintype.card (Fin (d (k + 1)))).choose j :=
      Finset.card_shatterer_le_sum_vcDim
    _ ≤ _ := by
      rw [Fintype.card_fin, Nat.range_succ_eq_Iic]
      exact Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)

open scoped Classical in
/-- Counting patterns layer by layer: if, for each `k < m`, the inputs sharing the first `k`
layer patterns `τ 0, …, τ (k - 1)` of an input realize at most `B k` patterns `τ k`, then at most
`∏ k < m, B k` tuples of the first `m` layer patterns are realized. -/
private theorem card_patterns_le {X : Type*} (n : ℕ → ℕ) (τ : (k : ℕ) → X → Finset (Fin (n k)))
    (B : ℕ → ℕ) (m : ℕ)
    (hB : ∀ k < m, ∀ x : X, (Finset.univ.filter fun t : Finset (Fin (n k)) =>
      ∃ y, (∀ i < k, τ i y = τ i x) ∧ τ k y = t).card ≤ B k) :
    (Finset.univ.filter fun σ : (k : Fin m) → Finset (Fin (n k)) =>
      ∃ x, ∀ k : Fin m, τ k x = σ k).card ≤ ∏ k ∈ Finset.range m, B k := by
  induction m with
  | zero => exact Finset.card_le_one_of_subsingleton _
  | succ m ih =>
    set S := Finset.univ.filter fun σ : (k : Fin (m + 1)) → Finset (Fin (n k)) =>
      ∃ x, ∀ k : Fin (m + 1), τ k x = σ k
    let π : ((k : Fin (m + 1)) → Finset (Fin (n k))) → (k : Fin m) → Finset (Fin (n k)) :=
      fun σ (k : Fin m) => σ k.castSucc
    have himage : S.image π ⊆ Finset.univ.filter fun σ : (k : Fin m) → Finset (Fin (n k)) =>
        ∃ x, ∀ k : Fin m, τ k x = σ k := by
      intro σ' hσ'
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hσ).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, fun k => hx k.castSucc⟩
    have hfiber : ∀ σ' ∈ S.image π, (S.filter fun σ => π σ = σ').card ≤ B m := by
      intro σ' hσ'
      obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ'
      obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hσ₀).2
      refine (Finset.card_le_card_of_injOn (fun σ => σ (Fin.last m)) ?_ ?_).trans
        (hB m (Nat.lt_succ_self m) x₀)
      · intro σ hσ
        obtain ⟨hσS, hσπ⟩ := Finset.mem_filter.mp hσ
        obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hσS).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, fun i hi => ?_, hy (Fin.last m)⟩
        have h := congrFun hσπ ⟨i, hi⟩
        exact (hy (Fin.castSucc ⟨i, hi⟩)).trans (h.trans (hx₀ (Fin.castSucc ⟨i, hi⟩)).symm)
      · intro σ₁ h₁ σ₂ h₂ h
        funext k
        refine Fin.lastCases h (fun i => ?_) k
        exact (congrFun (Finset.mem_filter.mp h₁).2 i).trans
          (congrFun (Finset.mem_filter.mp h₂).2 i).symm
    calc S.card ≤ B m * (S.image π).card := Finset.card_le_mul_card_image S (B m) hfiber
      _ ≤ B m * ∏ k ∈ Finset.range m, B k :=
        Nat.mul_le_mul_left _ ((Finset.card_le_card himage).trans
          (ih fun k hk x => hB k (by omega) x))
      _ = ∏ k ∈ Finset.range (m + 1), B k := by rw [Finset.prod_range_succ, mul_comm]

/-- Reindexing a product over the hidden layers from `range L` to `Icc 1 L`. -/
private theorem prod_range_succ_eq_prod_Icc {M : Type*} [CommMonoid M] (f : ℕ → M) (L : ℕ) :
    ∏ k ∈ Finset.range L, f (k + 1) = ∏ ℓ ∈ Finset.Icc 1 L, f ℓ := by
  rw [Finset.range_eq_Ico, Finset.prod_Ico_add', zero_add, Finset.Ico_add_one_right_eq_Icc]

/-- **Upper bound on linear regions for any depth and widths.** Let `d` give the layer widths:
the input dimension is `n₀ = d 0` and hidden layer `ℓ` has width `n_ℓ = d ℓ`. Let `L` be a number
of hidden layers, and let `Nnet` be a network whose first `L` layers are ReLU layers
(`IsReluNetUpTo d Nnet L`): for each `k < L` there are weights `W` and biases `b` such that layer
`k` sends every vector `x` to the vector with coordinates `max(∑_i W_{j i} x_i + b_j, 0)`. A linear
region of `Nnet` (`IsLinearRegion d Nnet L`) is a maximal connected open set of inputs on which the
active/inactive state of every hidden neuron is constant, a neuron of hidden layer `ℓ`, for
`1 ≤ ℓ ≤ L`, being active at an input when its output there is positive. Then the set of linear
regions of `Nnet` is finite, and its cardinality is at most `∏_{ℓ=1}^L ∑_{j=0}^{d_ℓ} C(n_ℓ, j)`,
where `d_ℓ = bottleneckDim d ℓ = min(n₀, …, n_{ℓ-1})` and `C(n, j) = Nat.choose n j` is `0` for
`j > n`.

There is no positivity hypothesis: `L`, the input dimension and the widths may be zero, and for
`L = 0` the bound is `1`; these degenerate cases are derived here.

Source: [T. Serra, C. Tjandraatmadja and S. Ramalingam, *Bounding and counting linear regions of
deep neural networks* (§3: the product bound, credited there to
Montúfar (2017))][serra2018bounding].
-/
public theorem linearRegions_finite_and_ncard_le (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ)
    (hN : IsReluNetUpTo d Nnet L) :
    {S | IsLinearRegion d Nnet L S}.Finite ∧
      {S | IsLinearRegion d Nnet L S}.ncard ≤
        ∏ ℓ ∈ Finset.Icc 1 L,
          ∑ j ∈ Finset.range (bottleneckDim d ℓ + 1), Nat.choose (d ℓ) j := by
  classical
  set R := Finset.univ.filter fun σ : (k : Fin L) → Finset (Fin (d (k + 1))) =>
    ∃ x, ∀ k : Fin L, activeSet d Nnet k x = σ k
  have hR : R.card ≤ ∏ ℓ ∈ Finset.Icc 1 L,
      ∑ j ∈ Finset.range (bottleneckDim d ℓ + 1), Nat.choose (d ℓ) j := by
    rw [← prod_range_succ_eq_prod_Icc]
    exact card_patterns_le (fun k => d (k + 1)) (activeSet d Nnet) _ L
      fun k hk x => card_layerPatterns_le d Nnet L hN k hk x
  have hsub : {S | IsLinearRegion d Nnet L S} ⊆
      (fun σ : (k : Fin L) → Finset (Fin (d (k + 1))) =>
        interior {y | ∀ k : Fin L, activeSet d Nnet k y = σ k}) '' R := by
    intro S hS
    obtain ⟨x₀, hx₀⟩ := hS.2.1.nonempty
    refine ⟨fun k => activeSet d Nnet k x₀,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀, fun k => rfl⟩, ?_⟩
    rw [eq_interior_of_isLinearRegion d Nnet L hN hS hx₀]
    refine congrArg interior (Set.ext fun y => ?_)
    simp only [Set.mem_ofPred_eq, activeSet_eq_iff]
    exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.2⟩
  exact ⟨(R.finite_toSet.image _).subset hsub,
    (Set.ncard_le_ncard hsub (R.finite_toSet.image _)).trans
      ((Set.ncard_image_le R.finite_toSet).trans ((Set.ncard_coe_finset R).trans_le hR))⟩

/-- With input width `n₀` and hidden widths `n ≥ n₀`, every bottleneck dimension is `n₀`. -/
private theorem bottleneckDim_eq_of_const (d : ℕ → ℕ) (L n₀ n : ℕ) (hn : n₀ ≤ n)
    (h0 : d 0 = n₀) (hd : ∀ ℓ ∈ Finset.Icc 1 L, d ℓ = n) :
    ∀ ℓ ∈ Finset.Icc 1 L, bottleneckDim d ℓ = n₀ := by
  intro ℓ hℓ
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hℓ
  have hmin : (Finset.image d (Finset.range ℓ)).min = WithTop.some n₀ := by
    refine le_antisymm
      (Finset.min_le (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), h0⟩))
      (Finset.le_min fun a ha => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [h0]
    · rw [hd i (Finset.mem_Icc.mpr ⟨hi0, (Finset.mem_range.mp hi).le.trans h2⟩)]
      exact WithTop.coe_le_coe.mpr hn
  rw [bottleneckDim, hmin, WithTop.untopD_coe]

/-- `(∑_{j=0}^{n₀} C(n, j))^L = O(n ^ (L * n₀))` as `n → ∞`, from `C(n, j) ≤ n ^ j`. -/
private theorem isBigO_sum_choose_pow (n₀ L : ℕ) :
    (fun n : ℕ => (((∑ j ∈ Finset.range (n₀ + 1), Nat.choose n j) ^ L : ℕ) : ℝ))
      =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (L * n₀)) := by
  refine Asymptotics.IsBigO.of_bound (((n₀ + 1) ^ L : ℕ) : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hs : ∑ j ∈ Finset.range (n₀ + 1), n.choose j ≤ (n₀ + 1) * n ^ n₀ := by
    calc ∑ j ∈ Finset.range (n₀ + 1), n.choose j ≤ ∑ j ∈ Finset.range (n₀ + 1), n ^ n₀ :=
          Finset.sum_le_sum fun j hj => (Nat.choose_le_pow n j).trans
            (Nat.pow_le_pow_right hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      _ = (n₀ + 1) * n ^ n₀ := by simp
  have key : (∑ j ∈ Finset.range (n₀ + 1), n.choose j) ^ L ≤ (n₀ + 1) ^ L * n ^ (L * n₀) := by
    calc _ ≤ ((n₀ + 1) * n ^ n₀) ^ L := Nat.pow_le_pow_left hs L
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm n₀ L]
  rw [Real.norm_natCast, norm_pow, Real.norm_natCast]
  exact_mod_cast key

-- `hL`, `hd0` and `hpos` keep the wanted statement but are unused (the general theorem
-- `linearRegions_finite_and_ncard_le` needs none of them), as is the second clause's `1 ≤ n₀`.
set_option linter.unusedVariables false in
/-- Upper bound on linear regions of deep ReLU networks
(Serra–Tjandraatmadja–Ramalingam, ICML 2018, §3, after Montúfar (2017)):
a network with positive input dimension and `L ≥ 1` hidden ReLU layers of positive widths
has finitely many linear
regions, at most `∏_{ℓ=1}^L ∑_{j=0}^{d_ℓ} C(n_ℓ, j)` with
`d_ℓ = min(n₀, …, n_{ℓ-1})`. `Nat.choose` is `0` for `j > n_ℓ`,
matching the page's binomial convention. Finiteness is stated
explicitly (the page's inequality presupposes a finite count); no
condition is placed on the output layer, which does not affect the
regions. For constant width `n_ℓ = n ≥ n₀` with input dimension `n₀`,
each bottleneck dimension is `n₀`, the product collapses to
`(∑_{j=0}^{n₀} C(n, j))^L`, and the region count satisfies that
simplified bound; for fixed `L ≥ 1` and input dimension `d 0 ≥ 1`, that
constant-width bound as a function of `n` is `O(n ^ (L * d 0))` as
`n → ∞`. Raghu et al., ICML 2017, Theorem 1, give this rate for the number of activation
patterns; the asymptotic clause here concerns the displayed binomial expression. -/
@[nolint unusedArguments]
public theorem relu_linear_regions_le (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ)
    (hL : 1 ≤ L) (hd0 : 1 ≤ d 0)
    (hpos : ∀ ℓ ∈ Finset.Icc 1 L, 1 ≤ d ℓ)
    (hN : IsReluNetUpTo d Nnet L) :
    ({S | IsLinearRegion d Nnet L S}.Finite ∧
      {S | IsLinearRegion d Nnet L S}.ncard ≤
        ∏ ℓ ∈ Finset.Icc 1 L,
          ∑ j ∈ Finset.range (bottleneckDim d ℓ + 1), Nat.choose (d ℓ) j)
    ∧ (∀ (n₀ n : ℕ), 1 ≤ n₀ → n₀ ≤ n → d 0 = n₀ →
        (∀ ℓ ∈ Finset.Icc 1 L, d ℓ = n) →
        (∀ ℓ ∈ Finset.Icc 1 L, bottleneckDim d ℓ = n₀) ∧
        {S | IsLinearRegion d Nnet L S}.ncard ≤
          (∑ j ∈ Finset.range (n₀ + 1), Nat.choose n j) ^ L ∧
        (∏ ℓ ∈ Finset.Icc 1 L,
            ∑ j ∈ Finset.range (bottleneckDim d ℓ + 1), Nat.choose (d ℓ) j) =
          (∑ j ∈ Finset.range (n₀ + 1), Nat.choose n j) ^ L)
    ∧ (fun n : ℕ => (((∑ j ∈ Finset.range (d 0 + 1), Nat.choose n j) ^ L : ℕ) : ℝ))
        =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (L * d 0)) := by
  obtain ⟨hfin, hcard⟩ := linearRegions_finite_and_ncard_le d Nnet L hN
  refine ⟨⟨hfin, hcard⟩, fun n₀ n _ hn h0 hd => ?_, isBigO_sum_choose_pow (d 0) L⟩
  have hb := bottleneckDim_eq_of_const d L n₀ n hn h0 hd
  have hprod : ∏ ℓ ∈ Finset.Icc 1 L,
      ∑ j ∈ Finset.range (bottleneckDim d ℓ + 1), Nat.choose (d ℓ) j =
        (∑ j ∈ Finset.range (n₀ + 1), Nat.choose n j) ^ L := by
    rw [Finset.prod_eq_pow_card fun ℓ hℓ => by rw [hb ℓ hℓ, hd ℓ hℓ], Nat.card_Icc,
      Nat.add_sub_cancel]
  exact ⟨hb, hprod ▸ hcard, hprod⟩

end Cslib.MachineLearning.DepthSeparationPieces
