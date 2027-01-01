/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.ThresholdLinear.Field
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Threshold-linear rings of excitatory and inhibitory nodes

A threshold-linear network whose graph is a directed ring $1 \to 2 \to \dots \to n \to 1$, each node
excitatory or inhibitory, receives positive inputs exactly at the nodes that follow an inhibitory
node. Its rates stay in the box whose upper corner is built along the ring: the input of a node
after an inhibitory node, and the upper value of the previous node times the edge weight after an
excitatory one.

* `ring`: the directed ring on $n$ nodes; `ringWeights`: its signed weights; `IsStableIn`:
  stability of a point for the solutions that start in a given set.
* `mapsTo_box`: for positive weights, with positive inputs after inhibitory nodes and zero
  inputs after excitatory ones, every solution starting in that box stays in it.
-/

public section

open Set Filter Topology

namespace Domains.Biology.Neuroscience.ThresholdLinear.InhibitoryRing

/-- **Directed ring.** For $n \ge 1$ nodes $0, 1, \dots, n - 1$, the directed ring has the edges
$j \to j + 1$, indices taken modulo $n$: each node $i$ receives a single edge, from its
predecessor $i - 1$. For $n = 1$ the single node carries a loop; the page takes $n \ge 2$.

Numbering the nodes from $0$ is introduced here.

Source: as defined on the repository page [Odd inhibitory cycle rule for threshold-linear
rings](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/cycle-structure-and-oscillations-in-threshold-linear-networks/odd-inhibitory-cycle-rule-for-threshold-linear-rings.md),
which credits [J. Zang, S. Liu, P. Helson and A. Kumar, *Structural constraints on the emergence
of oscillations in multi-population neural networks* (Theorem 2, conditions (3)-(9), Lemma 1,
Remarks 1-3)][zang2024structural] (not read; unverified). -/
def ring (n : ℕ) [NeZero n] : Digraph (Fin n) where
  Adj j i := i = j + 1

/-- **Signed weights of a ring.** For the directed ring on $n$ nodes, each node excitatory or
inhibitory, and edge magnitudes $w_j$, any real numbers (the page takes them positive), the edge
$j \to j + 1$ carries the weight $W_{j+1, j} = w_j$ if $j$ is excitatory and $W_{j+1, j} = -w_j$ if
$j$ is inhibitory; all other weights are $0$. The magnitude of an edge depends only on its source.

Source: as defined on the repository page [Odd inhibitory cycle rule for threshold-linear
rings](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/cycle-structure-and-oscillations-in-threshold-linear-networks/odd-inhibitory-cycle-rule-for-threshold-linear-rings.md),
which credits [J. Zang, S. Liu, P. Helson and A. Kumar, *Structural constraints on the emergence
of oscillations in multi-population neural networks* (Theorem 2, conditions (3)-(9), Lemma 1,
Remarks 1-3)][zang2024structural] (not read; unverified). -/
noncomputable def ringWeights {n : ℕ} [NeZero n] (inh : Fin n → Bool) (w : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  signedWeights (ring n) inh (fun _ j => w j)

/-- **Stability relative to a set of initial states.** For a threshold-linear network with weights
$W$ and inputs $b$ on finitely many nodes, a set $K$ of states and a state $e$, the point $e$ is
stable for the solutions starting in $K$ when for every $\varepsilon > 0$ there is $\delta > 0$
such that every solution $x$ of $x_i' = -x_i + [\sum_j W_{ij} x_j + b_i]_+$, where
$[y]_+ = \max(y, 0)$, on $[0, \infty)$ with $x(0) \in K$ and $|x(0) - e| < \delta$ satisfies
$|x(t) - e| < \varepsilon$ for all $t \ge 0$.
Distances are in the maximum norm.

Restricting stability to the solutions that start in a given set is introduced here.

Source: as defined on the repository page [Odd inhibitory cycle rule for threshold-linear
rings](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/cycle-structure-and-oscillations-in-threshold-linear-networks/odd-inhibitory-cycle-rule-for-threshold-linear-rings.md),
which credits [J. Zang, S. Liu, P. Helson and A. Kumar, *Structural constraints on the emergence
of oscillations in multi-population neural networks* (Theorem 2, conditions (3)-(9), Lemma 1,
Remarks 1-3)][zang2024structural] (not read; unverified). -/
def IsStableIn {V : Type*} [Fintype V] (W : Matrix V V ℝ) (b : V → ℝ) (K : Set (V → ℝ))
    (e : V → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x, IsIntegralCurveOn x (fun _ => field W b) (Ici 0) →
    x 0 ∈ K → dist (x 0) e < δ → ∀ t ≥ (0 : ℝ), dist (x t) e < ε

-- Unfolds the unexposed definition, for computations in the tests.
theorem ringWeights_apply {n : ℕ} [NeZero n] (inh : Fin n → Bool) (w : Fin n → ℝ) (i j : Fin n) :
    ringWeights inh w i j = if i = j + 1 then (if inh j then -w j else w j) else 0 := by
  classical
  simp only [ringWeights, signedWeights]
  exact if_congr Iff.rfl rfl rfl

/-- The threshold-linear field is Lipschitz, with constant `1 + ∑ᵢ ∑ⱼ |Wᵢⱼ|`. -/
private lemma locallyLipschitz_field {V : Type*} [Fintype V] (W : Matrix V V ℝ) (b : V → ℝ) :
    LocallyLipschitz (field W b) := by
  set C : ℝ := ∑ i, ∑ j, |W i j| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine (LipschitzWith.of_dist_le_mul (K := ⟨1 + C, by positivity⟩) fun x y => ?_).locallyLipschitz
  change dist (field W b x) (field W b y) ≤ (1 + C) * dist x y
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have hxy : ∀ j, |x j - y j| ≤ dist x y := fun j => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist x y j
  have hsum : |(∑ j, W i j * x j) - ∑ j, W i j * y j| ≤ C * dist x y := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ j, (W i j * x j - W i j * y j)| ≤ ∑ j, |W i j * x j - W i j * y j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |W i j| * |x j - y j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_sub, abs_mul]
      _ ≤ ∑ j, |W i j| * dist x y :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (abs_nonneg _)
      _ = (∑ j, |W i j|) * dist x y := by rw [Finset.sum_mul]
      _ ≤ C * dist x y := by
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          rw [hC]
          exact Finset.single_le_sum (f := fun i => ∑ j, |W i j|)
            (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hmax : |max 0 ((∑ j, W i j * x j) + b i) - max 0 ((∑ j, W i j * y j) + b i)| ≤
      |(∑ j, W i j * x j) - ∑ j, W i j * y j| := by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    congr 1; ring
  rw [Real.dist_eq]
  simp only [field, drive]
  calc |-x i + max 0 ((∑ j, W i j * x j) + b i) - (-y i + max 0 ((∑ j, W i j * y j) + b i))|
      ≤ |x i - y i| + |max 0 ((∑ j, W i j * x j) + b i) - max 0 ((∑ j, W i j * y j) + b i)| := by
        rw [show -x i + max 0 ((∑ j, W i j * x j) + b i) - (-y i + max 0 ((∑ j, W i j * y j) + b i))
          = -(x i - y i) + (max 0 ((∑ j, W i j * x j) + b i) -
            max 0 ((∑ j, W i j * y j) + b i)) by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    _ ≤ dist x y + C * dist x y := add_le_add (hxy i) (hmax.trans hsum)
    _ = (1 + C) * dist x y := by ring

/-- **The initial box of a threshold-linear ring is invariant.** Let $n \ge 1$, let each node of the
directed ring on $n$ nodes be excitatory or inhibitory, and let the edge $j \to j + 1$ have
magnitude $w_j > 0$, so that $W_{j+1, j} = w_j$ if $j$ is excitatory and $-w_j$ if $j$ is
inhibitory. Let the inputs be $b_i > 0$ at the nodes $i$ whose predecessor $i - 1$ is inhibitory
and $b_i = 0$ at the other nodes, and let $h$ be the upper corner of the box: $h_i = b_i$ when
$i - 1$ is inhibitory and $h_i = w_{i-1} h_{i-1}$ when $i - 1$ is excitatory. Then every solution
$x$ of the threshold-linear network $x_i' = -x_i + [W_{i, i-1} x_{i-1} + b_i]_+$, where
$[y]_+ = \max(y, 0)$, on $[0, \infty)$ with $0 \le x_i(0) \le h_i$ for every $i$ satisfies
$0 \le x_i(t) \le h_i$ for every $i$ and every $t \ge 0$.

When the ring has inhibitory nodes, the corner is $h_j = b_{a_k} \prod_{i=a_k}^{j-1} w_i$ for the
nodes $a_k \le j < a_{k+1}$ between two consecutive nodes $a_k$, $a_{k+1}$ that follow an
inhibitory node, the page's box. Describing the box through these relations, and allowing rings
without inhibitory nodes, is introduced here.

Source: as stated on the repository page [Odd inhibitory cycle rule for threshold-linear
rings](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/cycle-structure-and-oscillations-in-threshold-linear-networks/odd-inhibitory-cycle-rule-for-threshold-linear-rings.md),
which credits [J. Zang, S. Liu, P. Helson and A. Kumar, *Structural constraints on the emergence
of oscillations in multi-population neural networks* (Lemma 1)][zang2024structural]
(not read; unverified). -/
theorem mapsTo_box {n : ℕ} [NeZero n] {inh : Fin n → Bool} {w b h : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (hbinh : ∀ i, inh (i - 1) = true → 0 < b i)
    (hbexc : ∀ i, inh (i - 1) = false → b i = 0)
    (hhinh : ∀ i, inh (i - 1) = true → h i = b i)
    (hhexc : ∀ i, inh (i - 1) = false → h i = w (i - 1) * h (i - 1))
    {x : ℝ → Fin n → ℝ} (hx : IsIntegralCurveOn x (fun _ => field (ringWeights inh w) b) (Ici 0))
    (hx₀ : x 0 ∈ Icc 0 h) : ∀ t, 0 ≤ t → x t ∈ Icc 0 h := by
  intro t ht
  -- the only edge into `i` comes from `i - 1`
  have hsum : ∀ (y : Fin n → ℝ) (i : Fin n),
      ∑ j, ringWeights inh w i j * y j =
        (if inh (i - 1) then -w (i - 1) else w (i - 1)) * y (i - 1) := by
    intro y i
    rw [Finset.sum_eq_single (i - 1)]
    · simp [ringWeights, signedWeights, ring]
    · intro j _ hj
      have hadj : ¬ (ring n).Adj j i := by
        change ¬ i = j + 1
        intro h'; exact hj (by rw [h', add_sub_cancel_right])
      simp [ringWeights, signedWeights, hadj]
    · simp
  have hin : ∀ y ∈ Icc (0 : Fin n → ℝ) h, ∀ i,
      (y i = (0 : Fin n → ℝ) i → 0 ≤ field (ringWeights inh w) b y i) ∧
        (y i = h i → field (ringWeights inh w) b y i ≤ 0) := by
    intro y hy i
    have hy0 : 0 ≤ y (i - 1) := hy.1 (i - 1)
    refine ⟨fun hyi => ?_, fun hyi => ?_⟩
    · simp only [Pi.zero_apply] at hyi
      simp only [field, drive, hyi, neg_zero, zero_add]
      exact le_max_left _ _
    · simp only [field, drive, hsum, hyi]
      cases hc : inh (i - 1)
      · -- excitatory predecessor
        have hb := hbexc i hc
        have hh := hhexc i hc
        have hyle : y (i - 1) ≤ h (i - 1) := hy.2 (i - 1)
        simp only [Bool.false_eq_true, ite_false, hb, add_zero]
        have hwi := hw (i - 1)
        have h0 : 0 ≤ h i := hh ▸ mul_nonneg hwi.le (hy0.trans hyle)
        rw [hh] at h0 ⊢
        have : w (i - 1) * y (i - 1) ≤ w (i - 1) * h (i - 1) :=
          mul_le_mul_of_nonneg_left hyle hwi.le
        exact neg_add_nonpos_iff.2 (max_le h0 this)
      · -- inhibitory predecessor
        have hb := hbinh i hc
        have hh := hhinh i hc
        simp only [ite_true]
        rw [hh]
        have : -w (i - 1) * y (i - 1) + b i ≤ b i := by
          nlinarith [hw (i - 1)]
        exact neg_add_nonpos_iff.2 (max_le hb.le this)
  have hlohi : (0 : Fin n → ℝ) ≤ h := fun i => (hx₀.1 i).trans (hx₀.2 i)
  exact MathlibExt.Analysis.ODE.mapsTo_Icc_of_inward hlohi (locallyLipschitz_field _ _) hin
    (hx.mono Icc_subset_Ici_self) hx₀ ⟨ht, le_rfl⟩

end Domains.Biology.Neuroscience.ThresholdLinear.InhibitoryRing
