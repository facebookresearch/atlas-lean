/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.NonnegativeLeastSquares
public import MathlibExt.Combinatorics.SimpleGraph.SplitDecompositionCanonicalDecompResidueEqZeroOfTreeLike
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Circular split weights by nonnegative least squares

The taxa are indexed by their positions in the supplied order. The design matrix uses the same
index type for observations and weights. A nonnegative least-squares fit exists for every input.

## References

* [D. Bryant and D. H. Huson, *NeighborNet: improved algorithms and implementation*
  (§§2–4) (not read; unverified)][bryantHuson2023NeighborNet].
-/

@[expose] public noncomputable section

namespace Cslib.Bioinformatics.Phylogenetics.CircularSplits

open Matrix Cslib.MachineLearning.LeastSquares
open WantedExt.Biology.ComputationalBiology.SplitDecompositionWanted (splitMetric)

/-- A pair of positions $a<b$ among $n$ ordered taxa, numbered from zero. As a row this denotes
an observation at $a,b$; as a column it denotes the split with side $(a,b]$. There are no pairs
when $n<2$. -/
abbrev TaxonPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

variable {n : ℕ}

/-- The circular split design matrix for $n$ taxa in the given order. Its entry in row $i<j$
and column $a<b$ is one if exactly one of $i,j$ belongs to $(a,b]$, and zero otherwise. -/
def design (n : ℕ) : Matrix (TaxonPair n) (TaxonPair n) ℝ :=
  Matrix.of fun ij ab => splitMetric (Finset.Ioc ab.val.1 ab.val.2) ij.val.1 ij.val.2

/-- **Circular split weights by nonnegative least squares.** Store observations $d_{ij}$ for
$i<j$ in the fixed taxon order. The weight $w_{ab}$ belongs to the interval from $a+1$ through
$b$, excluding position zero. For every pair the prediction sums the weights of all intervals
separating that pair. A fit has nonnegative weights and minimizes the sum of squared differences
between observations and predictions over all such weights. For fewer than two taxa the sum is
empty. The observations may be arbitrary real numbers.

Source: [D. Bryant and D. H. Huson, *NeighborNet: improved algorithms and implementation*
(§§2–4) (not read; unverified)][bryantHuson2023NeighborNet]. -/
def IsFit (d w : TaxonPair n → ℝ) : Prop :=
  0 ≤ w ∧ IsMinOn (fun v => ∑ ij, (d ij - (design n *ᵥ v) ij) ^ 2) (Set.Ici 0) w

/-- Every real observation vector on the pairs of $n$ ordered taxa has a nonnegative
least-squares fit by circular split weights. -/
theorem exists_isFit (d : TaxonPair n → ℝ) : ∃ w, IsFit d w := by
  let e := (Fintype.equivFin (TaxonPair n)).symm
  let A := (design n).submatrix e id
  have he : rss A (d ∘ e) = fun v => ∑ ij, (d ij - (design n *ᵥ v) ij) ^ 2 := by
    funext v
    rw [rss_eq_sum, ← e.sum_comp (fun ij => (d ij - (design n *ᵥ v) ij) ^ 2)]
    rfl
  simpa only [IsFit, he] using exists_nnls A (d ∘ e)

/-- A nonnegative weight vector predicting every observed pair distance exactly is a fit. -/
theorem isFit_of_exact {d w : TaxonPair n → ℝ} (hw : 0 ≤ w) (h : design n *ᵥ w = d) :
    IsFit d w := by
  refine ⟨hw, isMinOn_iff.mpr fun v _ => ?_⟩
  simpa only [h, sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] using
    Finset.sum_nonneg (s := Finset.univ) (fun ij _ => sq_nonneg (d ij - (design n *ᵥ v) ij))

/-- The symmetric extension of the pair observations to all ordered pairs, with zero diagonal. -/
def distance (d : TaxonPair n → ℝ) (i j : Fin n) : ℝ :=
  if h : i < j then d ⟨(i, j), h⟩ else if h : j < i then d ⟨(j, i), h⟩ else 0

/-- The Crofton value for the split $(a,b]$ is half the sum of distances at $(a,b)$ and
$(a+1,b+1)$ minus half the sum at $(a,b+1)$ and $(a+1,b)$. Successors wrap to zero after the
last taxon. Distances are symmetric with zero diagonal.

Source: [D. Bryant and D. H. Huson, *NeighborNet: improved algorithms and implementation*
(§§2–4, Eqs. 3–13) (not read; unverified)][bryantHuson2023NeighborNet]. -/
def crofton (d : TaxonPair n → ℝ) (ab : TaxonPair n) : ℝ :=
  let a := ab.val.1
  let b := ab.val.2
  let next := finRotate n
  (distance d a b + distance d (next a) (next b) - distance d a (next b) -
    distance d (next a) b) / 2

private theorem distance_design (w : TaxonPair n → ℝ) (i j : Fin n) :
    distance (design n *ᵥ w) i j =
      ∑ s : TaxonPair n, splitMetric (Finset.Ioc s.val.1 s.val.2) i j * w s := by
  unfold distance
  split
  · rfl
  split
  · apply Finset.sum_congr rfl
    intro s _
    change splitMetric _ j i * w s = _
    simp only [splitMetric, and_comm, or_comm]
  · have : i = j := by omega
    simp [this, splitMetric, -Finset.mem_Ioc]

-- The indicator of (l,r] jumps up at l and down at r, including the wrap to zero.
private theorem split_difference (s t : TaxonPair n) :
    let D := splitMetric (Finset.Ioc t.val.1 t.val.2)
    let a := s.val.1
    let b := s.val.2
    let next := finRotate n
    (D a b + D (next a) (next b) - D a (next b) - D (next a) b) / 2 =
      if t = s then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := s
  obtain ⟨⟨l, r⟩, hlr⟩ := t
  change a < b at hab
  change l < r at hlr
  let u (i : Fin n) : ℝ := if i ∈ Finset.Ioc l r then 1 else 0
  have delta (i j) : splitMetric (Finset.Ioc l r) i j = u i + u j - 2 * u i * u j := by
    by_cases hi : i ∈ Finset.Ioc l r <;> by_cases hj : j ∈ Finset.Ioc l r <;>
      norm_num [splitMetric, u, hi, hj, -Finset.mem_Ioc]
  have jump (i : Fin n) : u (finRotate n i) - u i =
      if i = l then 1 else if i = r then -1 else 0 := by
    have h : (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
      cases n with
      | zero => exact i.elim0
      | succ m => simp only [coe_finRotate, Fin.ext_iff, Fin.val_last, Nat.succ.injEq]
    simp only [u, Finset.mem_Ioc]
    split_ifs at h ⊢ <;> first | omega | norm_num
  dsimp only
  rw [delta, delta, delta, delta]
  have he : (⟨(l, r), hlr⟩ : TaxonPair n) = ⟨(a, b), hab⟩ ↔ l = a ∧ r = b := by
    simp
  simp only [he]
  trans -(u (finRotate n a) - u a) * (u (finRotate n b) - u b)
  · ring
  rw [jump, jump]
  split_ifs <;> first | omega | norm_num

/-- Crofton inversion recovers every real weight vector from the corresponding pair sums. -/
theorem crofton_design (w : TaxonPair n → ℝ) : crofton (design n *ᵥ w) = w := by
  funext s
  unfold crofton
  simp only [distance_design, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  rw [Finset.sum_eq_single s]
  · simp only [← add_mul, ← sub_mul, mul_div_right_comm, split_difference, ite_true, one_mul]
  · intro t _ h
    simp only [← add_mul, ← sub_mul, mul_div_right_comm, split_difference, ite_eq_right h, zero_mul]
  · simp

/-- For arbitrary observed pair values, the Crofton weights reproduce the observations,
without a sign restriction on the weights. -/
theorem design_crofton (d : TaxonPair n → ℝ) : design n *ᵥ crofton d = d := by
  have hinj : Function.Injective (design n).mulVec :=
    Function.LeftInverse.injective (g := crofton) crofton_design
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp hinj) d
  rw [crofton_design]

/-- If the Crofton weights of the observations are nonnegative, they solve the circular
nonnegative least-squares problem. -/
theorem isFit_crofton {d : TaxonPair n → ℝ} (h : 0 ≤ crofton d) : IsFit d (crofton d) :=
  isFit_of_exact h (design_crofton d)

/-- For pair observations $d$ and feasible weights $w$, project the gradient of the squared
residual sum by keeping $2A^T(Aw-d)$ on positive coordinates and taking its minimum with zero
elsewhere, where $A$ is the circular split design matrix. -/
def projectedGradient (d w : TaxonPair n → ℝ) (s : TaxonPair n) : ℝ :=
  let g := 2 * ((design n)ᵀ *ᵥ (design n *ᵥ w - d)) s
  if 0 < w s then g else min g 0

open Filter Topology in
/-- For any real observations on pairs of $n$ ordered taxa, a nonnegative vector of interval
weights minimizes the sum of squared pair residuals if and only if its projected gradient is
zero. The gradient is that of the full sum of squares, without a factor of one half.

Source: [D. Bryant and D. H. Huson, *NeighborNet: improved algorithms and implementation*
(§§2–4) (not read; unverified)][bryantHuson2023NeighborNet]. -/
theorem isFit_iff_projectedGradient_eq_zero (d w : TaxonPair n → ℝ)
    (hw : 0 ≤ w) : IsFit d w ↔ projectedGradient d w = 0 := by
  let A := design n
  let z := Aᵀ *ᵥ (A *ᵥ w - d)
  let loss (v : TaxonPair n → ℝ) := ∑ ij, (d ij - (A *ᵥ v) ij) ^ 2
  have expand (v : TaxonPair n → ℝ) (t : ℝ) :
      loss (w + t • v) = loss w + t * (2 * (v ⬝ᵥ z) + t * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v))) := by
    have err (x) : loss x = (A *ᵥ x - d) ⬝ᵥ (A *ᵥ x - d) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply]
      ring
    rw [err, err, mulVec_add, mulVec_smul, add_sub_right_comm, add_dotProduct,
      dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, dotProduct_comm (A *ᵥ w - d) (A *ᵥ v)]
    have hz : (A *ᵥ v) ⬝ᵥ (A *ᵥ w - d) = v ⬝ᵥ z := by
      unfold z
      rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm v, mulVec_transpose]
    rw [hz]
    simp only [smul_eq_mul]
    ring
  constructor
  · rintro ⟨_, hmin⟩
    -- Compare with points on the segment from w to any other feasible vector.
    have dir (v : TaxonPair n → ℝ) (hv : 0 ≤ w + v) : 0 ≤ v ⬝ᵥ z := by
      let p (t : ℝ) := 2 * (v ⬝ᵥ z) + t * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v))
      have hc : Continuous p := by unfold p; fun_prop
      have h0 : 0 ≤ p 0 := by
        apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0))
        filter_upwards [self_mem_nhdsWithin,
          (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
          with t ht ht'
        change 0 < t at ht
        have hfeas : 0 ≤ w + t • v := by
          rw [show w + t • v = (1 - t) • w + t • (w + v) by module]
          exact add_nonneg (smul_nonneg (sub_nonneg.mpr ht'.le) hw) (smul_nonneg ht.le hv)
        have hle : loss w ≤ loss (w + t • v) := isMinOn_iff.mp hmin _ hfeas
        rw [expand, le_add_iff_nonneg_right] at hle
        exact nonneg_of_mul_nonneg_right hle ht
      simpa [p] using h0
    funext s
    have hp := dir (Pi.single s 1) (add_nonneg hw (Pi.single_nonneg.mpr zero_le_one))
    rw [single_dotProduct, one_mul] at hp
    change (if 0 < w s then 2 * z s else min (2 * z s) 0) = 0
    split
    · rename_i hs
      have hn := dir (-Pi.single s (w s)) (by
        rw [← sub_eq_add_neg, sub_nonneg]
        intro i
        by_cases hi : i = s
        · simp [hi]
        · simpa [Pi.single_eq_of_ne hi] using hw i)
      rw [neg_dotProduct, single_dotProduct] at hn
      nlinarith
    · exact min_eq_right (by positivity)
  · intro hg
    refine ⟨hw, isMinOn_iff.mpr fun v hv => ?_⟩
    change 0 ≤ v at hv
    have hdir : 0 ≤ (v - w) ⬝ᵥ z := by
      apply Finset.sum_nonneg
      intro i _
      have hi := congrFun hg i
      change (if 0 < w i then 2 * z i else min (2 * z i) 0) = 0 at hi
      rw [Pi.sub_apply]
      split at hi
      · rw [show z i = 0 by linarith, mul_zero]
      · rename_i h
        rw [show w i = 0 from le_antisymm (not_lt.mp h) (hw i), sub_zero]
        exact mul_nonneg (hv i) (by linarith [min_le_left (2 * z i) 0])
    have hstep := expand (v - w) 1
    rw [one_smul, add_sub_cancel, one_mul, one_mul] at hstep
    change loss w ≤ loss v
    rw [hstep]
    exact le_add_of_nonneg_right (add_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _))

/-- Initialization and stopping conditions for the iterative branch of the circular split fit.
When some Crofton value is negative, the initial vector clips the values at zero. All iterates
through step $k$ are feasible, and $k$ is the first step at which the Euclidean norm of the
projected gradient is strictly below the tolerance $δ$. No update rule is imposed.

Source: [D. Bryant and D. H. Huson, *NeighborNet: improved algorithms and implementation*
(§§2–4) (not read; unverified)][bryantHuson2023NeighborNet]. -/
def IsStoppingStep (d : TaxonPair n → ℝ) (δ : ℝ) (w : ℕ → TaxonPair n → ℝ) (k : ℕ) : Prop :=
  let normAt := fun i => ‖WithLp.toLp 2 (projectedGradient d (w i))‖
  (¬ 0 ≤ crofton d) ∧ w 0 = crofton d ⊔ 0 ∧ (∀ i ≤ k, 0 ≤ w i) ∧
    (∀ i < k, δ ≤ normAt i) ∧ normAt k < δ

end Cslib.Bioinformatics.Phylogenetics.CircularSplits
