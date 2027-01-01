/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MathlibExt.Analysis.SquaredEuclideanNorm
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global stability of the mean-field SIS equations on a hypergraph

The columns of a binary incidence matrix index hyperedges. A response to the total load on
one edge contributes to every incident node. `decay` concerns the deterministic probability
trajectories, not extinction times of the stochastic process. Time is continuous and the rate
constants refer to the same time unit.
-/

@[expose] public noncomputable section

open Filter Topology Finset Matrix Set
open MathlibExt.Probability.Statistics.HighDimensional (sqL2norm)

namespace Domains.Biology.Epidemiology.HypergraphSIS.Incidence

variable {n m : ℕ}

/-- A real coordinate for each node. Probability states have all coordinates in $[0,1]$. -/
abbrev State (n : ℕ) := Fin n → ℝ

/-- The co-membership matrix of the node-by-edge incidence matrix `I`, diagonal included. -/
def W (I : Matrix (Fin n) (Fin m) ℝ) := I * Iᵀ

/-- With binary entries, `W I i j` counts the edges containing both nodes. For `i = j`
this is the number of edges containing `i`. -/
theorem W_apply {I : Matrix (Fin n) (Fin m) ℝ} (hI : ∀ i h, I i h = 0 ∨ I i h = 1)
    (i j : Fin n) : W I i j = ((univ.filter fun h ↦ I i h = 1 ∧ I j h = 1).card : ℝ) := by
  rw [W, Matrix.mul_apply, ← sum_boole]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [transpose_apply]
  rcases hI i h with hi | hi <;> rcases hI j h with hj | hj <;> simp [hi, hj]

/-- The co-membership matrix is symmetric for every real incidence matrix. -/
theorem W_isHermitian (I : Matrix (Fin n) (Fin m) ℝ) : (W I).IsHermitian := by
  rw [W, ← conjTranspose_eq_transpose_of_trivial]
  exact isHermitian_mul_conjTranspose_self I

/-- `lam` is the greatest real eigenvalue of `A`, attained on a nonzero real vector. -/
def maxEig (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) : Prop :=
  IsGreatest {r : ℝ | ∃ v : State n, v ≠ 0 ∧ A *ᵥ v = r • v} lam

/-- The squared Euclidean norm of a state, not the square of its largest coordinate. -/
abbrev energy (x : State n) : ℝ := sqL2norm x

/-- A real symmetric matrix has quadratic form at most its largest eigenvalue times the
squared Euclidean norm. No positivity of the matrix or its eigenvalues is required. -/
theorem maxEig.quadratic_le {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (h : maxEig A lam) (hs : A.IsHermitian) (x : State n) :
    x ⬝ᵥ (A *ᵥ x) ≤ lam * energy x := by
  have shift : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A).IsHermitian :=
    (isHermitian_one.smul (show IsSelfAdjoint lam from rfl)).sub hs
  have psd : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef := by
    apply shift.posSemidef_iff_eigenvalues_nonneg.mpr
    intro j
    let v := (shift.eigenvectorBasis j).ofLp
    have ne : v ≠ 0 := fun e ↦ shift.eigenvectorBasis.orthonormal.ne_zero j
      ((WithLp.ofLp_eq_zero 2).mp e)
    have eq : A *ᵥ v = (lam - shift.eigenvalues j) • v := by
      have ev := shift.mulVec_eigenvectorBasis j
      rw [sub_mulVec, smul_mulVec, one_mulVec] at ev
      rw [sub_smul, ← ev, sub_sub_cancel]
    exact (sub_le_self_iff lam).mp (h.2 ⟨v, ne, eq⟩)
  have bound := psd.dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at bound
  simpa only [energy, sqL2norm, dotProduct, sq] using bound

/-- A nonnegative response on the nonnegative half-line, vanishing at zero, continuously
differentiable on some initial interval of positive length, with right derivative `d` at zero.
Values on negative inputs are irrelevant. -/
def response (f : ℝ → ℝ) (d : ℝ) : Prop :=
  f 0 = 0 ∧ (∀ u, 0 ≤ u → 0 ≤ f u) ∧ (∃ ε : ℝ, 0 < ε ∧ ContDiffOn ℝ 1 f (Icc 0 ε)) ∧
    HasDerivWithinAt f d (Ici 0) 0

/-- For a concave response with right derivative `d`, the graph lies below the line of
slope `d` through the origin on the entire nonnegative half-line. -/
theorem response.le_tangent {f : ℝ → ℝ} {d u : ℝ} (hf : response f d)
    (hc : ConcaveOn ℝ (Ici 0) f) (hu : 0 ≤ u) : f u ≤ d * u := by
  rcases hu.eq_or_lt with rfl | pos
  · rw [hf.1, mul_zero]
  have hs := hc.slope_le_of_hasDerivWithinAt self_mem_Ici hu pos hf.2.2.2
  rwa [slope_def_field, hf.1, sub_zero, sub_zero, div_le_iff₀ pos] at hs

/-- The load of each edge is the sum of the coordinates of its incident nodes. -/
def load (I : Matrix (Fin n) (Fin m) ℝ) (x : State n) : State m := x ᵥ* I

/-- Sum the response to the load of each incident edge. On indicator states `x` this uses
actual counts. In the mean-field equations `x` is the vector of node probabilities. -/
def force (I : Matrix (Fin n) (Fin m) ℝ) (f : ℝ → ℝ) (x : State n) : State n :=
  I *ᵥ (f ∘ load I x)

/-- The quadratic form of `W` is the sum of the squares of the edge loads. -/
theorem gram (I : Matrix (Fin n) (Fin m) ℝ) (x : State n) :
    x ⬝ᵥ (W I *ᵥ x) = energy (load I x) := by
  rw [W, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  simp only [energy, sqL2norm, load, dotProduct, sq]

/-- Every edge has nonnegative load at a nonnegative state of a binary incidence system. -/
theorem load_nonneg {I : Matrix (Fin n) (Fin m) ℝ} (hI : ∀ i h, I i h = 0 ∨ I i h = 1)
    {x : State n} (hx : 0 ≤ x) (h : Fin m) : 0 ≤ load I x h := by
  change 0 ≤ x ⬝ᵥ (fun i ↦ I i h)
  apply dotProduct_nonneg_of_nonneg hx
  intro i
  rcases hI i h with e | e <;> simp [e]

/-- At a nonnegative state with binary incidences, suppose the response at every edge load
is between zero and `d` times that load. The force is nonnegative and its scalar product
with the state is at most `d` times the co-membership quadratic form. -/
theorem force_bound {I : Matrix (Fin n) (Fin m) ℝ} (hI : ∀ i h, I i h = 0 ∨ I i h = 1)
    {x : State n} (hx : 0 ≤ x) {f : ℝ → ℝ} {d : ℝ}
    (hf : ∀ h, f (load I x h) ∈ Icc 0 (d * load I x h)) :
    0 ≤ force I f x ∧ x ⬝ᵥ force I f x ≤ d * (x ⬝ᵥ (W I *ᵥ x)) := by
  constructor
  · intro i
    change 0 ≤ I i ⬝ᵥ (f ∘ load I x)
    refine dotProduct_nonneg_of_nonneg ?_ (fun h ↦ (hf h).1)
    intro h
    rcases hI i h with e | e <;> simp [e]
  · rw [gram, force, dotProduct_mulVec]
    have le : f ∘ load I x ≤ d • load I x := fun h ↦ (hf h).2
    have h := dotProduct_le_dotProduct_of_nonneg_left le (load_nonneg hI hx)
    rw [dotProduct_smul, smul_eq_mul] at h
    simpa only [energy, sqL2norm, sq, load, dotProduct] using h

/-- A mean-field path with node force `g`, rate scale `β` and recovery rate `δ` stays in
the probability cube at nonnegative times. Each coordinate satisfies the SIS equation,
with the derivative at time zero taken from the right.

Source: D. J. Higham, H.-L. de Kergorlay, *Epidemics on hypergraphs: spectral thresholds for
extinction*, Proceedings of the Royal Society A 477 (2021) 20210232, Eqs. (3.1), (3.2), (4.1),
<https://doi.org/10.1098/rspa.2021.0232>, PMCID PMC8355667 (not read; unverified). -/
def path (β δ : ℝ) (g : State n → State n) (p : ℝ → State n) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ i, p t i ∈ Icc (0 : ℝ) 1 ∧
    HasDerivWithinAt (fun s ↦ p s i) (β * g (p t) i * (1 - p t i) - δ * p t i) (Ici 0) t

variable {β δ L : ℝ} {g : State n → State n} {p : ℝ → State n}

/-- On a time interval where the force is nonnegative and its scalar product with the state
is at most `L` times the energy, the squared Euclidean norm grows by a factor of at most
$\exp(2(\beta L-\delta)t)$, for nonnegative `β`. -/
theorem path.energy_le (hp : path β δ g p) (hβ : 0 ≤ β) {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ Ico 0 t, 0 ≤ g (p s) ∧ p s ⬝ᵥ g (p s) ≤ L * energy (p s)) :
    energy (p t) ≤ energy (p 0) * Real.exp (2 * (β * L - δ) * t) := by
  let E s := energy (p s)
  let D s := ∑ i, 2 * p s i * (β * g (p s) i * (1 - p s i) - δ * p s i)
  have deriv (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt E (D s) (Ici 0) s := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using!
      (HasDerivWithinAt.fun_sum (u := univ) fun i _ ↦ (hp s hs i).2.fun_pow 2)
  have bound (s : ℝ) (hs : s ∈ Ico 0 t) : D s ≤ 2 * (β * L - δ) * E s + 0 := by
    obtain ⟨hg, hL⟩ := hb s hs
    calc
      D s ≤ ∑ i, (2 * β * (p s i * g (p s) i) - 2 * δ * (p s i ^ 2)) := by
        refine sum_le_sum fun i _ ↦ ?_
        have hgi : 0 ≤ g (p s) i := hg i
        linarith only [mul_nonneg (mul_nonneg hβ hgi) (sq_nonneg (p s i))]
      _ = 2 * β * (p s ⬝ᵥ g (p s)) - 2 * δ * energy (p s) := by
        rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rfl
      _ ≤ _ := by
        unfold E
        linarith only [mul_le_mul_of_nonneg_left hL hβ]
  have cont : ContinuousOn E (Icc 0 t) := fun s hs ↦
    (deriv s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have e := le_gronwallBound_of_liminf_deriv_right_le cont
    (fun s hs _ hr ↦ ((deriv s hs.1).mono (Ici_subset_Ici.mpr hs.1)).liminf_right_slope_le hr)
    le_rfl bound t ⟨ht, le_rfl⟩
  rwa [gronwallBound_ε0, sub_zero] at e

/-- A path tends to zero if its nonnegative force has scalar product with the state at
most `L` times the energy along the path, with `0 ≤ β` and `β * L < δ`. -/
theorem path.tendsto_zero (hp : path β δ g p) (hβ : 0 ≤ β) (hlt : β * L < δ)
    (hb : ∀ t, 0 ≤ t → 0 ≤ g (p t) ∧ p t ⬝ᵥ g (p t) ≤ L * energy (p t)) :
    Tendsto p atTop (𝓝 0) := by
  have rate : 0 < 2 * (δ - β * L) := mul_pos zero_lt_two (sub_pos.mpr hlt)
  have lim : Tendsto (fun t ↦ energy (p 0) * Real.exp (2 * (β * L - δ) * t)) atTop (𝓝 0) := by
    have e := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop rate)).const_mul (energy (p 0))
    rw [show 2 * (β * L - δ) = -(2 * (δ - β * L)) by ring]
    simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using e
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  apply squeeze_zero_norm' _ (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa using lim.sqrt)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have hi : p t i ^ 2 ≤ energy (p t) :=
    single_le_sum (f := fun j ↦ p t j ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
  exact hi.trans (hp.energy_le hβ ht fun s hs ↦ hb s hs.1)

/-- **Mean-field hypergraph SIS: global stability.** Let `I` be the binary incidence matrix
of `n` nodes and `m` hyperedges. The co-membership matrix $W=I I^{\mathsf T}$ has largest
real eigenvalue `lam`. Let the response be nonnegative and concave on $[0,\infty)$, vanish
at zero and be $C^1$ near zero on that half-line, with right derivative `d` at zero.

For positive rate scale $\beta$ and recovery rate $\delta$ with
$\lambda(W)d\beta/\delta<1$, every probability-valued solution of
$\dot p_i=\beta(1-p_i)\sum_h I_{ih} f(\sum_j p_j I_{jh})-\delta p_i$
tends to zero. The initial probability vector may be anywhere in $[0,1]^n$.

Source: D. J. Higham, H.-L. de Kergorlay, *Epidemics on hypergraphs: spectral thresholds for
extinction*, Proceedings of the Royal Society A 477 (2021) 20210232, Eqs. (3.1), (3.2), (4.1),
Theorem 6.5, <https://doi.org/10.1098/rspa.2021.0232>, PMCID PMC8355667
(not read; unverified). -/
theorem decay (I : Matrix (Fin n) (Fin m) ℝ) (β δ d lam : ℝ) (f : ℝ → ℝ)
    (hI : ∀ i h, I i h = 0 ∨ I i h = 1) (hβ : 0 < β) (hδ : 0 < δ) (hf : response f d)
    (hc : ConcaveOn ℝ (Ici 0) f) (heig : maxEig (W I) lam) (h : lam * d * β / δ < 1)
    (p : ℝ → State n) (hp : path β δ (force I f) p) : Tendsto p atTop (𝓝 0) := by
  have hd : 0 ≤ d := by
    simpa using (hf.2.1 1 zero_le_one).trans (hf.le_tangent hc zero_le_one)
  have hlt : β * (d * lam) < δ := by linarith only [(div_lt_one hδ).mp h]
  apply hp.tendsto_zero hβ.le hlt
  intro t ht
  have hx : 0 ≤ p t := fun i ↦ (hp t ht i).1.1
  obtain ⟨hn, hb⟩ := force_bound (d := d) (f := f) hI hx fun e ↦ by
    have hu := load_nonneg hI hx e
    exact ⟨hf.2.1 _ hu, hf.le_tangent hc hu⟩
  refine ⟨hn, hb.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (heig.quadratic_le (W_isHermitian I) _) hd

end Domains.Biology.Epidemiology.HypergraphSIS.Incidence
