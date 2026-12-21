/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.NeighborJoiningRobustness
public import MathlibExt.Geometry.Hyperbolic.Hyperboloid
import MathlibExt.Topology.MetricSpace.GromovHyperbolicTriangles
import Mathlib.Tactic.FieldSimp

/-!
# Neighbor joining and hyperbolic embeddings

The ATLAS page *Neighbour-joining decoding of hyperbolic embeddings* states two results.
The least four-point constant of the hyperboloid scales inversely with the square root
of the magnitude of the curvature. Neighbor joining recovers the internal splits of a
binary tree under the strict half-edge error bound.
-/

noncomputable section

namespace Cslib.Bioinformatics.Phylogenetics.NeighborJoining

open MathlibExt.Hyperbolic Metric Real Filter Finset
open scoped Topology

variable {d : ℕ}

private def coshRatio (x y : Hyperboloid d) : ℝ :=
  cosh (dist x y) / (cosh (dist (Hyperboloid.origin d) x) * cosh (dist (Hyperboloid.origin d) y))

private theorem coshRatio_triangle (x y z : Hyperboloid d) :
    coshRatio x z ≤ 2 * (coshRatio x y + coshRatio y z) := by
  -- In the unit ball, twice the ratio is the squared chord length plus the
  -- two radial deficits `1 - ‖u‖²` and `1 - ‖v‖²`.
  let u (p : Hyperboloid d) := (p : Minkowski d).1⁻¹ • (p : Minkowski d).2
  have hu (p : Hyperboloid d) : ‖u p‖ ^ 2 ≤ 1 := by
    have hp := p.fst_pos
    have h : ‖u p‖ ≤ 1 := by
      unfold u
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
        inv_mul_le_iff₀ hp, mul_one]
      exact p.norm_snd_le_fst
    nlinarith [norm_nonneg (u p)]
  have eq (p q : Hyperboloid d) : coshRatio p q = 1 - inner ℝ (u p) (u q) := by
    have hp := p.fst_pos
    have hq := q.fst_pos
    unfold coshRatio u
    rw [Hyperboloid.cosh_dist_origin, Hyperboloid.cosh_dist_origin, Hyperboloid.cosh_dist,
      lorentzForm_apply, real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  have ht := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub (u x) (u y) (u z)) 2
  have h : ‖u x - u z‖ ^ 2 ≤ 2 * (‖u x - u y‖ ^ 2 + ‖u y - u z‖ ^ 2) := by
    linarith [sq_nonneg (‖u x - u y‖ - ‖u y - u z‖)]
  simp only [norm_sub_sq_real] at h
  rw [eq, eq, eq]
  linarith [hu x, hu y, hu z]

private theorem exp_gromovProduct_bounds (x y : Hyperboloid d) :
    exp (-2 * gromovProduct (Hyperboloid.origin d) x y) ≤ 2 * coshRatio x y ∧
    coshRatio x y ≤ 4 * exp (-2 * gromovProduct (Hyperboloid.origin d) x y) := by
  have lo {t : ℝ} (ht : 0 ≤ t) : cosh t ≤ exp t := by
    rw [cosh_eq]
    linarith [exp_le_exp.mpr (show -t ≤ t by linarith)]
  have hi (t : ℝ) : exp t ≤ 2 * cosh t := by
    rw [cosh_eq]
    linarith [exp_pos (-t)]
  let o := Hyperboloid.origin d
  rw [show -2 * gromovProduct o x y = dist x y - (dist o x + dist o y) by
    rw [gromovProduct_eq]; ring, exp_sub, exp_add]
  unfold coshRatio
  constructor
  · rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (hi _) (by positivity)
      (mul_le_mul (lo dist_nonneg) (lo dist_nonneg) (cosh_pos _).le (exp_pos _).le)
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ exp (dist x y) * (2 * cosh (dist o x) * (2 * cosh (dist o y))) := by
        gcongr
        · exact lo dist_nonneg
        · exact hi _
        · exact hi _
      _ = _ := by unfold o; ring

private theorem hyperboloid_gromov (d : ℕ) : IsGromovHyperbolic (Hyperboloid d) := by
  refine ⟨_, isDeltaHyperbolic_two_mul_of_basepoint (o := Hyperboloid.origin d)
    (δ := log 32 / 2) (by positivity) ?_⟩
  intro x y z
  let o := Hyperboloid.origin d
  let m := min (gromovProduct o x y) (gromovProduct o y z)
  have h₁ : exp (-2 * gromovProduct o x y) ≤ exp (-2 * m) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_left _ _) (by norm_num))
  have h₂ : exp (-2 * gromovProduct o y z) ≤ exp (-2 * m) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_right _ _) (by norm_num))
  have h : exp (-2 * gromovProduct o x z) ≤ exp (log 32 + -2 * m) := by
    rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 32)]
    linarith only [h₁, h₂, (exp_gromovProduct_bounds x z).1, (exp_gromovProduct_bounds x y).2,
      (exp_gromovProduct_bounds y z).2, coshRatio_triangle x y z]
  change m - log 32 / 2 ≤ gromovProduct o x z
  linarith only [exp_le_exp.mp h]

public section

/-- **Hyperbolic embeddings and neighbor joining.** In dimension $d ≥ 2$, for curvature
$κ < 0$ the least nonnegative four-point constant (additive slack twice the constant)
for hyperboloid distance divided by $\sqrt{-κ}$ is the unit-curvature minimum divided
by $\sqrt{-κ}$, and tends to zero as $κ$ tends to $-\infty$. The restriction `_hd`
is the dimension range of the statement; the proof works in every dimension.

For a finite binary phylogenetic tree with positive edge lengths and leaf path metric,
let $μ$ be any lower bound on all edge lengths, in particular their minimum. For any
symmetric dissimilarity with zero diagonal, including the distances between embedded
taxa, assume each off-diagonal error is strictly below $μ/2$. Every neighbor-joining
run ending with at most three clusters then recovers exactly the internal edge splits,
with either side of a split counted as a formed cluster. -/
theorem hyperbolicEmbedding_neighborJoining :
    (∀ (d : ℕ) (_hd : 2 ≤ d), ∃ δ : ℝ → ℝ,
      (∀ κ < 0, IsLeast {r : ℝ | 0 ≤ r ∧ ∀ x y z w : Hyperboloid d,
        dist x w / √(-κ) + dist y z / √(-κ) ≤
          max (dist x y / √(-κ) + dist z w / √(-κ))
            (dist x z / √(-κ) + dist y w / √(-κ)) + 2 * r} (δ κ) ∧
        δ κ = δ (-1) / √(-κ)) ∧ Tendsto δ atBot (𝓝 0)) ∧
    (∀ {X : Type*} {V : Type*} [Fintype X] [DecidableEq X] [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X → V},
      IsBinaryPhylogeneticTree G ι → ∀ (w : Sym2 V → ℝ), (∀ e ∈ G.edgeSet, 0 < w e) →
      ∀ (t : X → X → ℝ), (∀ x y (p : G.Walk (ι x) (ι y)), p.IsPath →
        t x y = (p.edges.map w).sum) →
      ∀ (μ : ℝ), (∀ e ∈ G.edgeSet, μ ≤ w e) →
      ∀ (D : X → X → ℝ), (∀ x y, D x y = D y x) → (∀ x, D x x = 0) →
      (∀ x y, x ≠ y → |D x y - t x y| < μ / 2) →
      ∀ {S Dc C}, NJRun D S Dc C → S.card ≤ 3 → ∀ A : Finset X,
        (A ∈ C ∨ univ \ A ∈ C) ↔ ∃ a b, G.Adj a b ∧ a ∉ Set.range ι ∧ b ∉ Set.range ι ∧
          ∀ x, x ∈ A ↔ (G.deleteEdges {s(a, b)}).Reachable (ι x) a) := by
  constructor
  · intro d _hd
    let B (s : ℝ) := {r : ℝ | 0 ≤ r ∧ ∀ x y z w : Hyperboloid d,
      dist x w / s + dist y z / s ≤
        max (dist x y / s + dist z w / s) (dist x z / s + dist y w / s) + 2 * r}
    have ne : (B 1).Nonempty := by
      obtain ⟨r, hr⟩ := hyperboloid_gromov d
      refine ⟨r, hr.nonneg, fun x y z w => ?_⟩
      have h := hr.four_point x y w z
      simp only [gromovProduct_eq, dist_comm, div_one, min_def, max_def] at h ⊢
      split_ifs at h ⊢ <;> linarith
    -- Each quadruple imposes a closed lower bound on the constant.
    have least : IsLeast (B 1) (sInf (B 1)) := by
      have h₀ : ∀ r ∈ B 1, 0 ≤ r := fun _ hr => hr.1
      refine ⟨⟨le_csInf ne h₀, fun x y z w => ?_⟩, fun _ hr => csInf_le ⟨0, h₀⟩ hr⟩
      rw [← sub_le_iff_le_add', mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact le_csInf ne fun r hr => by linarith only [hr.2 x y z w]
    have scale (s : ℝ) (hs : 0 < s) (r : ℝ) : r ∈ B s ↔ r * s ∈ B 1 := by
      simp only [B, Set.mem_ofPred_eq, div_one, mul_nonneg_iff_of_pos_right hs,
        ← add_div, max_div_div_right hs.le, ← sub_le_iff_le_add', ← sub_div,
        div_le_iff₀ hs, mul_assoc]
    refine ⟨fun κ => sInf (B 1) / √(-κ), fun κ hκ => ?_,
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_neg_atBot_atTop)⟩
    have hs := Real.sqrt_pos.mpr (neg_pos.mpr hκ)
    refine ⟨⟨(scale _ hs _).mpr ?_, fun r hr => (div_le_iff₀ hs).mpr
      (least.2 ((scale _ hs r).mp hr))⟩, by simp⟩
    rw [div_mul_cancel₀ _ hs.ne']
    exact least.1
  · intro X V _ _ _ G _ ι hT w hw t ht μ hμ D hsymm hdiag herr S Dc C hrun hS A
    exact njRun_splits_of_abs_sub_lt hT hw ht (fun a b hab _ _ => hμ s(a, b) hab)
      hsymm hdiag herr hrun hS A

end

end Cslib.Bioinformatics.Phylogenetics.NeighborJoining
