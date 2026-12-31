/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.AverageReplaceOneIdentity
public import MathlibExt.Analysis.Convex.StrongConvexMinimizer

/-!
# Stability of regularized loss minimization

Let $W$ be a real inner product space of hypotheses, for instance $\mathbb R^d$, and $\ell(w, z)$ a
loss, convex and $\rho$-Lipschitz in $w$ for every example $z$, with $\rho \ge 0$. For $\lambda > 0$
and a sample $S$ of $m \ge 1$ examples, regularized loss minimization returns a minimizer of
$F_S(w) = L_S(w) + \lambda \lVert w \rVert^2$, with $L_S$ the empirical risk. On a
finite-dimensional space the minimizer exists, and it is unique because $F_S$ is $2\lambda$-strongly
convex. Replacing one example moves it by at most $2\rho / (\lambda m)$, so the algorithm is
on-average replace-one stable with rate $2\rho^2 / (\lambda m)$.

* `exists_isMinOn_regularized`, `norm_le_of_isMinOn_regularized`, `eq_of_isMinOn_regularized`: the
  minimizer exists, lies in the ball of radius $\rho / \lambda$ and is unique.
* `norm_sub_le_of_isMinOn_update`, `loss_sub_le_of_isMinOn_update`,
  `isOnAverageReplaceOneStable_regularized`: the stability.

The quadratic growth $F_S(v) - F_S(u) \ge \lambda \lVert v - u \rVert^2$ around a minimizer $u$
comes from `add_sq_le_of_isMinOn`, as $F_S$ is $2\lambda$-strongly convex
(`strongConvexOn_iff_convex`). The algorithm is any rule that returns a minimizer on every sample, a
deterministic learner for `IsOnAverageReplaceOneStable`, whose seed is the point mass on `Unit`. The
Lipschitz condition is $|\ell(w, z) - \ell(w', z)| \le \rho \lVert w - w' \rVert$.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*,
  Cambridge University Press, 2014, Corollary 13.6.
-/

@[expose] public section

namespace CSLibExt.MachineLearning.GeneralizationBounds

open MeasureTheory

variable {W 𝒵 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

-- quadratic growth around a minimizer: `G + λ‖·‖²` is `2λ`-strongly convex for convex `G`
private theorem mul_norm_sub_sq_le_of_isMinOn_add_sq {G : W → ℝ} (hG : ConvexOn ℝ Set.univ G)
    {lam : ℝ} {u : W} (hu : IsMinOn (fun w ↦ G w + lam * ‖w‖ ^ 2) Set.univ u) (v : W) :
    lam * ‖v - u‖ ^ 2 ≤ (G v + lam * ‖v‖ ^ 2) - (G u + lam * ‖u‖ ^ 2) := by
  have hs : StrongConvexOn Set.univ (2 * lam) fun w ↦ G w + lam * ‖w‖ ^ 2 := by
    rw [strongConvexOn_iff_convex]
    convert hG using 2 with w
    ring
  have h := MathlibExt.Analysis.Convex.StrongConvexMinimizer.add_sq_le_of_isMinOn hs
    (Set.mem_univ u) hu (Set.mem_univ v)
  linarith

-- the empirical risk of losses convex in the hypothesis is convex
private theorem convexOn_empiricalRisk {m : ℕ} [NeZero m] {ℓ : W → 𝒵 → ℝ}
    (hconv : ∀ z, ConvexOn ℝ Set.univ fun w ↦ ℓ w z) (S : Fin m → 𝒵) :
    ConvexOn ℝ Set.univ (empiricalRisk ℓ S) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [empiricalRisk, smul_eq_mul]
  have h : ∑ i, ℓ (a • x + b • y) (S i) ≤ a * ∑ i, ℓ x (S i) + b * ∑ i, ℓ y (S i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [smul_eq_mul] using (hconv (S i)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hm : (0 : ℝ) ≤ 1 / m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hm]

omit [InnerProductSpace ℝ W] in
-- the empirical risk is Lipschitz with the constant of the losses
private theorem abs_empiricalRisk_sub_le {m : ℕ} [NeZero m] {ℓ : W → 𝒵 → ℝ} {ρ : ℝ}
    (hlip : ∀ z w w', |ℓ w z - ℓ w' z| ≤ ρ * ‖w - w'‖) (S : Fin m → 𝒵) (w w' : W) :
    |empiricalRisk ℓ S w - empiricalRisk ℓ S w'| ≤ ρ * ‖w - w'‖ := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))
  simp only [empiricalRisk]
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / m)]
  calc 1 / (m : ℝ) * |∑ i, (ℓ w (S i) - ℓ w' (S i))|
      ≤ 1 / m * ∑ _i : Fin m, ρ * ‖w - w'‖ := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hlip _ _ _)
    _ = ρ * ‖w - w'‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **For a finite-dimensional real inner product space $W$, losses $\ell(w, z)$ that are
$\rho$-Lipschitz in $w$ with $\rho \ge 0$, $\lambda > 0$ and a sample $S$ of $m \ge 1$ examples, the
objective $F_S(w) = L_S(w) + \lambda \lVert w \rVert^2$, with $L_S$ the empirical risk on $S$, has a
minimizer.**

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014, Corollary 13.6, in substance; derived here from the
compactness of the ball. -/
theorem exists_isMinOn_regularized [FiniteDimensional ℝ W] {m : ℕ} [NeZero m]
    {ℓ : W → 𝒵 → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hlip : ∀ z w w', |ℓ w z - ℓ w' z| ≤ ρ * ‖w - w'‖)
    {lam : ℝ} (hlam : 0 < lam) (S : Fin m → 𝒵) :
    ∃ u, IsMinOn (fun w ↦ empiricalRisk ℓ S w + lam * ‖w‖ ^ 2) Set.univ u := by
  set F := fun w ↦ empiricalRisk ℓ S w + lam * ‖w‖ ^ 2
  have hcont : Continuous F := by
    refine Continuous.add ?_ (continuous_const.mul (continuous_norm.pow 2))
    refine Metric.continuous_iff.2 fun w ε hε ↦ ⟨ε / (ρ + 1), by positivity, fun w' hw' ↦ ?_⟩
    rw [Real.dist_eq]
    calc |empiricalRisk ℓ S w' - empiricalRisk ℓ S w| ≤ ρ * ‖w' - w‖ :=
          abs_empiricalRisk_sub_le hlip S w' w
      _ ≤ (ρ + 1) * dist w' w := by rw [dist_eq_norm]; nlinarith [norm_nonneg (w' - w)]
      _ < (ρ + 1) * (ε / (ρ + 1)) := by gcongr
      _ = ε := by field_simp
  obtain ⟨u, -, hu⟩ := (isCompact_closedBall (0 : W) (ρ / lam)).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hcont.continuousOn
  refine ⟨u, fun w _ ↦ ?_⟩
  by_cases hw : w ∈ Metric.closedBall (0 : W) (ρ / lam)
  · exact hu hw
  · have h0 := hu (Metric.mem_closedBall_self (by positivity : (0 : ℝ) ≤ ρ / lam))
    simp only [Set.mem_ofPred_eq] at h0 ⊢
    rw [Metric.mem_closedBall, dist_zero_right, not_le, div_lt_iff₀ hlam] at hw
    have hl := abs_empiricalRisk_sub_le hlip S w 0
    rw [sub_zero] at hl
    have hF0 : F 0 = empiricalRisk ℓ S 0 := by simp [F]
    simp only [F] at h0 ⊢
    rw [norm_zero] at h0
    nlinarith [abs_le.1 hl, norm_nonneg w]

omit [InnerProductSpace ℝ W] in
/-- **For losses $\rho$-Lipschitz in $w$ with $\rho \ge 0$, $\lambda > 0$ and a minimizer $u$ of
$F_S(w) = L_S(w) + \lambda \lVert w \rVert^2$, with $L_S$ the empirical risk on the sample $S$ of
$m \ge 1$ examples: $\lVert u \rVert \le \rho / \lambda$.**

Source: derived here. -/
theorem norm_le_of_isMinOn_regularized {m : ℕ} [NeZero m] {ℓ : W → 𝒵 → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlip : ∀ z w w', |ℓ w z - ℓ w' z| ≤ ρ * ‖w - w'‖) {lam : ℝ} (hlam : 0 < lam)
    {S : Fin m → 𝒵} {u : W}
    (hu : IsMinOn (fun w ↦ empiricalRisk ℓ S w + lam * ‖w‖ ^ 2) Set.univ u) :
    ‖u‖ ≤ ρ / lam := by
  have h0 := hu (Set.mem_univ (0 : W))
  simp only [Set.mem_ofPred_eq, norm_zero] at h0
  have hl := abs_empiricalRisk_sub_le hlip S u 0
  rw [sub_zero] at hl
  rw [le_div_iff₀ hlam]
  rcases (norm_nonneg u).lt_or_eq with hpos | hzero
  · have h1 : (lam * ‖u‖) * ‖u‖ ≤ ρ * ‖u‖ := by nlinarith [abs_le.1 hl]
    nlinarith [le_of_mul_le_mul_right h1 hpos]
  · rw [← hzero]
    nlinarith

/-- **For losses convex in $w$, $\lambda > 0$ and a sample $S$ of $m \ge 1$ examples, the objective
$F_S(w) = L_S(w) + \lambda \lVert w \rVert^2$, with $L_S$ the empirical risk on $S$, has at most one
minimizer.**

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014, Corollary 13.6, in substance. -/
theorem eq_of_isMinOn_regularized {m : ℕ} [NeZero m] {ℓ : W → 𝒵 → ℝ}
    (hconv : ∀ z, ConvexOn ℝ Set.univ fun w ↦ ℓ w z) {lam : ℝ} (hlam : 0 < lam)
    {S : Fin m → 𝒵} {u v : W}
    (hu : IsMinOn (fun w ↦ empiricalRisk ℓ S w + lam * ‖w‖ ^ 2) Set.univ u)
    (hv : IsMinOn (fun w ↦ empiricalRisk ℓ S w + lam * ‖w‖ ^ 2) Set.univ v) : u = v := by
  have h := mul_norm_sub_sq_le_of_isMinOn_add_sq (convexOn_empiricalRisk hconv S) hu v
  have h' := hv (Set.mem_univ u)
  simp only [Set.mem_ofPred_eq] at h'
  have hsq : ‖v - u‖ ^ 2 ≤ 0 := by nlinarith
  have : ‖v - u‖ = 0 := by nlinarith [norm_nonneg (v - u)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
-- replacing one example changes the empirical risk by the difference of two losses over `m`
private theorem empiricalRisk_sub_empiricalRisk_update {m : ℕ} [NeZero m] (ℓ : W → 𝒵 → ℝ)
    (S : Fin m → 𝒵) (i : Fin m) (z' : 𝒵) (w : W) :
    empiricalRisk ℓ S w - empiricalRisk ℓ (Function.update S i z') w =
      (ℓ w (S i) - ℓ w z') / m := by
  simp only [empiricalRisk]
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp only [Function.update_self]
    ring
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

/-- **For a real inner product space $W$ of hypotheses, losses $\ell(w, z)$ convex and
$\rho$-Lipschitz in $w$ for every example $z$, $\rho \ge 0$, $\lambda > 0$, a sample $S$ of
$m \ge 1$ examples and the sample $S^{(i)}$ with its example $i$ replaced: the minimizers $u$ of
$F_S$ and $v$ of $F_{S^{(i)}}$, with $F_S(w) = L_S(w) + \lambda \lVert w \rVert^2$ and $L_S$ the
empirical risk on $S$, satisfy $\lVert v - u \rVert \le 2\rho / (\lambda m)$.**

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014, Corollary 13.6 and its proof, in substance. -/
theorem norm_sub_le_of_isMinOn_update {m : ℕ} [NeZero m] {ℓ : W → 𝒵 → ℝ}
    (hconv : ∀ z, ConvexOn ℝ Set.univ fun w ↦ ℓ w z) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlip : ∀ z w w', |ℓ w z - ℓ w' z| ≤ ρ * ‖w - w'‖) {lam : ℝ} (hlam : 0 < lam)
    {S : Fin m → 𝒵} {i : Fin m} {z' : 𝒵} {u v : W}
    (hu : IsMinOn (fun w ↦ empiricalRisk ℓ S w + lam * ‖w‖ ^ 2) Set.univ u)
    (hv : IsMinOn (fun w ↦ empiricalRisk ℓ (Function.update S i z') w + lam * ‖w‖ ^ 2)
      Set.univ v) :
    ‖v - u‖ ≤ 2 * ρ / (lam * m) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))
  have h := mul_norm_sub_sq_le_of_isMinOn_add_sq (convexOn_empiricalRisk hconv S) hu v
  have h' := hv (Set.mem_univ u)
  simp only [Set.mem_ofPred_eq] at h'
  have e1 := empiricalRisk_sub_empiricalRisk_update ℓ S i z' v
  have e2 := empiricalRisk_sub_empiricalRisk_update ℓ S i z' u
  have l1 := abs_le.1 (hlip (S i) v u)
  have l2 := abs_le.1 (hlip z' u v)
  rw [norm_sub_rev u v] at l2
  -- `lam ‖v - u‖² ≤ 2ρ ‖v - u‖ / m`
  have hkey : lam * ‖v - u‖ ^ 2 * m ≤ 2 * ρ * ‖v - u‖ := by
    have : lam * ‖v - u‖ ^ 2 ≤ ((ℓ v (S i) - ℓ v z') - (ℓ u (S i) - ℓ u z')) / m := by
      rw [sub_div, ← e1, ← e2]
      linarith
    rw [le_div_iff₀ hm] at this
    linarith
  rw [le_div_iff₀ (by positivity)]
  rcases (norm_nonneg (v - u)).lt_or_eq with hpos | hzero
  · have h1 : (lam * ‖v - u‖ * m) * ‖v - u‖ ≤ (2 * ρ) * ‖v - u‖ := by nlinarith
    nlinarith [le_of_mul_le_mul_right h1 hpos]
  · rw [← hzero]
    nlinarith

/-- **For a real inner product space $W$ of hypotheses, losses $\ell(w, z)$ convex and
$\rho$-Lipschitz in $w$ for every example $z$, $\rho \ge 0$, $\lambda > 0$, a sample $S$ of
$m \ge 1$ examples $z_1, \dots, z_m$ and the sample $S^{(i)}$ with its example $z_i$ replaced: the
minimizers $u$ of $F_S$ and $v$ of $F_{S^{(i)}}$, with $F_S(w) = L_S(w) + \lambda \lVert w \rVert^2$
and $L_S$ the empirical risk on $S$, satisfy
$\ell(v, z_i) - \ell(u, z_i) \le 2\rho^2 / (\lambda m)$.**

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014, Corollary 13.6 and its proof, in substance. -/
theorem loss_sub_le_of_isMinOn_update {m : ℕ} [NeZero m] {ℓ : W → 𝒵 → ℝ}
    (hconv : ∀ z, ConvexOn ℝ Set.univ fun w ↦ ℓ w z) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlip : ∀ z w w', |ℓ w z - ℓ w' z| ≤ ρ * ‖w - w'‖) {lam : ℝ} (hlam : 0 < lam)
    {S : Fin m → 𝒵} {i : Fin m} {z' : 𝒵} {u v : W}
    (hu : IsMinOn (fun w ↦ empiricalRisk ℓ S w + lam * ‖w‖ ^ 2) Set.univ u)
    (hv : IsMinOn (fun w ↦ empiricalRisk ℓ (Function.update S i z') w + lam * ‖w‖ ^ 2)
      Set.univ v) :
    ℓ v (S i) - ℓ u (S i) ≤ 2 * ρ ^ 2 / (lam * m) := by
  have h := norm_sub_le_of_isMinOn_update hconv hρ hlip hlam hu hv
  have l := (abs_le.1 (hlip (S i) v u)).2
  calc ℓ v (S i) - ℓ u (S i) ≤ ρ * ‖v - u‖ := l
    _ ≤ ρ * (2 * ρ / (lam * m)) := mul_le_mul_of_nonneg_left h hρ
    _ = 2 * ρ ^ 2 / (lam * m) := by ring

/-- **Stability of regularized loss minimization. For a real inner product space $W$ of hypotheses,
losses $\ell(w, z)$ convex and $\rho$-Lipschitz in $w$ for every example $z$, $\rho \ge 0$,
$\lambda > 0$, $m \ge 1$ and an algorithm $A$ that returns on every sample $S$ a minimizer of
$F_S(w) = L_S(w) + \lambda \lVert w \rVert^2$, with $L_S$ the empirical risk on $S$: $A$ is
on-average replace-one stable with rate $2\rho^2 / (\lambda m)$.**

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014, Corollary 13.6, in substance. -/
theorem isOnAverageReplaceOneStable_regularized [MeasurableSpace 𝒵] {m : ℕ} [NeZero m]
    {ℓ : W → 𝒵 → ℝ} (hconv : ∀ z, ConvexOn ℝ Set.univ fun w ↦ ℓ w z) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlip : ∀ z w w', |ℓ w z - ℓ w' z| ≤ ρ * ‖w - w'‖) {lam : ℝ} (hlam : 0 < lam)
    {A : (Fin m → 𝒵) → W}
    (hA : ∀ S, IsMinOn (fun w ↦ empiricalRisk ℓ S w + lam * ‖w‖ ^ 2) Set.univ (A S)) :
    IsOnAverageReplaceOneStable ℓ (fun S (_ : Unit) ↦ A S) (Measure.dirac ())
      (2 * ρ ^ 2 / (lam * m)) := by
  intro ν _
  dsimp only
  intro hrep horig
  refine (integral_mono (hrep.sub horig) (integrable_const (2 * ρ ^ 2 / (lam * m)))
    fun x ↦ ?_).trans (by simp)
  exact loss_sub_le_of_isMinOn_update hconv hρ hlip hlam (hA x.1) (hA _)

end CSLibExt.MachineLearning.GeneralizationBounds
