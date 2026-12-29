/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Clock
public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Moments

/-!
# Generator expansion at converging densities

Express each of the six terms of the accelerated two-type generator in coordinates divided by
the carrying capacity. Counts equal to zero need separate treatment because subtraction in the
jump destinations is truncated. Suppose the two sequences of finite offspring measures satisfy
`OffspringScaling` with common competition parameter. As capacity tends to infinity, the
generator on a bounded test, minus the fast drift times the capacity, tends to the slow
generator along any sequence of densities converging to a point of twice continuous
differentiability of the test.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

/-- The two population counts divided by the carrying capacity, with zero densities at `K = 0`. -/
def densities (K : ℕ) (x : ℕ × ℕ) : ℝ × ℝ := ((x.1 : ℝ) / K, (x.2 : ℝ) / K)

variable {μp μm : Measure ℕ} [IsFiniteMeasure μp] [IsFiniteMeasure μm]
  {f : ℝ × ℝ → ℝ} {B : ℝ}

private lemma scaled_generator (μp μm : Measure ℕ) [IsFiniteMeasure μp]
    [IsFiniteMeasure μm] (m θp θm : ℝ≥0) {K : ℕ} (hK : 0 < K)
    (hf : ∀ z, |f z| ≤ B) (x : ℕ × ℕ) :
    let y := densities K x
    let delta := fun (v : ℝ × ℝ) (h : ℝ) => f (y + (h / K) • v) - f y
    jumpGenerator (rateMeasure μp μm m θp θm K) K (f ∘ densities K) x =
      y.1 * ((K : ℝ) ^ 2 * (∫ i, delta (1, 0) ((i : ℝ) - 1) ∂μp) +
        (K : ℝ) ^ 2 * (y.1 + y.2) * m * delta (1, 0) (-1) +
        (K : ℝ) * θp * delta (-1, 1) 1) +
      y.2 * ((K : ℝ) ^ 2 * (∫ i, delta (0, 1) ((i : ℝ) - 1) ∂μm) +
        (K : ℝ) ^ 2 * (y.1 + y.2) * m * delta (0, 1) (-1) +
        (K : ℝ) * θm * delta (1, -1) 1) := by
  obtain ⟨a, b⟩ := x
  have hh : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  intro y delta
  rw [jumpGenerator_rateMeasure μp μm m θp θm K
    (f := f ∘ densities K) (B := B) (fun z => by rw [Real.norm_eq_abs]; exact hf _)]
  have hp : (a : ℝ) * (∫ i, f (densities K (a - 1 + i, b)) - f y ∂μp) =
      (a : ℝ) * ∫ i, delta (1, 0) ((i : ℝ) - 1) ∂μp := by
    by_cases ha : a = 0
    · simp [ha]
    congr 1
    refine integral_congr_ae (.of_forall fun i => ?_)
    dsimp only [delta, y]
    congr 2
    ext <;> simp [densities, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr ha)]; ring
  have hn : (b : ℝ) * (∫ i, f (densities K (a, b - 1 + i)) - f y ∂μm) =
      (b : ℝ) * ∫ i, delta (0, 1) ((i : ℝ) - 1) ∂μm := by
    by_cases hb : b = 0
    · simp [hb]
    congr 1
    refine integral_congr_ae (.of_forall fun i => ?_)
    dsimp only [delta, y]
    congr 2
    ext <;> simp [densities, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hb)]; ring
  have hp' (q : ℕ) (w : ℝ) :
      (a : ℝ) * w * (f (densities K (a - 1, b + q)) - f y) =
        (a : ℝ) * w * delta (-1, q) 1 := by
    by_cases ha : a = 0
    · simp [ha]
    dsimp only [delta, y]
    congr 3
    ext <;> simp [densities, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr ha)] <;> ring
  have hn' (q : ℕ) (w : ℝ) :
      (b : ℝ) * w * (f (densities K (a + q, b - 1)) - f y) =
        (b : ℝ) * w * delta (q, -1) 1 := by
    by_cases hb : b = 0
    · simp [hb]
    dsimp only [delta, y]
    congr 3
    ext <;> simp [densities, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hb)] <;> ring
  have hp0 := hp' 0 (((a : ℝ) + b) * m / K)
  have hn0 := hn' 0 (((a : ℝ) + b) * m / K)
  have hp1 := hp' 1 (θp / (K : ℝ))
  have hn1 := hn' 1 (θm / (K : ℝ))
  have he (d : ℝ × ℝ) : delta (-d) 1 = delta d (-1) := by simp [delta, neg_div]
  have he1 : delta (-1, 0) 1 = delta (1, 0) (-1) := by simpa using he (1, 0)
  have he2 : delta (0, -1) 1 = delta (0, 1) (-1) := by simpa using he (0, 1)
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, he1, he2] at hp0 hn0 hp1 hn1
  simp only [Function.comp_apply, ← mul_div_assoc, ← mul_assoc] at hp0 hn0 hp1 hn1 ⊢
  rw [hp, hn, hp0, hn0, hp1, hn1]
  dsimp only [y, densities]
  field_simp
  ring

private def contribution (μ : Measure ℕ) (m θ K : ℝ) (f : ℝ × ℝ → ℝ)
    (v d x : ℝ × ℝ) : ℝ :=
  K * (offspringMean μ - m) * lineDeriv ℝ f x v + offspringCorrection μ K f v x +
    m * (x.1 + x.2) * quadraticCoeff f v x (-1 / K) +
    θ * (lineDeriv ℝ f x d + quadraticCoeff f d x (1 / K) / K)

private lemma subtract_fast (μp μm : Measure ℕ) [IsFiniteMeasure μp]
    [IsFiniteMeasure μm] (m θp θm : ℝ≥0) {K : ℕ} (hK : 0 < K)
    (hf : ∀ z, |f z| ≤ B) (x : ℕ × ℕ) :
    let y := densities K x
    jumpGenerator (rateMeasure μp μm m θp θm K) K (f ∘ densities K) x -
        K * fastDrift m f y =
      y.1 * contribution μp m θp K f (1, 0) (-1, 1) y +
      y.2 * contribution μm m θm K f (0, 1) (1, -1) y := by
  intro y
  have hh : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  rw [scaled_generator μp μm m θp θm hK hf x]
  dsimp only [contribution, offspringCorrection, fastDrift, y]
  rw [jump_expansion f (1, 0) _ (-1 / K), jump_expansion f (0, 1) _ (-1 / K),
    jump_expansion f (-1, 1) _ (1 / K), jump_expansion f (1, -1) _ (1 / K)]
  field_simp
  ring

variable {k : ℕ → ℕ} {y : ℕ → ℝ × ℝ} {x : ℝ × ℝ}

private lemma tendsto_contribution {μ : ℕ → Measure ℕ} [∀ K, IsFiniteMeasure (μ K)]
    {m s v : ℝ} (hμ : OffspringScaling μ m s v) (θ : ℝ) (hk : Tendsto k atTop atTop)
    (hy : Tendsto y atTop (𝓝 x)) (hb : ∀ z, |f z| ≤ B) (hf : ContDiffAt ℝ 2 f x)
    (e d : ℝ × ℝ) :
    Tendsto (fun n => contribution (μ (k n)) m θ (k n) f e d (y n)) atTop
      (𝓝 (s * lineDeriv ℝ f x e +
        v * (lineDeriv ℝ (fun z => lineDeriv ℝ f z e) x e / 2) +
        m * (x.1 + x.2) * (lineDeriv ℝ (fun z => lineDeriv ℝ f z e) x e / 2) +
        θ * lineDeriv ℝ f x d)) := by
  have hK := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hk
  have hq (a : ℝ) (u : ℝ × ℝ) := (tendsto_quadraticCoeff hf u).comp
    (hy.prodMk_nhds ((tendsto_const_nhds (x := a)).div_atTop hK))
  have hd (u : ℝ × ℝ) := (smooth_first hf u).continuousAt.tendsto.comp hy
  have hm := ((hμ.mean.comp hk).mul (hd e)).add (hμ.tendsto_correction hk hy hb hf e)
  have hc := ((hy.fst_nhds.add hy.snd_nhds).const_mul m).mul (hq (-1) e)
  have ht := ((hd d).add ((hq 1 d).div_atTop hK)).const_mul θ
  rw [add_zero] at ht
  exact (hm.add hc).add ht

/-- For finite offspring measures satisfying both scaling hypotheses, along capacities going
to infinity and count pairs with densities converging to `x`, the accelerated generator of a
bounded density test that is C² at `x`, minus the capacity times its fast drift at the current
densities, converges to its slow generator at `x`. -/
lemma tendsto_reducedGenerator {μp μm : ℕ → Measure ℕ}
    [∀ K, IsFiniteMeasure (μp K)] [∀ K, IsFiniteMeasure (μm K)]
    {m : ℝ≥0} {sp sm vp vm : ℝ} (hp : OffspringScaling μp m sp vp)
    (hn : OffspringScaling μm m sm vm) (θp θm : ℝ≥0) (hk : Tendsto k atTop atTop)
    {a : ℕ → ℕ × ℕ} (hy : Tendsto (fun n => densities (k n) (a n)) atTop (𝓝 x))
    (hb : ∀ z, |f z| ≤ B) (hf : ContDiffAt ℝ 2 f x) :
    Tendsto (fun n =>
      jumpGenerator (rateMeasure (μp (k n)) (μm (k n)) m θp θm (k n)) (k n)
        (f ∘ densities (k n)) (a n) - k n * fastDrift m f (densities (k n) (a n))) atTop
      (𝓝 (slowGenerator m sp sm vp vm θp θm f x)) := by
  have h := (hy.fst_nhds.mul (tendsto_contribution hp θp hk hy hb hf (1, 0) (-1, 1))).add
    (hy.snd_nhds.mul (tendsto_contribution hn θm hk hy hb hf (0, 1) (1, -1)))
  refine Tendsto.congr' (f₁ := fun n =>
    (densities (k n) (a n)).1 * contribution (μp (k n)) m θp (k n) f (1, 0) (-1, 1)
      (densities (k n) (a n)) +
    (densities (k n) (a n)).2 * contribution (μm (k n)) m θm (k n) f (0, 1) (1, -1)
      (densities (k n) (a n))) ?_ ?_
  · filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hK
    exact (subtract_fast (μp (k n)) (μm (k n)) m θp θm hK hb (a n)).symm
  · convert h using 2
    have hd := hf.differentiableAt (by norm_num)
    rw [slowGenerator, show ((-1, 1) : ℝ × ℝ) = (0, 1) - (1, 0) by ext <;> simp,
      show ((1, -1) : ℝ × ℝ) = (1, 0) - (0, 1) by ext <;> simp]
    simp only [hd.lineDeriv_eq_fderiv, map_sub]
    ring

end

end MathlibExt.Probability.LogisticBranching
