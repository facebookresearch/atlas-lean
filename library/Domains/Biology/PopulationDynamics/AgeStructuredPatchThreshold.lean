/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SpectralRadiusSummableReal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import MathlibExt.Analysis.FixedPoint.StrictlySubhomogeneous
import MathlibExt.Analysis.ODE.CooperativeComparison
import MathlibExt.LinearAlgebra.Matrix.PositivePerron
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Thresholds for finite-age patch renewal equations

The linear age transport maps a newborn distribution to the distribution of survivors at age
`a`. Weighting its rows by fertility and integrating over ages gives the next-generation matrix.
After a maximal lifespan, no individual present initially contributes to the density. Iterating
the resulting renewal inequality for successive intervals of one lifespan controls newborns by
powers of the next-generation matrix. Integrating the same density estimate without the fertility
factor then controls total mass, rather than only births.

Sources: Kozlov, Radosavljevic, Tkachev and Wennergren, doi:10.1007/s00285-021-01701-3,
§§2.1–2.2, 5.2–5.3; arXiv:1608.04492v1, §3, equations (4)–(7).
-/

@[expose] public section

noncomputable section

namespace AgeStructuredPatch

open MeasureTheory Set Filter Matrix
open scoped Matrix Topology BigOperators ENNReal NNReal

/-- The next-generation entry `ij` is the age integral of fertility on patch `i` times the
linear transport from a newborn on patch `j` to age `a` on patch `i`.
Hypotheses: `B` is the integration cutoff; age integrals are Lebesgue integrals on `(0,B)`.
Hypotheses: `m a i` is age-specific fertility, and `Y a i j` is the linear transport entry.
Sources: doi:10.1007/s00285-021-01701-3, §2.2, next generation operator; §5.3. -/
def nextGeneration {ι : Type*} (B : ℝ) (m : ℝ → ι → ℝ) (Y : ℝ → Matrix ι ι ℝ) :
    Matrix ι ι ℝ := fun i j => ∫ a in Ioo 0 B, m a i * Y a i j

private lemma integrate_linear_bound {ι : Type*} [Fintype ι] {B : ℝ}
    {m : ℝ → ι → ℝ} {Y : ℝ → Matrix ι ι ℝ} {v : ι → ℝ} {n : ℝ → ι → ℝ}
    (hm : ∀ a ∈ Ioo 0 B, ∀ i, 0 ≤ m a i) (hn : ∀ a ∈ Ioo 0 B, 0 ≤ n a)
    (hi : ∀ i j, IntegrableOn (fun a => m a i * Y a i j) (Ioo 0 B))
    (h : ∀ a ∈ Ioo 0 B, n a ≤ (Y a).mulVec v) (i : ι)
    (hms : AEStronglyMeasurable (fun a => m a i * n a i) (volume.restrict (Ioo 0 B))) :
    IntegrableOn (fun a => m a i * n a i) (Ioo 0 B) ∧
      (∫ a in Ioo 0 B, m a i * n a i) ≤ (nextGeneration B m Y).mulVec v i := by
  classical
  let g (j : ι) (a : ℝ) := m a i * Y a i j * v j
  have hg (j : ι) : IntegrableOn (g j) (Ioo 0 B) := (hi i j).mul_const _
  have hsum := integrable_finsetSum Finset.univ (fun j _ => hg j)
  have hle (a : ℝ) (ha : a ∈ Ioo 0 B) : m a i * n a i ≤ ∑ j, g j a := by
    simpa [mulVec, dotProduct, Finset.mul_sum, g, mul_assoc] using
      mul_le_mul_of_nonneg_left (h a ha i) (hm a ha i)
  have hint : IntegrableOn (fun a => m a i * n a i) (Ioo 0 B) := by
    apply hsum.mono' hms
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with a ha
    rw [Real.norm_of_nonneg (mul_nonneg (hm a ha i) (hn a ha i))]
    exact hle a ha
  refine ⟨hint, ?_⟩
  calc (∫ a in Ioo 0 B, m a i * n a i) ≤ ∫ a in Ioo 0 B, ∑ j, g j a :=
         setIntegral_mono_on hint hsum measurableSet_Ioo hle
       _ = _ := by
         rw [integral_finsetSum _ (fun j _ => hg j)]
         simp only [g, integral_mul_const, nextGeneration, mulVec, dotProduct]

private lemma transport_mono {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {x y : ι → ℝ} (hxy : x ≤ y) : A.mulVec x ≤ A.mulVec y := by
  intro i
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hA i j)

/-- Subcritical renewal on a finite age window forces both births and total population on every
patch to tend to zero. The condition is on the spectral radius of the complexified actual
next-generation matrix, not on a norm or the row sums. From time `B` onward, the density and
its fertility-weighted age slice are both integrable. Irreducibility is not needed.
Hypotheses: `ι` is finite, and `B > 0` is the maximal lifespan.
Hypotheses: fertility `m` and the linear newborn-to-age transport `Y` are entrywise nonnegative.
Hypotheses: `Yᵢⱼ` and `mᵢ Yᵢⱼ` are age-integrable on `(0,B)`.
Hypotheses: the density `n(a,t)` is nonnegative for `0 < a < B`, `t ≥ 0`.
Hypotheses: fertility and every nonnegative-time density slice are a.e. strongly measurable
 in age on `(0,B)`, coordinatewise.
Hypotheses: births `ρ(t)` are obtained by integrating `m(a) n(a,t)` at each nonnegative time,
 and are bounded above uniformly in time on each patch.
Hypotheses: for `t ≥ B` each age density is bounded above by `Y(a) ρ(t - a)`; this is the
 linear characteristic comparison, not an assumption that newborns or mass converge to zero.
Hypotheses: the spectral radius of the next-generation matrix is less than one.
Sources: doi:10.1007/s00285-021-01701-3, §2.2, Theorem B; finite-window matrix-power proof
 of the characteristic comparison implication derived here. -/
theorem finite_lifespan_extinction {ι : Type*} [Fintype ι]
    {B : ℝ} (hB : 0 < B) (m : ℝ → ι → ℝ) (Y : ℝ → Matrix ι ι ℝ)
    (hm : ∀ a ∈ Ioo 0 B, ∀ i, 0 ≤ m a i) (hY : ∀ a ∈ Ioo 0 B, ∀ i j, 0 ≤ Y a i j)
    (hYi : ∀ i j, IntegrableOn (fun a => Y a i j) (Ioo 0 B))
    (hKi : ∀ i j, IntegrableOn (fun a => m a i * Y a i j) (Ioo 0 B))
    (n : ℝ → ℝ → ι → ℝ) (ρ : ℝ → ι → ℝ)
    (hn : ∀ t ≥ 0, ∀ a ∈ Ioo 0 B, 0 ≤ n a t)
    (hmmeas : ∀ i, AEStronglyMeasurable (fun a => m a i) (volume.restrict (Ioo 0 B)))
    (hnmeas : ∀ t ≥ 0, ∀ i,
      AEStronglyMeasurable (fun a => n a t i) (volume.restrict (Ioo 0 B)))
    (hrenew : ∀ t ≥ 0, ∀ i, ρ t i = ∫ a in Ioo 0 B, m a i * n a t i)
    (hbound : ∃ C, ∀ t ≥ 0, ρ t ≤ C)
    (hchar : ∀ t ≥ B, ∀ a ∈ Ioo 0 B, n a t ≤ (Y a).mulVec (ρ (t - a)))
    (hR : spectralRadius ℂ ((nextGeneration B m Y).map Complex.ofReal) < 1) :
    ∀ i, (∀ t ≥ B, IntegrableOn (fun a => n a t i) (Ioo 0 B) ∧
        IntegrableOn (fun a => m a i * n a t i) (Ioo 0 B)) ∧
      Tendsto (fun t => ρ t i) atTop (𝓝 0) ∧
      Tendsto (fun t => ∫ a in Ioo 0 B, n a t i) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC⟩ := hbound
  let K := nextGeneration B m Y
  let v (k : ℕ) := (K ^ k).mulVec C
  have hdom {t : ℝ} (ht : B ≤ t) {w : ι → ℝ}
      (hw : ∀ a ∈ Ioo 0 B, ρ (t - a) ≤ w) (a : ℝ) (ha : a ∈ Ioo 0 B) :
      n a t ≤ (Y a).mulVec w := (hchar t ht a ha).trans (transport_mono (hY a ha) (hw a ha))
  have hbirth {t : ℝ} (ht : B ≤ t) {w : ι → ℝ}
      (hw : ∀ a ∈ Ioo 0 B, ρ (t - a) ≤ w) (i : ι) :=
    integrate_linear_bound hm (hn t (hB.le.trans ht)) hKi (hdom ht hw) i
      ((hmmeas i).mul (hnmeas t (hB.le.trans ht) i))
  have hmass {t : ℝ} (ht : B ≤ t) {w : ι → ℝ}
      (hw : ∀ a ∈ Ioo 0 B, ρ (t - a) ≤ w) (i : ι) :
      IntegrableOn (fun a => n a t i) (Ioo 0 B) ∧
        (∫ a in Ioo 0 B, n a t i) ≤ (nextGeneration B (fun _ _ => 1) Y).mulVec w i := by
    simpa only [one_mul] using integrate_linear_bound (m := fun _ _ => 1)
      (fun _ _ _ => zero_le_one) (hn t (hB.le.trans ht)) (by simpa only [one_mul] using hYi)
      (hdom ht hw) i (by simpa only [one_mul] using hnmeas t (hB.le.trans ht) i)
  have hstep (k : ℕ) : ∀ t ≥ (k : ℝ) * B, ρ t ≤ v k := by
    induction k with
    | zero => simpa [v] using hC
    | succ k ih =>
      intro t ht i
      have hkb := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hB.le
      have htB : B ≤ t := by push_cast at ht; linarith
      rw [hrenew _ (hB.le.trans htB)]
      have H := (hbirth htB (w := v k) (fun a ha => ih (t - a) (by
        have hb := ha.2; push_cast at ht; linarith)) i).2
      simpa only [v, mulVec_mulVec, ← pow_succ', K] using H
  have hv (i : ι) : Tendsto (fun k => v k i) atTop (𝓝 0) :=
    (summable_pow_mulVec_apply_of_spectralRadius_map_lt_one K hR C i).tendsto_atTop_zero
  have hnρ (t : ℝ) (ht : 0 ≤ t) (i : ι) : 0 ≤ ρ t i := by
    rw [hrenew t ht]; exact setIntegral_nonneg measurableSet_Ioo
      (fun a ha => mul_nonneg (hm a ha i) (hn t ht a ha i))
  intro i
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have hw (a : ℝ) (ha : a ∈ Ioo 0 B) : ρ (t - a) ≤ C :=
      hC _ (sub_nonneg.mpr (ha.2.le.trans ht))
    exact ⟨(hmass ht hw i).1, (hbirth ht hw i).1⟩
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := ((hv i).eventually (Iio_mem_nhds hε)).exists
    refine ⟨(k : ℝ) * B, fun t ht => ?_⟩
    have hnt := hnρ t ((mul_nonneg (Nat.cast_nonneg _) hB.le).trans ht) i
    rw [Real.dist_0_eq_abs, abs_of_nonneg hnt]
    exact (hstep k t ht i).trans_lt hk
  · let H := nextGeneration B (fun _ _ => 1) Y
    have hlim : Tendsto (fun k => H.mulVec (v k) i) atTop (𝓝 0) := by
      simpa only [mulVec, dotProduct, mul_zero, Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun j _ => (hv j).const_mul (H i j))
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
    refine ⟨(k : ℝ) * B + B, fun t ht => ?_⟩
    have htB : B ≤ t := by linarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hB.le]
    have hn' := hn t (hB.le.trans htB)
    have hnt := setIntegral_nonneg (μ := volume) measurableSet_Ioo (fun a ha => hn' a ha i)
    rw [Real.dist_0_eq_abs, abs_of_nonneg hnt]
    apply lt_of_le_of_lt _ hk
    exact (hmass htB (fun a ha => hstep k (t - a) (by linarith [ha.2])) i).2

/-- Newborns returned by a time-independent characteristic are the fertility-weighted age
integrals of that characteristic, evaluated with the given constant newborn vector `x`.
Hypotheses: `B` is the integration cutoff, `m` the fertility and `Φ(a,x)` the age response.
Sources: doi:10.1007/s00285-021-01701-3, §2.2, (10); arXiv:1608.04492v1, §3, (7). -/
def newbornReturn {ι : Type*} (B : ℝ) (m : ℝ → ι → ℝ) (Φ : ℝ → (ι → ℝ) → ι → ℝ)
    (x : ι → ℝ) (i : ι) : ℝ := ∫ a in Ioo 0 B, m a i * Φ a x i

private theorem perron_radius {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) :
    ∃ r : ℝ, ∃ w : ι → ℝ, 0 < r ∧ (∀ i, 0 < w i) ∧ A.mulVec w = r • w ∧
      spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r := by
  classical
  obtain ⟨r, w, hr, hw, he, -⟩ :=
    (MetaMathlibExt.Matrix.isIrreducible_of_pos hA).perron_frobenius
  refine ⟨r, w, hr, hw, he, le_antisymm ?_ ?_⟩
  · rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz => ?_
    have hb := (MetaMathlibExt.Matrix.pos_and_norm_le_of_mem_spectrum_of_pos hA hw he).2 z hz
    change (↑‖z‖₊ : ℝ≥0∞) ≤ ↑r.toNNReal
    apply ENNReal.coe_le_coe.mpr
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ hr.le, coe_nnNorm]
    exact hb
  · apply Matrix.le_spectralRadius_of_smul_le_mulVec (fun i j => (hA i j).le)
      (fun i => (hw i).le) _ hr.le he.ge
    intro h; obtain ⟨i⟩ := ‹Nonempty ι›
    simpa [h] using hw i

/-- For a positive finite-patch characteristic return map, zero is stationary, and a nonzero
nonnegative stationary newborn vector exists exactly above spectral radius one. In that case it
is unique and strictly positive on every patch. At equality there is no nonzero stationary vector.
Hypotheses: `ι` is a nonempty finite patch set; the age window is `(0,B)`.
Hypotheses: the matrix with entries `∫ mᵢ(a) Yᵢⱼ(a) da` is entrywise positive.
Hypotheses: the fertility-weighted return map `K(x)ᵢ = ∫ mᵢ(a) Φᵢ(a,x) da` sends zero to zero
 and nonzero nonnegative inputs to vectors with all coordinates positive.
Hypotheses: `K` is monotone and has a uniform coordinatewise upper bound on nonnegative vectors.
Hypotheses: for any strictly positive `x`, each `K(tx)ᵢ/t` decreases strictly for `t > 0`.
Hypotheses: as `t ↓ 0`, these ratios tend to `((∫ mY) x)ᵢ`.
Sources: doi:10.1007/s00285-021-01701-3, §§2.2 and 5.2–5.3; arXiv:1608.04492v1, §3, Theorem 1.
 This is the threshold after reduction to the stated characteristic-map properties. -/
theorem stationary_newborn_threshold {ι : Type*} [Fintype ι] [Nonempty ι]
    (B : ℝ) (m : ℝ → ι → ℝ) (Y : ℝ → Matrix ι ι ℝ) (Φ : ℝ → (ι → ℝ) → ι → ℝ)
    (hpos : ∀ i j, 0 < nextGeneration B m Y i j)
    (hzero : newbornReturn B m Φ 0 = 0)
    (hstrong : ∀ x, 0 ≤ x → x ≠ 0 → ∀ i, 0 < newbornReturn B m Φ x i)
    (hmono : MonotoneOn (newbornReturn B m Φ) (Ici 0))
    (hcap : ∃ U, ∀ x, 0 ≤ x → newbornReturn B m Φ x ≤ U)
    (hscale : ∀ x, (∀ i, 0 < x i) → ∀ i, StrictAntiOn
      (fun t : ℝ => newbornReturn B m Φ (t • x) i / t) (Ioi 0))
    (hlinear : ∀ x, (∀ i, 0 < x i) → ∀ i, Tendsto
      (fun t : ℝ => newbornReturn B m Φ (t • x) i / t) (𝓝[>] 0)
      (𝓝 ((nextGeneration B m Y).mulVec x i))) :
    newbornReturn B m Φ 0 = 0 ∧
    (spectralRadius ℂ ((nextGeneration B m Y).map Complex.ofReal) ≤ 1 →
      ∀ x, 0 ≤ x → newbornReturn B m Φ x = x → x = 0) ∧
    ((∃! x, 0 ≤ x ∧ x ≠ 0 ∧ newbornReturn B m Φ x = x) ↔
      1 < spectralRadius ℂ ((nextGeneration B m Y).map Complex.ofReal)) ∧
    (∀ x, 0 ≤ x → x ≠ 0 → newbornReturn B m Φ x = x → ∀ i, 0 < x i) := by
  obtain ⟨r, w, _, hw, he, hrad⟩ := perron_radius hpos
  have ht (i : ι) : Tendsto (fun t : ℝ => newbornReturn B m Φ (t • w) i / t) (𝓝[>] 0)
      (𝓝 (r * w i)) := by
    simpa only [he, Pi.smul_apply, smul_eq_mul] using (hlinear w hw i)
  have h := StrictlySubhomogeneous.exists_pos_fixed_iff (newbornReturn B m Φ)
    hmono hcap hscale w hw r ht
  have pos_of_fix (x : ι → ℝ) (hx : 0 ≤ x) (hne : x ≠ 0) (hF : newbornReturn B m Φ x = x) :
      ∀ i, 0 < x i := hF ▸ hstrong x hx hne
  have hiff (x : ι → ℝ) : (0 ≤ x ∧ x ≠ 0 ∧ newbornReturn B m Φ x = x) ↔
      (∀ i, 0 < x i) ∧ newbornReturn B m Φ x = x := by
    refine ⟨fun ⟨hx, hn, hF⟩ => ⟨pos_of_fix x hx hn hF, hF⟩, fun ⟨hp, hf⟩ => ⟨?_, ?_, hf⟩⟩
    · exact fun i => (hp i).le
    · intro hh; obtain ⟨i⟩ := ‹Nonempty ι›; simpa [hh] using hp i
  have hrate : (1 : ℝ≥0∞) < ENNReal.ofReal r ↔ 1 < r := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one]
  rw [hrad]
  refine ⟨hzero, ?_, ?_, pos_of_fix⟩
  · intro hsub x hx hF
    by_contra hn
    exact (not_lt_of_ge hsub) (hrate.mpr (h.1.mp ⟨x, pos_of_fix x hx hn hF, hF⟩))
  · simpa only [hiff, hrate] using h.2

private def IsLinearAgeFlow {ι : Type*} [Fintype ι] (B : ℝ) (G Y : ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ, (∀ i, ContinuousOn (fun s => (Y s).mulVec v i) (Ico 0 B)) ∧
    ∀ s ∈ Ioo 0 B, ∀ i, HasDerivAt (fun d => (Y d).mulVec v i)
      ((G s).mulVec ((Y s).mulVec v) i) s

private lemma positive_transport {ι : Type*} [Fintype ι] [DecidableEq ι] {B C : ℝ}
    {G Y : ℝ → Matrix ι ι ℝ} (h0 : Y 0 = 1) (hY : IsLinearAgeFlow B G Y)
    (hG : ∀ a ∈ Ioo 0 B, ∀ i j, i ≠ j → 0 ≤ G a i j)
    (hC : ∀ a ∈ Ioo 0 B, ∀ i, ∑ j, G a i j ≤ C) :
    ∀ a ∈ Ioo 0 B, ∀ i j, 0 ≤ Y a i j := by
  intro a ha i j
  let v : ι → ℝ := Pi.single j 1
  have hv : 0 ≤ v := by intro k; simp [v, Pi.single_apply]; split <;> norm_num
  have h := CooperativeComparison.nonneg_of_mulVec_le_deriv (b := a) (C := C) G
    (fun t => (Y t).mulVec v) (fun t => (G t).mulVec ((Y t).mulVec v))
    (fun k => ((hY v).1 k).mono fun _ hx => ⟨hx.1, hx.2.trans_lt ha.2⟩)
    (fun s hs => (hY v).2 s ⟨hs.1, hs.2.trans_lt ha.2⟩) (by simpa [h0] using hv)
    (fun _ _ => le_rfl) (fun s hs => hG s ⟨hs.1, hs.2.trans_lt ha.2⟩)
    (fun s hs => hC s ⟨hs.1, hs.2.trans_lt ha.2⟩) a ⟨ha.1.le, le_rfl⟩ i
  simpa [v, Matrix.mulVec_single_one] using h

/-- For a nonnegative bounded-newborn solution of the finite-lifespan logistic patch model,
`R₀ < 1` forces both the newborn vector and the total population to vanish componentwise in the
limit. At every time `t ≥ B`, both age slices are integrable. Linear comparison follows from
the differential equations along characteristics.
Hypotheses: finitely many patches; terminal age `B > 0`; Lebesgue integration on `(0,B)`.
Hypotheses: `G = D - diag μ` has nonnegative off-diagonal entries and row sums bounded above by `C`.
Hypotheses: the quadratic mortality coefficients `cᵢ = μᵢ/Lᵢ` and fertility `mᵢ` are nonnegative.
Hypotheses: `Y(0) = I`; each `Y(a)v` is continuous on `[0,B)` and solves `y′ = G(a)y` on `(0,B)`.
Hypotheses: entries `Yᵢⱼ` and `mᵢ Yᵢⱼ` are integrable on `(0,B)`.
Hypotheses: `n(a,t)` is nonnegative and its newborn trace `ρ(t) = n(0,t)` is bounded above and
 equals the fertility integral at every `t ≥ 0`.
Hypotheses: fertility and every nonnegative-time density slice are a.e. strongly measurable
 in age on `(0,B)`, coordinatewise.
Hypotheses: along every newborn characteristic `u(s) = n(s,d+s)` with `d ≥ 0`, `u` is continuous
 on `[0,B)` and `uᵢ′ = (G(s)u)ᵢ - cᵢ(s)uᵢ²` on `(0,B)`.
Hypotheses: the complexified matrix with entries `∫ mᵢ Yᵢⱼ` has spectral radius less than one.
Sources: arXiv:1608.04492v1, §§2–3, (1)–(3), Theorem 3; doi:10.1007/s00285-021-01701-3,
 §§2.1–2.2, finite-lifespan time-independent logistic specialization of Theorem B. -/
theorem logistic_extinction {ι : Type*} [Fintype ι] {B C : ℝ} (hB : 0 < B)
    (G Y : ℝ → Matrix ι ι ℝ) (m c : ℝ → ι → ℝ)
    (hG : ∀ a ∈ Ioo 0 B, ∀ i j, i ≠ j → 0 ≤ G a i j)
    (hC : ∀ a ∈ Ioo 0 B, ∀ i, ∑ j, G a i j ≤ C)
    (hc : ∀ a ∈ Ioo 0 B, 0 ≤ c a) (hm : ∀ a ∈ Ioo 0 B, 0 ≤ m a)
    (hY0 : ∀ v : ι → ℝ, (Y 0).mulVec v = v)
    (hY : ∀ v : ι → ℝ, (∀ i, ContinuousOn (fun a => (Y a).mulVec v i) (Ico 0 B)) ∧
      ∀ a ∈ Ioo 0 B, ∀ i, HasDerivAt (fun s => (Y s).mulVec v i)
        ((G a).mulVec ((Y a).mulVec v) i) a)
    (hiY : ∀ i j, IntegrableOn (fun a => Y a i j) (Ioo 0 B))
    (hiK : ∀ i j, IntegrableOn (fun a => m a i * Y a i j) (Ioo 0 B))
    (n : ℝ → ℝ → ι → ℝ) (ρ : ℝ → ι → ℝ)
    (hn : ∀ t ≥ 0, ∀ a ∈ Ioo 0 B, 0 ≤ n a t)
    (hmmeas : ∀ i, AEStronglyMeasurable (fun a => m a i) (volume.restrict (Ioo 0 B)))
    (hnmeas : ∀ t ≥ 0, ∀ i,
      AEStronglyMeasurable (fun a => n a t i) (volume.restrict (Ioo 0 B)))
    (hn0 : ∀ t ≥ 0, n 0 t = ρ t) (hrenew : ∀ t ≥ 0, ∀ i, ρ t i = ∫ a in Ioo 0 B, m a i * n a t i)
    (hbound : ∃ M, ∀ t ≥ 0, ρ t ≤ M)
    (hODE : ∀ d ≥ 0, (∀ i, ContinuousOn (fun s => n s (d + s) i) (Ico 0 B)) ∧
      ∀ s ∈ Ioo 0 B, ∀ i, HasDerivAt (fun z => n z (d + z) i)
        ((G s).mulVec (n s (d + s)) i - c s i * (n s (d + s) i) ^ 2) s)
    (hR : spectralRadius ℂ ((nextGeneration B m Y).map Complex.ofReal) < 1) :
    ∀ i, (∀ t ≥ B, IntegrableOn (fun a => n a t i) (Ioo 0 B) ∧
        IntegrableOn (fun a => m a i * n a t i) (Ioo 0 B)) ∧
      Tendsto (fun t => ρ t i) atTop (𝓝 0) ∧
      Tendsto (fun t => ∫ a in Ioo 0 B, n a t i) atTop (𝓝 0) := by
  classical
  have hident : Y 0 = 1 := by
    ext i j; have h := congrFun (hY0 (Pi.single j 1)) i
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using h
  apply finite_lifespan_extinction hB m Y hm (positive_transport hident hY hG hC)
    hiY hiK n ρ hn hmmeas hnmeas hrenew hbound _ hR
  intro t ht a ha
  let d := t - a
  have hd : 0 ≤ d := sub_nonneg.mpr (ha.2.le.trans ht)
  let u (s : ℝ) := n s (d + s)
  let y (s : ℝ) := (Y s).mulVec (ρ d)
  let du (s : ℝ) (i : ι) := (G s).mulVec (u s) i - c s i * (u s i)^2
  have hs : ∀ s ∈ Ioc 0 a, s ∈ Ioo 0 B := fun s h => ⟨h.1, h.2.trans_lt ha.2⟩
  have hh := CooperativeComparison.nonneg_of_mulVec_le_deriv (b := a) (C := C) G
    (fun s => y s - u s) (fun s => (G s).mulVec (y s) - du s)
    (fun i => (((hY (ρ d)).1 i).sub ((hODE d hd).1 i)).mono
      fun _ h => ⟨h.1, h.2.trans_lt ha.2⟩)
    (fun s h i => (((hY (ρ d)).2 s (hs s h) i).sub ((hODE d hd).2 s (hs s h) i)))
    (by simp [y, u, hY0, hn0 d hd]) (by
      intro s h i
      rw [Matrix.mulVec_sub]
      change (G s).mulVec (y s) i - (G s).mulVec (u s) i ≤
        (G s).mulVec (y s) i - ((G s).mulVec (u s) i - c s i * (u s i)^2)
      linarith [mul_nonneg (hc s (hs s h) i) (sq_nonneg (u s i))])
    (fun s h => hG s (hs s h)) (fun s h => hC s (hs s h)) a ⟨ha.1.le, le_rfl⟩
  have : u a ≤ y a := sub_nonneg.mp hh
  simpa only [u, y, d, sub_add_cancel] using this

end AgeStructuredPatch
