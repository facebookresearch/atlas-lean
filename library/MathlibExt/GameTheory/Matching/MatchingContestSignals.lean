/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.MatchingContest
public import MathlibExt.Probability.Distributions.BetaOrderStatistic
public import MathlibExt.Probability.Statistics.Nonparametric.RankFreeness
public import MathlibExt.Probability.Distributions.BinomialEventCount
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.TietzeExtension

/-!
# The separating equilibrium of the matching contest

In a matching contest (`matchingContest`), write `f_(i,m)` for the density of the `i`-th lowest
of `m` independent draws from the men's distribution `F` (`orderStatDensity`), `E Y_(i,n)` for
the expected `i`-th lowest of `n` draws from the women's distribution `G`
(`expectedOrderStat`), and `β` for the men's signalling function of Hoppe, Moldovanu and Sela
(`signal`). This file proves that `β` and the women's function `γ` are strictly increasing, that
`β(x) = x Q(x) - ∫_0^x Q`, where `Q(z)` is the expected partner attribute of a man who behaves as
type `z` (`expectedPartner`), and that with as many women as men the profile `(β, γ)` is a
symmetric strictly separating equilibrium.

## Main results

* `signal_strictMonoOn_and_eq_sub`: for `n ≥ 2`, `f_(i,m)` is the density of the `i`-th lowest
  of `m` draws, the expected order statistics are strictly increasing, `C(n - 1, i - 1)
  F(z)^(i - 1) (1 - F(z))^(n - i)` is the probability that `i - 1` of `n - 1` draws are below `z`,
  `β` and `γ` are strictly increasing, and `β(x) = x Q(x) - ∫_0^x Q` (and likewise for `γ`).
* `separatingEquilibrium`: for `n = k ≥ 2`, `β` and `γ` are strictly increasing and `(β, γ)` is
  a symmetric strictly separating equilibrium of the matching contest.

## Implementation notes

Order statistics are main's `orderStatistic`, through `Tuple.sort`. Their distribution
functions are main's binomial upper tails (`measureReal_orderStatistic_le`), whose derivative
(`hasDerivAt_binomTail`) gives the densities; ties have probability zero
(`ae_injective_of_nonatomic`), which makes the expected order statistics strictly increasing; and
the rank probabilities are main's binomial mass of a number of independent events
(`iIndepSet.measureReal_ncard_eq`). The integrand of `β` is `s` times
`∑_{i=1}^{n-1} f_(i,n-1)(s) (E Y_(i+1,n) - E Y_(i,n))`, positive inside the support, and it is
`s Q'(s)`, so integrating by parts gives the identity.

For the equilibrium, signals are almost surely distinct, and then the only assortative matching
pairs the man and the woman of equal signal rank (`Tuple.unique_monotone`). A man of type `x`
who signals `b` is therefore paired with the woman whose rank is the number of other men
signalling below `b`, a binomial count, so his interim payoff is `x Q(z) - β(z)` when
`b = β(z)`, and `x E Y_(n,n) - b` when `b` is above every equilibrium signal. The identity gives
`x Q(x) - β(x) - (x Q(z) - β(z)) = ∫_x^z (Q(z) - Q(s)) ds ≥ 0`, and the second payoff is at most
the limit of the first as `F(z)` tends to `1`. On the support, `β` is the primitive of a
continuous extension of its integrand (Tietze), which gives its derivative there.

## References

* H. C. Hoppe, B. Moldovanu and A. Sela, *The theory of assortative matching based on costly
  signals*, Review of Economic Studies 76 (2009), 253–281, Section 3.1 and Appendix B.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.MatchingContest

open MeasureTheory ProbabilityTheory Finset Filter Topology
open MathlibExt.Probability.Statistics.Measurement
open scoped ENNReal

/-! ### Definitions -/

/-- **Expected order statistic.** The expected $i$-th lowest of $m$ independent draws from $\mu$,
$\mathbb E X_{(i,m)}$, for $1 \le i \le m$: the integral of the $i$-th lowest coordinate against
the product of $m$ copies of $\mu$. It is $0$ for other $i$.

Source: as defined on the repository page `separating-equilibrium-of-the-matching-contest.md` in
the folder `assortative-matching-with-costly-signals/` of
`graph/roadmap/GameTheory/matching-markets/`, which credits [Heidrun C. Hoppe, Benny Moldovanu and
Aner Sela, *The theory of assortative matching based on costly signals*][hoppe2009theory]
(Proposition 1 and equation (1) (Section 3.1), and its proof (Appendix B)) (not read;
unverified). -/
noncomputable def expectedOrderStat (μ : Measure ℝ) (m i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ m then
    ∫ x, orderStatistic x (⟨i - 1, by omega⟩ : Fin m) ∂(Measure.pi fun _ : Fin m => μ)
  else 0

/-- **Density of an order statistic.** The density $f_{(i,m)}$ of the $i$-th lowest of $m$
independent draws from a distribution with distribution function $F$ and density $f$, written as
$f_{(i,m)}(x) = m \binom{m-1}{i-1} F(x)^{i-1} (1 - F(x))^{m-i} f(x)$ for $i \ge 1$, with
$f_{(0,m)} = 0$.

Source: as defined on the repository page `separating-equilibrium-of-the-matching-contest.md` in
the folder `assortative-matching-with-costly-signals/` of
`graph/roadmap/GameTheory/matching-markets/`, which credits [Heidrun C. Hoppe, Benny Moldovanu and
Aner Sela, *The theory of assortative matching based on costly signals*][hoppe2009theory]
(Proposition 1 and equation (1) (Section 3.1), and its proof (Appendix B)) (not read;
unverified). -/
noncomputable def orderStatDensity (F f : ℝ → ℝ) (m i : ℕ) (x : ℝ) : ℝ :=
  if i = 0 then 0 else
    m * ((m - 1).choose (i - 1) : ℝ) * F x ^ (i - 1) * (1 - F x) ^ (m - i) * f x

/-- **Signalling function.** For a side whose attributes have distribution function $F$ and
density $f$, facing $n$ agents of the other side whose expected order statistics are $e_i$, the
signalling function
$\beta(x) = \int_0^x s\, \Sigma(s)\, ds + \int_0^x s\, f_{(n-1,n-1)}(s)\, e_n\, ds$, where
$\Sigma(s) = \sum_{i=1}^{n-1} (f_{(i-1,n-1)}(s) - f_{(i,n-1)}(s))\, e_i$. With
$e_i = \mathbb E Y_{(i,n)}$ it is the men's function $\beta$, and with the roles of the sides
exchanged it is the women's function $\gamma$.

Source: as defined on the repository page `separating-equilibrium-of-the-matching-contest.md` in
the folder `assortative-matching-with-costly-signals/` of
`graph/roadmap/GameTheory/matching-markets/`, which credits [Heidrun C. Hoppe, Benny Moldovanu and
Aner Sela, *The theory of assortative matching based on costly signals*][hoppe2009theory]
(Proposition 1 and equation (1) (Section 3.1), and its proof (Appendix B)) (not read;
unverified). -/
noncomputable def signal (F f : ℝ → ℝ) (e : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..x, s * ∑ i ∈ Icc 1 (n - 1),
      (orderStatDensity F f (n - 1) (i - 1) s - orderStatDensity F f (n - 1) i s) * e i) +
    ∫ s in (0 : ℝ)..x, s * orderStatDensity F f (n - 1) (n - 1) s * e n

-- The probability `C(n - 1, i - 1) p^(i - 1) (1 - p)^(n - i)` that exactly `i - 1` of `n - 1`
-- competitors are lower, each with probability `p`.
noncomputable def rankProb (n i : ℕ) (p : ℝ) : ℝ :=
  ((n - 1).choose (i - 1) : ℝ) * p ^ (i - 1) * (1 - p) ^ (n - i)

-- The expected partner attribute `∑_{i=1}^n rankProb n i (F z) * e i` of an agent who behaves
-- as type `z` when the other side's expected order statistics are `e i`.
noncomputable def expectedPartner (F : ℝ → ℝ) (e : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Icc 1 n, rankProb n i (F z) * e i

/-! ### Order statistics -/

section OrderStatistics

variable {m : ℕ}

private theorem abs_orderStatistic_le (x : Fin m → ℝ) (i : Fin m) :
    |orderStatistic x i| ≤ ∑ j, |x j| :=
  single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ (Tuple.sort x i))

-- The coordinates of a product of copies of a probability measure are independent.
private theorem iIndepFun_coord (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    iIndepFun (fun (j : Fin m) (y : Fin m → ℝ) => y j) (Measure.pi fun _ => μ) :=
  iIndepFun_pi (X := fun _ => (id : ℝ → ℝ)) fun _ => aemeasurable_id

private theorem measureReal_coord (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : Fin m)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (Measure.pi fun _ : Fin m => μ).real {y | y j ∈ s} = μ.real s := by
  rw [measureReal_def, measureReal_def,
    ← (measurePreserving_eval (fun _ : Fin m => μ) j).measure_preimage hs.nullMeasurableSet]
  rfl

private theorem integrable_orderStatistic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x) μ) (i : Fin m) :
    Integrable (fun x : Fin m → ℝ => orderStatistic x i) (Measure.pi fun _ => μ) := by
  have hcoord : ∀ j : Fin m, Integrable (fun x : Fin m → ℝ => |x j|) (Measure.pi fun _ => μ) :=
    fun j => ((measurePreserving_eval (fun _ : Fin m => μ) j).integrable_comp
      hμ.abs.aestronglyMeasurable).2 hμ.abs
  refine Integrable.mono' (integrable_finsetSum univ fun j _ => hcoord j)
    (measurable_orderStatistic i).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_orderStatistic_le x i

end OrderStatistics

/-! ### One side's distribution -/

-- The properties of one side's attribute distribution that an admissible contest guarantees.
private structure Side (F : StieltjesFunction ℝ) (f : ℝ → ℝ) (τ : ℝ≥0∞) : Prop where
  dist : IsDistributionFunction F
  zero : F 0 = 0
  null : F.measure {x | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ}ᶜ = 0
  atom_zero : F.measure {0} = 0
  atom_top : ∀ t : ℝ, ENNReal.ofReal t = τ → F.measure {t} = 0
  cont : ContinuousOn f {x | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ}
  pos : ∀ x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < τ}, 0 < f x
  deriv : ∀ x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < τ}, HasDerivAt F (f x) x
  integrable : Integrable (fun x => x) F.measure

-- The open interval between two points of the support lies in the interior.
private theorem Ioo_subset_interior {τ : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a ∧ ENNReal.ofReal a ≤ τ)
    (hb : 0 ≤ b ∧ ENNReal.ofReal b ≤ τ) :
    Set.Ioo a b ⊆ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < τ} := fun _ hs =>
  ⟨ha.1.trans_lt hs.1, lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff (ha.1.trans_lt (hs.1.trans hs.2))).2 hs.2) hb.2⟩

-- The closed interval between two points of the support lies in the support.
private theorem uIcc_subset_support {τ : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a ∧ ENNReal.ofReal a ≤ τ)
    (hb : 0 ≤ b ∧ ENNReal.ofReal b ≤ τ) :
    Set.uIcc a b ⊆ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} := by
  intro s hs
  rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨ha.1.trans h1, (ENNReal.ofReal_le_ofReal h2).trans hb.2⟩
  · exact ⟨hb.1.trans h1, (ENNReal.ofReal_le_ofReal h2).trans ha.2⟩

namespace Side

variable {F : StieltjesFunction ℝ} {f : ℝ → ℝ} {τ : ℝ≥0∞}

-- The distribution has no atoms.
private theorem measure_singleton (h : Side F f τ) (x : ℝ) : F.measure {x} = 0 := by
  by_cases hx : 0 ≤ x ∧ ENNReal.ofReal x ≤ τ
  · rcases hx.1.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact h.atom_zero
    · rcases hx.2.lt_or_eq with hlt | heq
      · have hc : ContinuousAt F x := (h.deriv x ⟨hpos, hlt⟩).continuousAt
        rw [StieltjesFunction.measure_singleton,
          leftLim_eq_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds), sub_self,
          ENNReal.ofReal_zero]
      · exact h.atom_top x heq
  · exact measure_mono_null (Set.singleton_subset_iff.2 hx) h.null

private theorem continuous (h : Side F f τ) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [F.mono.continuousAt_iff_leftLim_eq_rightLim, F.rightLim_eq]
  have h1 := h.measure_singleton x
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at h1
  exact le_antisymm (F.mono.leftLim_le le_rfl) h1

private theorem isProbabilityMeasure (h : Side F f τ) : IsProbabilityMeasure F.measure :=
  F.isProbabilityMeasure h.dist.tendsto_atBot h.dist.tendsto_atTop

private theorem measureReal_Iic (h : Side F f τ) (x : ℝ) : F.measure.real (Set.Iic x) = F x := by
  rw [measureReal_def, F.measure_Iic h.dist.tendsto_atBot, sub_zero,
    ENNReal.toReal_ofReal (h.dist.nonneg x)]

private theorem measureReal_Iio (h : Side F f τ) (x : ℝ) : F.measure.real (Set.Iio x) = F x := by
  rw [measureReal_def, F.measure_Iio h.dist.tendsto_atBot,
    leftLim_eq_of_tendsto (h.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
    sub_zero, ENNReal.toReal_ofReal (h.dist.nonneg x)]

private theorem strictMonoOn_Icc (h : Side F f τ) {a b : ℝ} (ha : 0 ≤ a ∧ ENNReal.ofReal a ≤ τ)
    (hb : 0 ≤ b ∧ ENNReal.ofReal b ≤ τ) : StrictMonoOn F (Set.Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) h.continuous.continuousOn fun y hy => by
    rw [interior_Icc] at hy
    have hy' := Ioo_subset_interior ha hb hy
    rw [(h.deriv y hy').deriv]
    exact h.pos y hy'

private theorem pos_of_mem (h : Side F f τ) {x : ℝ} (hx : 0 < x ∧ ENNReal.ofReal x < τ) :
    0 < F x := by
  have h0 : (0 : ℝ) ≤ 0 ∧ ENNReal.ofReal 0 ≤ τ := ⟨le_rfl, by simp⟩
  have := h.strictMonoOn_Icc h0 ⟨hx.1.le, hx.2.le⟩ ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1
  rwa [h.zero] at this

private theorem lt_one_of_mem (h : Side F f τ) {x : ℝ} (hx : 0 < x ∧ ENNReal.ofReal x < τ) :
    F x < 1 := by
  obtain ⟨c, hxc, hcτ⟩ := exists_between hx.2
  have hc : c ≠ ⊤ := ne_top_of_lt hcτ
  have hyc : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc
  have hxy : x < c.toReal := by
    rw [← hyc] at hxc
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.1.le).1 hxc
  have hy : 0 ≤ c.toReal ∧ ENNReal.ofReal c.toReal ≤ τ :=
    ⟨(hx.1.trans hxy).le, by rw [hyc]; exact hcτ.le⟩
  calc F x < F c.toReal :=
        h.strictMonoOn_Icc ⟨hx.1.le, hx.2.le⟩ hy ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy
    _ ≤ 1 := h.dist.le_one _

private theorem continuousOn_orderStatDensity (h : Side F f τ) (m i : ℕ) :
    ContinuousOn (orderStatDensity F f m i) {x | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} := by
  have hF := h.continuous
  have hf := h.cont
  change ContinuousOn (fun x => orderStatDensity F f m i x) _
  by_cases hi : i = 0
  · simp only [orderStatDensity, hi, ↓reduceIte]
    exact continuousOn_const
  · simp only [orderStatDensity, hi, ↓reduceIte]
    exact (((continuousOn_const.mul (hF.continuousOn.pow _)).mul
      ((continuousOn_const.sub hF.continuousOn).pow _)).mul hf)

private theorem orderStatDensity_pos (h : Side F f τ) {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m)
    {x : ℝ} (hx : 0 < x ∧ ENNReal.ofReal x < τ) : 0 < orderStatDensity F f m i x := by
  have hF0 := h.pos_of_mem hx
  have hF1 : 0 < 1 - F x := by linarith [h.lt_one_of_mem hx]
  have hc : 0 < ((m - 1).choose (i - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [orderStatDensity, ite_eq_right (by omega)]
  exact mul_pos (mul_pos (mul_pos (mul_pos hm hc) (pow_pos hF0 _)) (pow_pos hF1 _)) (h.pos x hx)

-- The distribution function of the `(i + 1)`-th lowest of `m` draws is `binomTail m (i + 1) ∘ F`.
private theorem measureReal_orderStatistic_le' (h : Side F f τ) {m : ℕ} (i : Fin m) (t : ℝ) :
    (Measure.pi fun _ : Fin m => F.measure).real {y | orderStatistic y i ≤ t} =
      binomTail m ((i : ℕ) + 1) (F t) := by
  have := h.isProbabilityMeasure
  exact measureReal_orderStatistic_le (X := fun (j : Fin m) (y : Fin m → ℝ) => y j)
    (fun j => measurable_pi_apply j)
    (iIndepFun_coord _ m) (fun j => by
      rw [show {y : Fin m → ℝ | y j ≤ t} = {y | y j ∈ Set.Iic t} from rfl,
        measureReal_coord _ j measurableSet_Iic]
      exact h.measureReal_Iic t) i

-- `d/dz binomTail m k (F z) = f_(k,m)(z)` inside the support, for `k ≤ m + 1`.
private theorem hasDerivAt_binomTail_comp (h : Side F f τ) {m k : ℕ} (hk : k ≤ m + 1) {z : ℝ}
    (hz : 0 < z ∧ ENNReal.ofReal z < τ) :
    HasDerivAt (fun t => binomTail m k (F t)) (orderStatDensity F f m k z) z := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [binomTail_zero, orderStatDensity, ↓reduceIte]
    exact hasDerivAt_const z 1
  rcases (Nat.lt_or_ge k (m + 1)) with hkm | hkm
  · have hd := (hasDerivAt_binomTail (n := m) hk1 (by omega) (F z)).comp z (h.deriv z hz)
    refine hd.congr_deriv ?_
    rw [orderStatDensity, ite_eq_right (by omega)]
  · have hk' : k = m + 1 := le_antisymm hk hkm
    subst hk'
    have h0 : orderStatDensity F f m (m + 1) z = 0 := by
      rw [orderStatDensity, ite_eq_right (by omega)]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · simp [hm]
      · rw [Nat.choose_eq_zero_of_lt (by omega : m - 1 < m + 1 - 1)]
        simp
    rw [h0]
    simp only [binomTail_of_lt (Nat.lt_succ_self m)]
    exact hasDerivAt_const z 0

end Side

/-! ### Rank probabilities and the expected partner -/

private theorem rankProb_eq {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (p : ℝ) :
    rankProb n i p = binomTail (n - 1) (i - 1) p - binomTail (n - 1) i p := by
  rw [show binomTail (n - 1) i p = binomTail (n - 1) (i - 1 + 1) p by rw [Nat.sub_add_cancel hi],
    binomTail_eq_mass_add_of_le (show i - 1 ≤ n - 1 by omega) p, add_sub_cancel_right, rankProb,
    show n - 1 - (i - 1) = n - i by omega]

-- Summation by parts: with `a 0 = 0`,
-- `∑_{i=1}^{M+1} (a (i - 1) - a i) e i + a (M + 1) e (M + 2)
--   = ∑_{i=1}^{M+1} a i (e (i + 1) - e i)`.
private theorem sum_by_parts (a e : ℕ → ℝ) (ha : a 0 = 0) : ∀ M : ℕ,
    (∑ i ∈ Icc 1 (M + 1), (a (i - 1) - a i) * e i) + a (M + 1) * e (M + 2) =
      ∑ i ∈ Icc 1 (M + 1), a i * (e (i + 1) - e i)
  | 0 => by simp [ha]; ring
  | M + 1 => by
    have ih := sum_by_parts a e ha M
    rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1 + 1), sum_Icc_succ_top (by omega : 1 ≤ M + 1 + 1),
      show M + 1 + 1 - 1 = M + 1 by omega, show M + 1 + 2 = M + 1 + 1 + 1 by omega]
    linear_combination ih

-- The integrand bracket of `signal`: the marginal expected partner attribute at `s`.
private noncomputable def bracket (F f : ℝ → ℝ) (e : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (∑ i ∈ Icc 1 (n - 1),
      (orderStatDensity F f (n - 1) (i - 1) s - orderStatDensity F f (n - 1) i s) * e i) +
    orderStatDensity F f (n - 1) (n - 1) s * e n

private theorem bracket_eq_sum (F f : ℝ → ℝ) (e : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    bracket F f e n s = ∑ i ∈ Icc 1 (n - 1),
      orderStatDensity F f (n - 1) i s * (e (i + 1) - e i) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have := sum_by_parts (fun i => orderStatDensity F f (N + 1) i s) e
    (by simp [orderStatDensity]) N
  simpa only [bracket, show N + 2 - 1 = N + 1 by omega] using this

namespace Side

variable {F : StieltjesFunction ℝ} {f : ℝ → ℝ} {τ : ℝ≥0∞}

private theorem bracket_pos (h : Side F f τ) {e : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (he : ∀ i, 1 ≤ i → i < n → e i < e (i + 1)) {s : ℝ} (hs : 0 < s ∧ ENNReal.ofReal s < τ) :
    0 < bracket F f e n s := by
  rw [bracket_eq_sum F f e hn]
  refine sum_pos (fun i hi => ?_) ⟨1, by simp; omega⟩
  obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
  exact mul_pos (h.orderStatDensity_pos hi1 hi2 hs) (sub_pos.2 (he i hi1 (by omega)))

private theorem continuousOn_bracket (h : Side F f τ) (e : ℕ → ℝ) (n : ℕ) :
    ContinuousOn (bracket F f e n) {x | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} := by
  have hd := h.continuousOn_orderStatDensity
  refine (continuousOn_finsetSum _ fun i _ => ((hd _ _).sub (hd _ _)).mul continuousOn_const).add
    ((hd _ _).mul continuousOn_const)

private theorem signal_eq_integral (h : Side F f τ) (e : ℕ → ℝ) (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x ∧ ENNReal.ofReal x ≤ τ) :
    signal F f e n x = ∫ s in (0 : ℝ)..x, s * bracket F f e n s := by
  have h0 : (0 : ℝ) ≤ 0 ∧ ENNReal.ofReal 0 ≤ τ := ⟨le_rfl, by simp⟩
  have hsub := uIcc_subset_support h0 hx
  have hd := h.continuousOn_orderStatDensity
  have hc1 : ContinuousOn (fun s => s * ∑ i ∈ Icc 1 (n - 1),
      (orderStatDensity F f (n - 1) (i - 1) s - orderStatDensity F f (n - 1) i s) * e i)
      (Set.uIcc 0 x) :=
    (continuousOn_id.mul (continuousOn_finsetSum _ fun i _ =>
      ((hd _ _).sub (hd _ _)).mul continuousOn_const)).mono hsub
  have hc2 : ContinuousOn (fun s => s * orderStatDensity F f (n - 1) (n - 1) s * e n)
      (Set.uIcc 0 x) :=
    ((continuousOn_id.mul (hd _ _)).mul continuousOn_const).mono hsub
  rw [signal, ← intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]
  congr 1
  ext s
  simp only [bracket]
  ring

private theorem intervalIntegrable_integrand (h : Side F f τ) (e : ℕ → ℝ) (n : ℕ) {a b : ℝ}
    (ha : 0 ≤ a ∧ ENNReal.ofReal a ≤ τ) (hb : 0 ≤ b ∧ ENNReal.ofReal b ≤ τ) :
    IntervalIntegrable (fun s => s * bracket F f e n s) volume a b :=
  ((continuousOn_id.mul (h.continuousOn_bracket e n)).mono
    (uIcc_subset_support ha hb)).intervalIntegrable

private theorem signal_strictMonoOn (h : Side F f τ) {e : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (he : ∀ i, 1 ≤ i → i < n → e i < e (i + 1)) :
    StrictMonoOn (signal F f e n) {x | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} := by
  intro x hx y hy hxy
  have h0 : (0 : ℝ) ≤ 0 ∧ ENNReal.ofReal 0 ≤ τ := ⟨le_rfl, by simp⟩
  rw [h.signal_eq_integral e n hx, h.signal_eq_integral e n hy, ← sub_pos,
    intervalIntegral.integral_interval_sub_left (h.intervalIntegrable_integrand e n h0 hy)
      (h.intervalIntegrable_integrand e n h0 hx)]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (h.intervalIntegrable_integrand e n hx hy) (fun s hs => ?_) hxy
  have hs' := Ioo_subset_interior hx hy hs
  exact mul_pos hs'.1 (h.bracket_pos hn he hs')

private theorem continuous_expectedPartner (h : Side F f τ) (e : ℕ → ℝ) (n : ℕ) :
    Continuous (expectedPartner F e n) := by
  have hF := h.continuous
  unfold expectedPartner rankProb
  fun_prop

private theorem hasDerivAt_expectedPartner (h : Side F f τ) (e : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n)
    {z : ℝ} (hz : 0 < z ∧ ENNReal.ofReal z < τ) :
    HasDerivAt (expectedPartner F e n) (bracket F f e n z) z := by
  have hterm : ∀ i ∈ Icc 1 n, HasDerivAt (fun t => rankProb n i (F t) * e i)
      ((orderStatDensity F f (n - 1) (i - 1) z - orderStatDensity F f (n - 1) i z) * e i) z := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
    have hsub := (h.hasDerivAt_binomTail_comp (m := n - 1) (k := i - 1) (by omega) hz).sub
      (h.hasDerivAt_binomTail_comp (m := n - 1) (k := i) (by omega) hz)
    refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).mul_const (e i)
    exact rankProb_eq hi1 hi2 _
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hzero : orderStatDensity F f N (N + 1) z = 0 := by
    rw [orderStatDensity, ite_eq_right (by omega),
      Nat.choose_eq_zero_of_lt (by omega : N - 1 < N + 1 - 1)]
    simp
  rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), bracket, show N + 1 - 1 = N by omega, hzero]
  ring

-- `β(x) = x Q(x) - ∫_0^x Q` on the support.
private theorem signal_eq_sub (h : Side F f τ) (e : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : 0 ≤ x ∧ ENNReal.ofReal x ≤ τ) :
    signal F f e n x =
      x * expectedPartner F e n x - ∫ s in (0 : ℝ)..x, expectedPartner F e n s := by
  have h0 : (0 : ℝ) ≤ 0 ∧ ENNReal.ofReal 0 ≤ τ := ⟨le_rfl, by simp⟩
  have hQ := h.continuous_expectedPartner e n
  have hprim : ∀ u, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, expectedPartner F e n s)
      (expectedPartner F e n u) u := fun u => (hQ.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hΦ : Continuous fun u => u * expectedPartner F e n u -
      ∫ s in (0 : ℝ)..u, expectedPartner F e n s :=
    (continuous_id.mul hQ).sub (continuous_iff_continuousAt.2 fun u => (hprim u).continuousAt)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hΦ.continuousOn
    (fun s hs => by
      have hs' := Ioo_subset_interior h0 hx hs
      have := ((hasDerivAt_id' s).mul (h.hasDerivAt_expectedPartner e hn hs')).sub (hprim s)
      refine this.congr_deriv ?_
      ring)
    (h.intervalIntegrable_integrand e n h0 hx)
  rw [h.signal_eq_integral e n hx, key]
  simp

-- The expected order statistics are strictly increasing.
private theorem expectedOrderStat_lt (h : Side F f τ) {m i : ℕ} (hi : 1 ≤ i) (him : i < m) :
    expectedOrderStat F.measure m i < expectedOrderStat F.measure m (i + 1) := by
  have := h.isProbabilityMeasure
  rw [expectedOrderStat, dite_eq_left ⟨hi, him.le⟩, expectedOrderStat, dite_eq_left ⟨by omega, him⟩]
  set j : Fin m := ⟨i - 1, by omega⟩ with hj
  set j' : Fin m := ⟨i + 1 - 1, by omega⟩ with hj'
  have hjj' : j < j' := by
    rw [Fin.lt_def, hj, hj']
    simp only
    omega
  have hint := integrable_orderStatistic F.measure h.integrable j
  have hint' := integrable_orderStatistic F.measure h.integrable j'
  rw [← sub_pos, ← integral_sub hint' hint]
  have hnn : 0 ≤ᵐ[Measure.pi fun _ : Fin m => F.measure]
      fun x => orderStatistic x j' - orderStatistic x j :=
    Eventually.of_forall fun x => sub_nonneg.2 (monotone_orderStatistic x hjj'.le)
  rw [integral_pos_iff_support_of_nonneg_ae hnn (hint'.sub hint)]
  have hinj : ∀ᵐ x ∂(Measure.pi fun _ : Fin m => F.measure), Function.Injective x :=
    ae_injective_of_nonatomic (iIndepFun_coord F.measure m) F.measure
      (fun i => (measurePreserving_eval (fun _ : Fin m => F.measure) i).hasLaw)
      h.measure_singleton
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have hnot := measure_eq_zero_iff_ae_notMem.1 h0
  have : (ae (Measure.pi fun _ : Fin m => F.measure)).NeBot :=
    ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨x, hxinj, hxs⟩ := (hinj.and hnot).exists
  apply hxs
  rw [Function.mem_support, sub_ne_zero]
  exact (((monotone_orderStatistic x).strictMono_of_injective
    (hxinj.comp (Tuple.sort x).injective)) hjj').ne'

-- The probability that exactly `i - 1` of `n - 1` draws lie below `z`.
private theorem measureReal_rank (h : Side F f τ) {n i : ℕ} (hi : 1 ≤ i) (z : ℝ) :
    (Measure.pi fun _ : Fin (n - 1) => F.measure).real {y | {j | y j < z}.ncard = i - 1} =
      rankProb n i (F z) := by
  have := h.isProbabilityMeasure
  have hE : ∀ j : Fin (n - 1), MeasurableSet {y : Fin (n - 1) → ℝ | y j < z} :=
    fun j => measurableSet_lt (measurable_pi_apply j) measurable_const
  have hS : iIndepSet (fun j : Fin (n - 1) => {y : Fin (n - 1) → ℝ | y j < z})
      (Measure.pi fun _ => F.measure) := by
    rw [iIndepSet_iff_meas_biInter hE]
    intro s
    exact (iIndepFun_coord F.measure (n - 1)).measure_inter_preimage_eq_mul s
      (sets := fun _ => Set.Iio z) (fun _ _ => measurableSet_Iio)
  have hp : ∀ j : Fin (n - 1),
      (Measure.pi fun _ : Fin (n - 1) => F.measure).real {y | y j < z} = F z := fun j => by
    rw [show {y : Fin (n - 1) → ℝ | y j < z} = {y | y j ∈ Set.Iio z} from rfl,
      measureReal_coord _ j measurableSet_Iio]
    exact h.measureReal_Iio z
  have := hS.measureReal_ncard_eq hE hp (i - 1)
  rw [rankProb, show n - i = n - 1 - (i - 1) by omega]
  exact this

-- The derivative of the distribution function of the `(i + 1)`-th lowest of `m` draws.
private theorem hasDerivAt_cdf_orderStatistic (h : Side F f τ) {m : ℕ} (i : Fin m) {x : ℝ}
    (hx : 0 < x ∧ ENNReal.ofReal x < τ) :
    HasDerivAt (fun t => (Measure.pi fun _ : Fin m => F.measure).real
      {y | orderStatistic y i ≤ t}) (orderStatDensity F f m ((i : ℕ) + 1) x) x := by
  have hfun : (fun t => (Measure.pi fun _ : Fin m => F.measure).real
      {y | orderStatistic y i ≤ t}) = fun t => binomTail m ((i : ℕ) + 1) (F t) :=
    funext fun t => h.measureReal_orderStatistic_le' i t
  rw [hfun]
  exact h.hasDerivAt_binomTail_comp (by have := i.isLt; omega) hx

end Side

/-! ### The theorem -/

-- The men's side of an admissible contest.
private theorem side_men (C : AdmissibleMatchingContest) : Side C.val.F C.val.f C.val.τF := by
  obtain ⟨-, -, hdF, -, hF0, -, hnF, -, haF, -, htF, -, hcf, -, hpf, -, hDF, -, hiF, -, -, -, -,
    -⟩ := C.2
  exact ⟨hdF, hF0, hnF, haF, htF, hcf, hpf, hDF, hiF⟩

-- The women's side of an admissible contest.
private theorem side_women (C : AdmissibleMatchingContest) : Side C.val.G C.val.g C.val.τG := by
  obtain ⟨-, -, -, hdG, -, hG0, -, hnG, -, haG, -, htG, -, hcg, -, hpg, -, hDG, -, -, hiG, -, -,
    -⟩ := C.2
  exact ⟨hdG, hG0, hnG, haG, htG, hcg, hpg, hDG, hiG⟩

/-- **The signalling functions of the matching contest are strictly increasing.** In an admissible
matching contest with $n\ge 2$ men, let $F,G$ be the men's and women's distribution functions,
with densities $f,g$ and support endpoints $\tau_F,\tau_G$. The balanced contest has $n$ women.
For $1\le i\le m$, let $f_{(i,m)}$ be the density of the $i$-th lowest of $m$ independent
men's draws, and let $g_{(i,m)}$ denote its counterpart for women. Thus
$f_{(i,m)}(x)=m\binom{m-1}{i-1}F(x)^{i-1}(1-F(x))^{m-i}f(x)$, and likewise for $G,g$.
Set $f_{(0,m)}=g_{(0,m)}=0$. Write $e_i=\mathbb E Y_{(i,n)}$ and $a_i=\mathbb E X_{(i,n)}$
for the expected $i$-th lowest of $n$ women's and men's draws, respectively.
Set $d_i(s)=f_{(i,n-1)}(s)$ and $A(s)=\sum_{i=1}^{n-1}(d_{i-1}(s)-d_i(s))e_i$. Define
$\beta(x)=\int_0^x sA(s)\,ds+\int_0^x s d_{n-1}(s)e_n\,ds$.
Define $\gamma$ by exchanging the two sides, using $g_{(i,n-1)}$ and $a_i$ instead.

1. At each interior point of the corresponding support, the distribution function of the
   $i$-th order statistic has derivative $f_{(i,m)}$ for men and $g_{(i,m)}$ for women.
2. For $1\le i<n$, both $a_i<a_{i+1}$ and $e_i<e_{i+1}$.
3. For every threshold $z$ and every $i\ge 1$, let $P_i(z)$ be the probability that exactly
   $i-1$ of $n-1$ independent men's draws are below $z$. For $1\le i\le n$ it is
   $P_i(z)=\binom{n-1}{i-1}F(z)^{i-1}(1-F(z))^{n-i}$; for $i>n$ it is zero.
   The same formulas hold for women's draws with $G$ in place of $F$.
4. The functions $\beta$ and $\gamma$ are strictly increasing on their respective supports.
5. With $Q(z)=\sum_{i=1}^n P_i(z)e_i$, one has $\beta(x)=xQ(x)-\int_0^x Q(s)\,ds$ on the men's
   support. The analogous identity holds for $\gamma$ on the women's support, using $G$ and $a_i$.

Source's version: Proposition 1 considers $n\ge k$, where $k$ is the number of women, starts
its sum at $i=n-k+1$, and gives the women's strategy analogously. The equilibrium interpretation
of the two symmetric formulas here is for $k=n$.

Source: H. C. Hoppe, B. Moldovanu and A. Sela, “The theory of assortative matching based on
costly signals”, Review of Economic Studies 76 (2009), 253–281, Section 2 (order statistics),
Section 3.1 (ranks), Proposition 1, equation (1), and its proof in Appendix B (strict increase
and integration by parts), specialized to equal populations. The inequalities of expectations
in item 2 are derived here from absence of ties; the source's Theorem A3 gives stochastic order. -/
theorem signal_strictMonoOn_and_eq_sub (C : AdmissibleMatchingContest) (hn : 2 ≤ C.val.n) :
    (∀ (m : ℕ) (i : Fin m), ∀ x ∈ interiorF C.val,
      HasDerivAt (fun t => (Measure.pi fun _ : Fin m => C.val.F.measure).real
        {y | orderStatistic y i ≤ t}) (orderStatDensity C.val.F C.val.f m ((i : ℕ) + 1) x) x) ∧
    (∀ (m : ℕ) (i : Fin m), ∀ y ∈ interiorG C.val,
      HasDerivAt (fun t => (Measure.pi fun _ : Fin m => C.val.G.measure).real
        {w | orderStatistic w i ≤ t}) (orderStatDensity C.val.G C.val.g m ((i : ℕ) + 1) y) y) ∧
    (∀ i, 1 ≤ i → i < C.val.n → expectedOrderStat C.val.F.measure C.val.n i <
      expectedOrderStat C.val.F.measure C.val.n (i + 1)) ∧
    (∀ i, 1 ≤ i → i < C.val.n → expectedOrderStat C.val.G.measure C.val.n i <
      expectedOrderStat C.val.G.measure C.val.n (i + 1)) ∧
    (∀ i, 1 ≤ i → ∀ z : ℝ, (Measure.pi fun _ : Fin (C.val.n - 1) => C.val.F.measure).real
      {y | {j | y j < z}.ncard = i - 1} = rankProb C.val.n i (C.val.F z)) ∧
    (∀ i, 1 ≤ i → ∀ z : ℝ, (Measure.pi fun _ : Fin (C.val.n - 1) => C.val.G.measure).real
      {w | {j | w j < z}.ncard = i - 1} = rankProb C.val.n i (C.val.G z)) ∧
    StrictMonoOn (signal C.val.F C.val.f (expectedOrderStat C.val.G.measure C.val.n) C.val.n)
      (supportF C.val) ∧
    StrictMonoOn (signal C.val.G C.val.g (expectedOrderStat C.val.F.measure C.val.n) C.val.n)
      (supportG C.val) ∧
    (∀ x ∈ supportF C.val,
      signal C.val.F C.val.f (expectedOrderStat C.val.G.measure C.val.n) C.val.n x =
        x * expectedPartner C.val.F (expectedOrderStat C.val.G.measure C.val.n) C.val.n x -
          ∫ s in (0 : ℝ)..x,
            expectedPartner C.val.F (expectedOrderStat C.val.G.measure C.val.n) C.val.n s) ∧
    ∀ y ∈ supportG C.val,
      signal C.val.G C.val.g (expectedOrderStat C.val.F.measure C.val.n) C.val.n y =
        y * expectedPartner C.val.G (expectedOrderStat C.val.F.measure C.val.n) C.val.n y -
          ∫ s in (0 : ℝ)..y,
            expectedPartner C.val.G (expectedOrderStat C.val.F.measure C.val.n) C.val.n s := by
  have hM := side_men C
  have hW := side_women C
  refine ⟨fun m i x hx => hM.hasDerivAt_cdf_orderStatistic i hx,
    fun m i y hy => hW.hasDerivAt_cdf_orderStatistic i hy,
    fun i hi hin => hM.expectedOrderStat_lt hi hin, fun i hi hin => hW.expectedOrderStat_lt hi hin,
    fun i hi z => hM.measureReal_rank hi z, fun i hi z => hW.measureReal_rank hi z,
    hM.signal_strictMonoOn hn fun i hi hin => hW.expectedOrderStat_lt hi hin,
    hW.signal_strictMonoOn hn fun i hi hin => hM.expectedOrderStat_lt hi hin,
    fun x hx => hM.signal_eq_sub _ hn hx, fun y hy => hW.signal_eq_sub _ hn hy⟩


/-! ### The assortative matching of distinct signals -/

section Assortative

variable {n : ℕ}

-- With distinct values, `f ∘ sort f` is strictly increasing.
private theorem strictMono_comp_sort {f : Fin n → ℝ} (hf : Function.Injective f) :
    StrictMono (f ∘ Tuple.sort f) :=
  (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)

-- With distinct values, the sorted position of `i` is the number of smaller values.
private theorem sort_symm_apply {f : Fin n → ℝ} (hf : Function.Injective f) (i : Fin n) :
    (((Tuple.sort f).symm i : Fin n) : ℕ) = (univ.filter fun j => f j < f i).card := by
  have hs := strictMono_comp_sort hf
  have hset : (univ.filter fun j => f j < f i) =
      (Iio ((Tuple.sort f).symm i)).map (Tuple.sort f).toEmbedding := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map, mem_Iio, Equiv.toEmbedding_apply]
    constructor
    · intro h
      refine ⟨(Tuple.sort f).symm j, ?_, by simp⟩
      have := hs.lt_iff_lt (a := (Tuple.sort f).symm j) (b := (Tuple.sort f).symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      exact this.1 h
    · rintro ⟨r, hr, rfl⟩
      have := hs hr
      simpa using this
  rw [hset, card_map, Fin.card_Iio]

-- With distinct signals on two sides of equal size, the only assortative matching sends the
-- woman of signal rank `r` to the man of signal rank `r`.
private theorem eq_of_isAssortativeMatching {bm bw : Fin n → ℝ} (hm : Function.Injective bm)
    (hw : Function.Injective bw) {m : Fin n → Fin n} (h : IsAssortativeMatching n n bm bw m) :
    m = Tuple.sort bm ∘ (Tuple.sort bw).symm := by
  obtain ⟨hinj, hle, -, -⟩ := h
  set π : Equiv.Perm (Fin n) := Equiv.ofBijective m (Finite.injective_iff_bijective.1 hinj)
  have hmono : Monotone (bm ∘ ((Tuple.sort bw).trans π)) := by
    intro r r' hrr'
    rcases hrr'.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact hle _ _ (strictMono_comp_sort hw hlt)
  have heq := Tuple.unique_monotone hmono (Tuple.monotone_sort bm)
  funext l
  have := hm (congrFun heq ((Tuple.sort bw).symm l))
  simpa [π] using this

-- A matching lottery supported on assortative matchings of distinct signals is the point mass at
-- the only one.
private theorem sum_law_eq {law : PMF (Fin n → Fin n)} {bm bw : Fin n → ℝ}
    (hm : Function.Injective bm) (hw : Function.Injective bw)
    (hlaw : ∀ m, law m ≠ 0 → IsAssortativeMatching n n bm bw m) (g : (Fin n → Fin n) → ℝ) :
    ∑ m, (law m).toReal * g m = g (Tuple.sort bm ∘ (Tuple.sort bw).symm) := by
  have hzero : ∀ m, m ≠ Tuple.sort bm ∘ (Tuple.sort bw).symm → law m = 0 := fun m hne => by
    by_contra h
    exact hne (eq_of_isAssortativeMatching hm hw (hlaw m h))
  have hone : law (Tuple.sort bm ∘ (Tuple.sort bw).symm) = 1 := by
    have h1 := law.tsum_coe
    rwa [tsum_fintype, Finset.sum_eq_single (Tuple.sort bm ∘ (Tuple.sort bw).symm)
      (fun m _ hne => hzero m hne) (by simp)] at h1
  rw [Finset.sum_eq_single (Tuple.sort bm ∘ (Tuple.sort bw).symm)
    (fun m _ hne => by rw [hzero m hne]; simp) (by simp), hone]
  simp

-- If `γ` is strictly increasing on a set holding every `xw l`, sorting by `γ ∘ xw` sorts `xw`.
private theorem apply_sort_comp {T : Set ℝ} {γ : ℝ → ℝ} (hγ : StrictMonoOn γ T) {xw : Fin n → ℝ}
    (hxw : ∀ l, xw l ∈ T) (r : Fin n) :
    xw (Tuple.sort (fun l => γ (xw l)) r) = orderStatistic xw r := by
  have hmono : Monotone (xw ∘ Tuple.sort (fun l => γ (xw l))) := fun r r' hrr' =>
    (hγ.le_iff_le (hxw _) (hxw _)).1 (Tuple.monotone_sort (fun l => γ (xw l)) hrr')
  exact congrFun (Tuple.unique_monotone hmono (Tuple.monotone_sort xw)) r

end Assortative

/-! ### Counting the other agents in a set -/

-- The other indices `j ≠ i` of `Fin (m + 1)` are the images of `Fin m` under `i.succAbove`.
private theorem card_filter_succAbove {m : ℕ} (i : Fin (m + 1)) (p : Fin (m + 1) → Prop)
    [DecidablePred p] :
    (univ.filter fun t : Fin m => p (i.succAbove t)).card =
      (univ.filter fun j => j ≠ i ∧ p j).card := by
  refine card_bij (fun t _ => i.succAbove t) (fun t ht => ?_)
    (fun t _ t' _ h => Fin.succAbove_right_injective h) (fun j hj => ?_)
  · simp only [mem_filter, mem_univ, true_and] at ht ⊢
    exact ⟨Fin.succAbove_ne i t, ht⟩
  · simp only [mem_filter, mem_univ, true_and] at hj
    obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hj.1
    exact ⟨t, by simpa using hj.2, rfl⟩

open scoped Classical in
-- The number of the other coordinates lying in `A` has the binomial law.
private theorem measureReal_card_filter (μ : Measure ℝ) [IsProbabilityMeasure μ] {A : Set ℝ}
    (hA : MeasurableSet A) {n : ℕ} (i : Fin n) (r : ℕ) :
    (Measure.pi fun _ : Fin n => μ).real {y | (univ.filter fun j => j ≠ i ∧ y j ∈ A).card = r} =
      ((n - 1).choose r : ℝ) * μ.real A ^ r * (1 - μ.real A) ^ (n - 1 - r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  have hE : ∀ t : Fin m, MeasurableSet {y : Fin (m + 1) → ℝ | y (i.succAbove t) ∈ A} :=
    fun t => measurable_pi_apply _ hA
  have hind : iIndepFun (fun (t : Fin m) (y : Fin (m + 1) → ℝ) => y (i.succAbove t))
      (Measure.pi fun _ => μ) :=
    (iIndepFun_coord μ (m + 1)).precomp Fin.succAbove_right_injective
  have hS : iIndepSet (fun t : Fin m => {y : Fin (m + 1) → ℝ | y (i.succAbove t) ∈ A})
      (Measure.pi fun _ => μ) := by
    rw [iIndepSet_iff_meas_biInter hE]
    intro s
    exact hind.measure_inter_preimage_eq_mul s (sets := fun _ => A) (fun _ _ => hA)
  have hp : ∀ t : Fin m, (Measure.pi fun _ : Fin (m + 1) => μ).real
      {y : Fin (m + 1) → ℝ | y (i.succAbove t) ∈ A} = μ.real A := fun t =>
    measureReal_coord μ (i.succAbove t) hA
  have key := hS.measureReal_ncard_eq hE hp r
  rw [Nat.add_sub_cancel, ← key]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq]
  have hset : {t : Fin m | y (i.succAbove t) ∈ A} =
      ↑(univ.filter fun t : Fin m => y (i.succAbove t) ∈ A) := by
    ext t
    simp
  rw [hset, Set.ncard_coe_finset, card_filter_succAbove i (fun j => y j ∈ A)]

open scoped Classical in
-- The expectation of a function of the number of the other coordinates lying in `A`.
private theorem integral_comp_card_filter (μ : Measure ℝ) [IsProbabilityMeasure μ] {A : Set ℝ}
    (hA : MeasurableSet A) {n : ℕ} (i : Fin n) (c : ℕ → ℝ) :
    ∫ y, c (univ.filter fun j => j ≠ i ∧ y j ∈ A).card ∂(Measure.pi fun _ : Fin n => μ) =
      ∑ r ∈ range n,
        ((n - 1).choose r : ℝ) * μ.real A ^ r * (1 - μ.real A) ^ (n - 1 - r) * c r := by
  have hR : Measurable fun y : Fin n → ℝ => (univ.filter fun j => j ≠ i ∧ y j ∈ A).card := by
    simp_rw [card_filter]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
    by_cases hj : j = i
    · simp [hj]
    · have hset : {y : Fin n → ℝ | j ≠ i ∧ y j ∈ A} = (fun y : Fin n → ℝ => y j) ⁻¹' A := by
        ext y
        simp [hj]
      rw [hset]
      exact measurable_pi_apply j hA
  have hlt : ∀ y : Fin n → ℝ, (univ.filter fun j => j ≠ i ∧ y j ∈ A).card < n := fun y =>
    calc (univ.filter fun j => j ≠ i ∧ y j ∈ A).card < (univ : Finset (Fin n)).card :=
          card_lt_card ⟨subset_univ _, fun h => by simpa using h (mem_univ i)⟩
      _ = n := by simp
  have hsum : ∀ y : Fin n → ℝ, c (univ.filter fun j => j ≠ i ∧ y j ∈ A).card =
      ∑ r ∈ range n, Set.indicator
        {y : Fin n → ℝ | (univ.filter fun j => j ≠ i ∧ y j ∈ A).card = r} (fun _ => c r) y := by
    intro y
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_ite_eq (range n), ite_eq_left (mem_range.2 (hlt y))]
  have hRr : ∀ r : ℕ, MeasurableSet
      {y : Fin n → ℝ | (univ.filter fun j => j ≠ i ∧ y j ∈ A).card = r} :=
    fun r => hR (measurableSet_singleton r)
  simp_rw [hsum]
  rw [integral_finsetSum _ fun r _ => (integrable_const (c r)).indicator (hRr r)]
  refine sum_congr rfl fun r _ => ?_
  rw [integral_indicator_const (c r) (hRr r), smul_eq_mul, measureReal_card_filter μ hA i r]

-- `∑_{r < n} C(n - 1, r) p^r (1 - p)^(n - 1 - r) c (r + 1) = ∑_{i=1}^n rankProb n i p * c i`.
private theorem sum_range_eq_sum_rankProb (n : ℕ) (p : ℝ) (c : ℕ → ℝ) :
    ∑ r ∈ range n, ((n - 1).choose r : ℝ) * p ^ r * (1 - p) ^ (n - 1 - r) * c (r + 1) =
      ∑ i ∈ Icc 1 n, rankProb n i p * c i := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine sum_congr rfl fun r hr => ?_
  rw [rankProb, add_comm 1 r, Nat.add_sub_cancel, show n - (r + 1) = n - 1 - r by omega]


-- The binomial probabilities of `n - 1` trials sum to one (main's `binomTail_zero`).
private theorem sum_binom_eq_one {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ r ∈ range n, ((n - 1).choose r : ℝ) * p ^ r * (1 - p) ^ (n - 1 - r) = 1 := by
  have h := binomTail_zero (n - 1) p
  rwa [binomTail, show Icc 0 (n - 1) = range n by ext i; simp only [mem_Icc, mem_range]; omega]
    at h

/-! ### The interim payoffs -/

section Payoffs

variable {n : ℕ}

-- The signals of the other men and the deviating man's signal `b` are distinct.
private theorem injective_update {S : Set ℝ} {β : ℝ → ℝ} (hβ : Set.InjOn β S) {b : ℝ}
    {xm : Fin n → ℝ} (hS : ∀ j, xm j ∈ S) (hinj : Function.Injective xm)
    (hb : ∀ j, β (xm j) ≠ b) (i : Fin n) :
    Function.Injective (Function.update (fun j => β (xm j)) i b) := by
  intro j j' h
  by_cases hj : j = i <;> by_cases hj' : j' = i
  · rw [hj, hj']
  · subst hj
    simp only [Function.update_self, Function.update_of_ne hj'] at h
    exact absurd h.symm (hb j')
  · subst hj'
    simp only [Function.update_self, Function.update_of_ne hj] at h
    exact absurd h (hb j)
  · simp only [Function.update_of_ne hj, Function.update_of_ne hj'] at h
    exact hinj (hβ (hS j) (hS j') h)

-- Distinct attributes in a set where `γ` is strictly increasing give distinct signals.
private theorem injective_comp {T : Set ℝ} {γ : ℝ → ℝ} (hγ : StrictMonoOn γ T)
    {xw : Fin n → ℝ} (hT : ∀ l, xw l ∈ T) (hinj : Function.Injective xw) :
    Function.Injective fun l => γ (xw l) :=
  fun _ _ h => hinj (hγ.injOn (hT _) (hT _) h)

-- Almost every attribute vector has coordinates in a set of full measure, distinct coordinates,
-- and coordinates with an almost sure property.
private theorem ae_good (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ y, μ {y} = 0)
    {S : Set ℝ} (hS : μ Sᶜ = 0) {P : ℝ → Prop} (hP : ∀ᵐ y ∂μ, P y) :
    ∀ᵐ xm ∂(Measure.pi fun _ : Fin n => μ),
      (∀ j, xm j ∈ S) ∧ Function.Injective xm ∧ ∀ j, P (xm j) := by
  have hS' : ∀ᵐ y ∂μ, y ∈ S := by
    rw [ae_iff]
    exact hS
  have hinj := ae_injective_of_nonatomic (iIndepFun_coord μ n) μ
    (fun j => (measurePreserving_eval (fun _ : Fin n => μ) j).hasLaw) hμ
  filter_upwards [ae_all_iff.2 fun j =>
      (measurePreserving_eval (fun _ : Fin n => μ) j).quasiMeasurePreserving.ae hS', hinj,
    ae_all_iff.2 fun j =>
      (measurePreserving_eval (fun _ : Fin n => μ) j).quasiMeasurePreserving.ae hP]
    with xm h1 h2 h3
  exact ⟨h1, h2, h3⟩

open scoped Classical in
-- The rank of the deviating man's signal `b` is the number of the other men in `A`.
private theorem rank_men {S : Set ℝ} {β : ℝ → ℝ} {b : ℝ} {A : Set ℝ}
    (hbA : ∀ y ∈ S, β y < b ↔ y ∈ A) {xm : Fin n → ℝ} (hxS : ∀ j, xm j ∈ S) (i : Fin n)
    (hbm : Function.Injective (Function.update (fun j => β (xm j)) i b)) :
    (((Tuple.sort (Function.update (fun j => β (xm j)) i b)).symm i : Fin n) : ℕ) =
      (univ.filter fun j => j ≠ i ∧ xm j ∈ A).card := by
  rw [sort_symm_apply hbm]
  congr 1
  refine Finset.filter_congr fun j _ => ?_
  by_cases hj : j = i
  · rw [hj]
    simp
  · rw [Function.update_self, Function.update_of_ne hj]
    simp [hj, hbA _ (hxS j)]

-- Man `i`'s realized payoff for distinct signals: the attribute of the woman whose rank among
-- the women is his signal's rank among the men, minus his signal.
private theorem payoff_men_apply {S T : Set ℝ} {β γ : ℝ → ℝ} (hβ : Set.InjOn β S)
    (hγ : StrictMonoOn γ T) {law : PMF (Fin n → Fin n)} {b : ℝ} {xm xw : Fin n → ℝ}
    (hxS : ∀ j, xm j ∈ S) (hxinj : Function.Injective xm) (hxb : ∀ j, β (xm j) ≠ b)
    (hyT : ∀ l, xw l ∈ T) (hyinj : Function.Injective xw) (i : Fin n)
    (hlaw : ∀ m, law m ≠ 0 →
      IsAssortativeMatching n n (Function.update (fun j => β (xm j)) i b) (fun l => γ (xw l)) m)
    (x : ℝ) :
    ∑ m, (law m).toReal * ((∑ j, if m j = i then x * xw j else 0) - b) =
      x * orderStatistic xw ((Tuple.sort (Function.update (fun j => β (xm j)) i b)).symm i) -
        b := by
  have hbm := injective_update hβ hxS hxinj hxb i
  have hbw := injective_comp hγ hyT hyinj
  rw [sum_law_eq hbm hbw hlaw]
  have hcond : ∀ j, (Tuple.sort (Function.update (fun j => β (xm j)) i b) ∘
      (Tuple.sort fun l => γ (xw l)).symm) j = i ↔
      j = Tuple.sort (fun l => γ (xw l))
        ((Tuple.sort (Function.update (fun j => β (xm j)) i b)).symm i) := by
    intro j
    rw [Function.comp_apply, ← Equiv.eq_symm_apply, Equiv.symm_apply_eq]
  simp_rw [hcond]
  rw [Finset.sum_ite_eq' univ, ite_eq_left (mem_univ _), apply_sort_comp hγ hyT]

-- `∫ orderStatistic xw r = E Y_(r+1,n)`, for `xw` distributed as `n` draws from `ν`.
private theorem integral_orderStatistic (ν : Measure ℝ) (r : Fin n) :
    ∫ xw, orderStatistic xw r ∂(Measure.pi fun _ : Fin n => ν) =
      expectedOrderStat ν n ((r : ℕ) + 1) := by
  rw [expectedOrderStat, dite_eq_left ⟨by omega, by have := r.isLt; omega⟩]
  rfl

open scoped Classical in
-- The men's interim payoff, in the form of `interimPayoffM` for as many women as men.
private theorem payoff_men_eq (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ y, μ {y} = 0) (hν : ∀ y, ν {y} = 0)
    (hνi : Integrable (fun y => y) ν) {S T : Set ℝ} (hS : μ Sᶜ = 0) (hT : ν Tᶜ = 0)
    {β γ : ℝ → ℝ} (hβ : Set.InjOn β S) (hγ : StrictMonoOn γ T)
    (law : (Fin n → ℝ) → (Fin n → ℝ) → PMF (Fin n → Fin n))
    (hlaw : ∀ bm bw m, law bm bw m ≠ 0 → IsAssortativeMatching n n bm bw m)
    {b : ℝ} {A : Set ℝ} (hA : MeasurableSet A) (hbA : ∀ y ∈ S, β y < b ↔ y ∈ A)
    (hb : ∀ᵐ y ∂μ, β y ≠ b) (x : ℝ) (i : Fin n) :
    ∫ xm, (∫ xw, ∑ m : Fin n → Fin n,
        (law (Function.update (fun j => β (xm j)) i b) (fun j => γ (xw j)) m).toReal *
          ((∑ j, if m j = i then x * xw j else 0) - b) ∂(Measure.pi fun _ => ν))
      ∂(Measure.pi fun _ => μ) =
      x * ∑ r ∈ Icc 1 n, rankProb n r (μ.real A) * expectedOrderStat ν n r - b := by
  have hinner : ∀ᵐ xm ∂(Measure.pi fun _ : Fin n => μ),
      (∫ xw, ∑ m : Fin n → Fin n,
        (law (Function.update (fun j => β (xm j)) i b) (fun j => γ (xw j)) m).toReal *
          ((∑ j, if m j = i then x * xw j else 0) - b) ∂(Measure.pi fun _ => ν)) =
      x * expectedOrderStat ν n ((univ.filter fun j => j ≠ i ∧ xm j ∈ A).card + 1) - b := by
    filter_upwards [ae_good μ hμ hS hb] with xm hxm
    obtain ⟨hxS, hxinj, hxb⟩ := hxm
    have hbm := injective_update hβ hxS hxinj hxb i
    set σ := (Tuple.sort (Function.update (fun j => β (xm j)) i b)).symm i with hσ
    calc _ = ∫ xw, x * orderStatistic xw σ - b ∂(Measure.pi fun _ : Fin n => ν) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_good ν hν hT (P := fun _ => True) (Eventually.of_forall fun _ =>
            trivial)] with xw hxw
          exact payoff_men_apply hβ hγ hxS hxinj hxb hxw.1 hxw.2.1 i
            (fun m hm => hlaw _ _ m hm) x
      _ = x * ∫ xw, orderStatistic xw σ ∂(Measure.pi fun _ : Fin n => ν) - b := by
          rw [integral_sub ((integrable_orderStatistic ν hνi σ).const_mul x)
            (integrable_const b), integral_const_mul]
          simp
      _ = _ := by rw [integral_orderStatistic, hσ, rank_men hbA hxS i hbm]
  rw [integral_congr_ae hinner,
    integral_comp_card_filter μ hA i (fun r => x * expectedOrderStat ν n (r + 1) - b)]
  have hn : 1 ≤ n := by have := i.isLt; omega
  simp_rw [mul_sub, sum_sub_distrib]
  rw [← sum_mul, sum_binom_eq_one hn, one_mul, ← sum_range_eq_sum_rankProb, mul_sum]
  congr 1
  exact sum_congr rfl fun r _ => by ring


-- The `r`-th order statistic of `x`, counting from `0`, and `0` past the sample size.
private noncomputable def osNat (x : Fin n → ℝ) (r : ℕ) : ℝ :=
  if h : r < n then orderStatistic x ⟨r, h⟩ else 0

-- Woman `j`'s realized payoff for distinct signals: the attribute of the man whose rank among
-- the men is her signal's rank among the women, minus her signal.
private theorem payoff_women_apply {S T : Set ℝ} {β γ : ℝ → ℝ} (hβ : StrictMonoOn β S)
    (hγ : Set.InjOn γ T) {law : PMF (Fin n → Fin n)} {b : ℝ} {xm xw : Fin n → ℝ}
    (hxS : ∀ i, xm i ∈ S) (hxinj : Function.Injective xm) (hyT : ∀ l, xw l ∈ T)
    (hyinj : Function.Injective xw) (hyb : ∀ l, γ (xw l) ≠ b) (j : Fin n)
    (hlaw : ∀ m, law m ≠ 0 →
      IsAssortativeMatching n n (fun i => β (xm i)) (Function.update (fun l => γ (xw l)) j b) m)
    (y : ℝ) :
    ∑ m, (law m).toReal * (y * xm (m j) - b) =
      y * osNat xm ((Tuple.sort (Function.update (fun l => γ (xw l)) j b)).symm j : ℕ) - b := by
  have hbm := injective_comp hβ hxS hxinj
  have hbw := injective_update hγ hyT hyinj hyb j
  rw [sum_law_eq hbm hbw hlaw]
  simp only [Function.comp_apply, osNat, Fin.is_lt, dite_true, Fin.eta]
  rw [apply_sort_comp hβ hxS]

open scoped Classical in
-- The women's interim payoff, in the form of `interimPayoffW` for as many women as men.
private theorem payoff_women_eq (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ y, μ {y} = 0) (hν : ∀ y, ν {y} = 0)
    (hμi : Integrable (fun y => y) μ) {S T : Set ℝ} (hS : μ Sᶜ = 0) (hT : ν Tᶜ = 0)
    {β γ : ℝ → ℝ} (hβ : StrictMonoOn β S) (hγ : Set.InjOn γ T)
    (law : (Fin n → ℝ) → (Fin n → ℝ) → PMF (Fin n → Fin n))
    (hlaw : ∀ bm bw m, law bm bw m ≠ 0 → IsAssortativeMatching n n bm bw m)
    {b : ℝ} {A : Set ℝ} (hA : MeasurableSet A) (hbA : ∀ y ∈ T, γ y < b ↔ y ∈ A)
    (hb : ∀ᵐ y ∂ν, γ y ≠ b) (y : ℝ) (j : Fin n) :
    ∫ xm, (∫ xw, ∑ m : Fin n → Fin n,
        (law (fun i => β (xm i)) (Function.update (fun l => γ (xw l)) j b) m).toReal *
          (y * xm (m j) - b) ∂(Measure.pi fun _ => ν)) ∂(Measure.pi fun _ => μ) =
      y * ∑ r ∈ Icc 1 n, rankProb n r (ν.real A) * expectedOrderStat μ n r - b := by
  have hn : 1 ≤ n := by have := j.isLt; omega
  have hinner : ∀ᵐ xm ∂(Measure.pi fun _ : Fin n => μ),
      (∫ xw, ∑ m : Fin n → Fin n,
        (law (fun i => β (xm i)) (Function.update (fun l => γ (xw l)) j b) m).toReal *
          (y * xm (m j) - b) ∂(Measure.pi fun _ => ν)) =
      y * ∑ r ∈ range n, ((n - 1).choose r : ℝ) * ν.real A ^ r * (1 - ν.real A) ^ (n - 1 - r) *
        osNat xm r - b := by
    filter_upwards [ae_good μ hμ hS (P := fun _ => True) (Eventually.of_forall fun _ => trivial)]
      with xm hxm
    obtain ⟨hxS, hxinj, -⟩ := hxm
    calc _ = ∫ xw, y * osNat xm (univ.filter fun l => l ≠ j ∧ xw l ∈ A).card - b
          ∂(Measure.pi fun _ : Fin n => ν) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_good ν hν hT hb] with xw hxw
          obtain ⟨hyT, hyinj, hyb⟩ := hxw
          rw [payoff_women_apply hβ hγ hxS hxinj hyT hyinj hyb j (fun m hm => hlaw _ _ m hm) y,
            rank_men hbA hyT j (injective_update hγ hyT hyinj hyb j)]
      _ = _ := by
          rw [integral_comp_card_filter ν hA j (fun r => y * osNat xm r - b)]
          simp_rw [mul_sub, sum_sub_distrib]
          rw [← sum_mul, sum_binom_eq_one hn, one_mul, mul_sum]
          congr 1
          exact sum_congr rfl fun r _ => by ring
  have hint : ∀ r ∈ range n, Integrable (fun xm : Fin n → ℝ => osNat xm r)
      (Measure.pi fun _ => μ) := fun r hr => by
    have hr' := mem_range.1 hr
    simpa [osNat, hr'] using integrable_orderStatistic μ hμi ⟨r, hr'⟩
  have hexp : ∀ r ∈ range n, ∫ xm, osNat xm r ∂(Measure.pi fun _ : Fin n => μ) =
      expectedOrderStat μ n (r + 1) := fun r hr => by
    have hr' := mem_range.1 hr
    simpa [osNat, hr'] using integral_orderStatistic μ ⟨r, hr'⟩
  rw [integral_congr_ae hinner, integral_sub ((integrable_finsetSum _ fun r hr =>
      (hint r hr).const_mul _).const_mul y) (integrable_const b), integral_const_mul,
    integral_finsetSum _ fun r hr => (hint r hr).const_mul _]
  simp only [integral_const_mul, smul_eq_mul, integral_const, probReal_univ, one_mul]
  rw [← sum_range_eq_sum_rankProb]
  congr 2
  exact sum_congr rfl fun r hr => by rw [hexp r hr]

end Payoffs


-- At a type whose distribution function is `1`, the expected partner is the best one.
private theorem expectedPartner_of_eq_one {F : ℝ → ℝ} {e : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (hz : F z = 1) : expectedPartner F e n z = e n := by
  rw [expectedPartner, hz, Finset.sum_eq_single n (fun i hi hin => ?_) (by simp; omega)]
  · simp [rankProb]
  · obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
    have : n - i ≠ 0 := by omega
    simp [rankProb, zero_pow this]

/-! ### Best responses of one side -/

namespace Side

variable {F : StieltjesFunction ℝ} {f : ℝ → ℝ} {τ : ℝ≥0∞}

-- The support `[0, τ]` is closed.
private theorem isClosed_support : IsClosed {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} :=
  (isClosed_le continuous_const continuous_id).inter
    (isClosed_le ENNReal.continuous_ofReal continuous_const)

-- The lowest type `0` is in the support.
private theorem zero_mem_support : (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} :=
  ⟨le_rfl, by simp⟩

-- The lowest type signals `0`.
private theorem signal_zero (F f : ℝ → ℝ) (e : ℕ → ℝ) (n : ℕ) : signal F f e n 0 = 0 := by
  simp [signal]

-- The signalling function has the derivative `x * bracket x` within the support: it agrees there
-- with the primitive of a continuous extension of its integrand.
private theorem hasDerivWithinAt_signal (h : Side F f τ) (e : ℕ → ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ}) :
    HasDerivWithinAt (signal F f e n) (x * bracket F f e n x)
      {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} x := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq isClosed_support
    ⟨_, (continuousOn_id.mul (h.continuousOn_bracket e n)).domRestrict⟩
  have hgeq : ∀ s ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ}, g s = s * bracket F f e n s :=
    fun s hs => congrFun (congrArg DFunLike.coe hg) ⟨s, hs⟩
  have hG : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, g s) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (g.continuous.intervalIntegrable 0 x)
      (g.continuous.stronglyMeasurableAtFilter volume _) g.continuous.continuousAt
  have heq : ∀ u ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ},
      signal F f e n u = ∫ s in (0 : ℝ)..u, g s := fun u hu => by
    rw [h.signal_eq_integral e n hu]
    exact intervalIntegral.integral_congr fun s hs =>
      (hgeq s (uIcc_subset_support zero_mem_support hu hs)).symm
  rw [← hgeq x hx]
  exact hG.hasDerivWithinAt.congr heq (heq x hx)

-- The signalling function is continuous on the support.
private theorem continuousOn_signal (h : Side F f τ) (e : ℕ → ℝ) (n : ℕ) :
    ContinuousOn (signal F f e n) {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} :=
  fun _ hx => (h.hasDerivWithinAt_signal e n hx).continuousWithinAt

-- The signalling function is differentiable on the support.
private theorem differentiableOn_signal (h : Side F f τ) (e : ℕ → ℝ) (n : ℕ) :
    DifferentiableOn ℝ (signal F f e n) {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} :=
  fun _ hx => (h.hasDerivWithinAt_signal e n hx).differentiableWithinAt

-- Equilibrium signals are nonnegative.
private theorem signal_nonneg (h : Side F f τ) {e : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (he : ∀ i, 1 ≤ i → i < n → e i < e (i + 1)) {x : ℝ}
    (hx : x ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ}) : 0 ≤ signal F f e n x := by
  have := (h.signal_strictMonoOn hn he).monotoneOn zero_mem_support hx hx.1
  rwa [signal_zero] at this

-- The expected partner attribute is nondecreasing on the support.
private theorem expectedPartner_le (h : Side F f τ) {e : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (he : ∀ i, 1 ≤ i → i < n → e i < e (i + 1)) {a c : ℝ}
    (ha : a ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ})
    (hc : c ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ}) (hac : a ≤ c) :
    expectedPartner F e n a ≤ expectedPartner F e n c := by
  have hmono : MonotoneOn (expectedPartner F e n) (Set.Icc a c) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a c) (h.continuous_expectedPartner e n).continuousOn
      (fun y hy => by
        rw [interior_Icc] at hy
        exact (h.hasDerivAt_expectedPartner e hn
          (Ioo_subset_interior ha hc hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        have hy' := Ioo_subset_interior ha hc hy
        rw [(h.hasDerivAt_expectedPartner e hn hy').deriv]
        exact (h.bracket_pos hn he hy').le)
  exact hmono ⟨le_rfl, hac⟩ ⟨hac, le_rfl⟩ hac

-- No type does better by behaving as another type: `x Q(z) - β(z) ≤ x Q(x) - β(x)`.
private theorem payoff_le (h : Side F f τ) {e : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (he : ∀ i, 1 ≤ i → i < n → e i < e (i + 1)) {x z : ℝ}
    (hx : x ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ})
    (hz : z ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ}) :
    x * expectedPartner F e n z - signal F f e n z ≤
      x * expectedPartner F e n x - signal F f e n x := by
  rw [h.signal_eq_sub e hn hx, h.signal_eq_sub e hn hz]
  have hQ := h.continuous_expectedPartner e n
  have hint : ∀ a c : ℝ, IntervalIntegrable (expectedPartner F e n) volume a c :=
    fun a c => hQ.intervalIntegrable a c
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 x) (hint x z)
  rcases le_total x z with hxz | hzx
  · have hle : ∫ s in x..z, expectedPartner F e n s ≤ ∫ _s in x..z, expectedPartner F e n z :=
      intervalIntegral.integral_mono_on hxz (hint x z) intervalIntegrable_const fun s hs =>
        h.expectedPartner_le hn he (uIcc_subset_support hx hz (Set.Icc_subset_uIcc hs)) hz hs.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    nlinarith
  · have hle : ∫ _s in z..x, expectedPartner F e n z ≤ ∫ s in z..x, expectedPartner F e n s :=
      intervalIntegral.integral_mono_on hzx intervalIntegrable_const (hint z x) fun s hs =>
        h.expectedPartner_le hn he hz (uIcc_subset_support hz hx (Set.Icc_subset_uIcc hs)) hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_symm] at hle
    nlinarith


-- A signal above every equilibrium signal wins the best partner, at a cost above them all.
private theorem payoff_top_le (h : Side F f τ) {e : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (he : ∀ i, 1 ≤ i → i < n → e i < e (i + 1)) {x : ℝ}
    (hx : x ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ}) {b : ℝ}
    (hb : ∀ z ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ}, signal F f e n z < b) :
    x * e n - b ≤ x * expectedPartner F e n x - signal F f e n x := by
  have key : ∀ z ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ},
      x * e n - b - (x * expectedPartner F e n x - signal F f e n x) ≤
        x * (e n - expectedPartner F e n z) := fun z hz => by
    have h1 := h.payoff_le hn he hx hz
    have h2 := hb z hz
    nlinarith
  by_cases hτ : τ = ⊤
  · have hF : Tendsto (fun z => expectedPartner F e n z) atTop (𝓝 (e n)) := by
      have hP : Continuous fun p : ℝ => ∑ i ∈ Icc 1 n, rankProb n i p * e i := by
        unfold rankProb
        fun_prop
      have := (hP.tendsto 1).comp h.dist.tendsto_atTop
      have h1 : ∑ i ∈ Icc 1 n, rankProb n i 1 * e i = e n :=
        expectedPartner_of_eq_one (F := fun _ => 1) (e := e) (by omega) (z := 0) rfl
      rw [h1] at this
      exact this
    have hlim : Tendsto (fun z => x * (e n - expectedPartner F e n z)) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := e n)).sub hF).const_mul x
      rwa [sub_self, mul_zero] at this
    have := ge_of_tendsto hlim (eventually_ge_atTop 0 |>.mono fun z hz =>
      key z ⟨hz, by rw [hτ]; exact le_top⟩)
    linarith
  · set z := τ.toReal
    have hz : z ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} :=
      ⟨ENNReal.toReal_nonneg, by rw [ENNReal.ofReal_toReal hτ]⟩
    have hFz : F z = 1 := by
      have hsub : Set.Ioi z ⊆ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ}ᶜ := fun y hy hys => by
        have hlt : ENNReal.ofReal z < ENNReal.ofReal y :=
          (ENNReal.ofReal_lt_ofReal_iff (hz.1.trans_lt hy)).2 hy
        rw [ENNReal.ofReal_toReal hτ] at hlt
        exact absurd hys.2 (not_le.2 hlt)
      have hnull : F.measure (Set.Ioi z) = 0 := measure_mono_null hsub h.null
      rw [F.measure_Ioi h.dist.tendsto_atTop, ENNReal.ofReal_eq_zero] at hnull
      exact le_antisymm (h.dist.le_one z) (by linarith)
    have := key z hz
    rw [expectedPartner_of_eq_one (by omega) hFz, sub_self, mul_zero] at this
    linarith

end Side


/-! ### The separating equilibrium -/

-- The men's interim payoff `interimPayoffM` when there are as many women as men.
private noncomputable def payoffM {n : ℕ} (μ ν : Measure ℝ)
    (law : (Fin n → ℝ) → (Fin n → ℝ) → PMF (Fin n → Fin n)) (β γ : ℝ → ℝ) (x b : ℝ)
    (i : Fin n) : ℝ :=
  ∫ xm, (∫ xw, ∑ m : Fin n → Fin n,
      (law (Function.update (fun j => β (xm j)) i b) (fun j => γ (xw j)) m).toReal *
        ((∑ j, if m j = i then x * xw j else 0) - b) ∂(Measure.pi fun _ => ν))
    ∂(Measure.pi fun _ => μ)

-- The women's interim payoff `interimPayoffW` when there are as many women as men.
private noncomputable def payoffW {n : ℕ} (μ ν : Measure ℝ)
    (law : (Fin n → ℝ) → (Fin n → ℝ) → PMF (Fin n → Fin n)) (β γ : ℝ → ℝ) (y b : ℝ)
    (j : Fin n) : ℝ :=
  ∫ xm, (∫ xw, ∑ m : Fin n → Fin n,
      (law (fun i => β (xm i)) (Function.update (fun l => γ (xw l)) j b) m).toReal *
        (y * xm (m j) - b) ∂(Measure.pi fun _ => ν))
    ∂(Measure.pi fun _ => μ)

namespace Side

variable {F : StieltjesFunction ℝ} {f : ℝ → ℝ} {τ : ℝ≥0∞}

-- Almost every type is in the support.
private theorem ae_mem (h : Side F f τ) :
    ∀ᵐ y ∂F.measure, y ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} := by
  rw [ae_iff]
  exact h.null

-- Behaving as type `z` of the support: almost surely no tie, and rank given by `z`.
private theorem ae_ne_signal (h : Side F f τ) {β : ℝ → ℝ}
    (hβ : Set.InjOn β {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ}) {z : ℝ}
    (hz : z ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ}) : ∀ᵐ y ∂F.measure, β y ≠ β z := by
  filter_upwards [h.ae_mem, measure_eq_zero_iff_ae_notMem.1 (h.measure_singleton z)] with y hy hyz
  exact fun heq => hyz (hβ hy hz heq)

end Side

-- A type above all others is paired with the best partner.
private theorem sum_rankProb_one {e : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ∑ r ∈ Icc 1 n, rankProb n r 1 * e r = e n :=
  expectedPartner_of_eq_one (F := fun _ => 1) (e := e) hn (z := 0) rfl

-- The men's best response, when there are as many women as men.
private theorem men_best_response {n : ℕ} {τF τG : ℝ≥0∞} {F G : StieltjesFunction ℝ}
    {f g : ℝ → ℝ} (hM : Side F f τF) (hW : Side G g τG) (hn : 2 ≤ n)
    (law : (Fin n → ℝ) → (Fin n → ℝ) → PMF (Fin n → Fin n))
    (hlaw : ∀ bm bw m, law bm bw m ≠ 0 → IsAssortativeMatching n n bm bw m) {γ : ℝ → ℝ}
    (hγ : StrictMonoOn γ {y : ℝ | 0 ≤ y ∧ ENNReal.ofReal y ≤ τG}) {x : ℝ}
    (hx : x ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τF}) {b : ℝ} (hb : 0 ≤ b) (i : Fin n) :
    payoffM F.measure G.measure law (signal F f (expectedOrderStat G.measure n) n) γ x b i ≤
      payoffM F.measure G.measure law (signal F f (expectedOrderStat G.measure n) n) γ x
        (signal F f (expectedOrderStat G.measure n) n x) i := by
  have := hM.isProbabilityMeasure
  have := hW.isProbabilityMeasure
  have heY : ∀ r, 1 ≤ r → r < n → expectedOrderStat G.measure n r <
      expectedOrderStat G.measure n (r + 1) := fun r hr hrn => hW.expectedOrderStat_lt hr hrn
  have hβ := hM.signal_strictMonoOn hn heY
  have hval : ∀ z ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τF},
      payoffM F.measure G.measure law (signal F f (expectedOrderStat G.measure n) n) γ x
        (signal F f (expectedOrderStat G.measure n) n z) i =
      x * expectedPartner F (expectedOrderStat G.measure n) n z -
        signal F f (expectedOrderStat G.measure n) n z := fun z hz => by
    rw [payoffM, payoff_men_eq F.measure G.measure hM.measure_singleton hW.measure_singleton
      hW.integrable hM.null hW.null hβ.injOn hγ law hlaw measurableSet_Iio
      (fun y hy => hβ.lt_iff_lt hy hz) (hM.ae_ne_signal hβ.injOn hz) x i,
      hM.measureReal_Iio z]
    rfl
  rw [hval x hx]
  by_cases hrange : ∃ z ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τF},
      b ≤ signal F f (expectedOrderStat G.measure n) n z
  · obtain ⟨z, hz, hbz⟩ := hrange
    have hsub : Set.Icc 0 z ⊆ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τF} := fun y hy =>
      uIcc_subset_support Side.zero_mem_support hz (Set.Icc_subset_uIcc hy)
    obtain ⟨z', hz', hz'eq⟩ := intermediate_value_Icc hz.1 ((hM.continuousOn_signal _ _).mono hsub)
      ⟨by rw [Side.signal_zero]; exact hb, hbz⟩
    rw [← hz'eq, hval z' (hsub hz')]
    exact hM.payoff_le hn heY hx (hsub hz')
  · push Not at hrange
    have hbA : ∀ y ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τF},
        signal F f (expectedOrderStat G.measure n) n y < b ↔ y ∈ Set.univ :=
      fun y hy => ⟨fun _ => trivial, fun _ => hrange y hy⟩
    have hne : ∀ᵐ y ∂F.measure, signal F f (expectedOrderStat G.measure n) n y ≠ b := by
      filter_upwards [hM.ae_mem] with y hy
      exact (hrange y hy).ne
    rw [payoffM, payoff_men_eq F.measure G.measure hM.measure_singleton hW.measure_singleton
      hW.integrable hM.null hW.null hβ.injOn hγ law hlaw MeasurableSet.univ hbA hne x i,
      probReal_univ, sum_rankProb_one (by omega)]
    exact hM.payoff_top_le hn heY hx hrange

-- The women's best response, when there are as many women as men.
private theorem women_best_response {n : ℕ} {τF τG : ℝ≥0∞} {F G : StieltjesFunction ℝ}
    {f g : ℝ → ℝ} (hM : Side F f τF) (hW : Side G g τG) (hn : 2 ≤ n)
    (law : (Fin n → ℝ) → (Fin n → ℝ) → PMF (Fin n → Fin n))
    (hlaw : ∀ bm bw m, law bm bw m ≠ 0 → IsAssortativeMatching n n bm bw m) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τF}) {y : ℝ}
    (hy : y ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τG}) {b : ℝ} (hb : 0 ≤ b) (j : Fin n) :
    payoffW F.measure G.measure law β (signal G g (expectedOrderStat F.measure n) n) y b j ≤
      payoffW F.measure G.measure law β (signal G g (expectedOrderStat F.measure n) n) y
        (signal G g (expectedOrderStat F.measure n) n y) j := by
  have := hM.isProbabilityMeasure
  have := hW.isProbabilityMeasure
  have heX : ∀ r, 1 ≤ r → r < n → expectedOrderStat F.measure n r <
      expectedOrderStat F.measure n (r + 1) := fun r hr hrn => hM.expectedOrderStat_lt hr hrn
  have hγ := hW.signal_strictMonoOn hn heX
  have hval : ∀ z ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τG},
      payoffW F.measure G.measure law β (signal G g (expectedOrderStat F.measure n) n) y
        (signal G g (expectedOrderStat F.measure n) n z) j =
      y * expectedPartner G (expectedOrderStat F.measure n) n z -
        signal G g (expectedOrderStat F.measure n) n z := fun z hz => by
    rw [payoffW, payoff_women_eq F.measure G.measure hM.measure_singleton hW.measure_singleton
      hM.integrable hM.null hW.null hβ hγ.injOn law hlaw measurableSet_Iio
      (fun w hw => hγ.lt_iff_lt hw hz) (hW.ae_ne_signal hγ.injOn hz) y j,
      hW.measureReal_Iio z]
    rfl
  rw [hval y hy]
  by_cases hrange : ∃ z ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τG},
      b ≤ signal G g (expectedOrderStat F.measure n) n z
  · obtain ⟨z, hz, hbz⟩ := hrange
    have hsub : Set.Icc 0 z ⊆ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τG} := fun w hw =>
      uIcc_subset_support Side.zero_mem_support hz (Set.Icc_subset_uIcc hw)
    obtain ⟨z', hz', hz'eq⟩ := intermediate_value_Icc hz.1 ((hW.continuousOn_signal _ _).mono hsub)
      ⟨by rw [Side.signal_zero]; exact hb, hbz⟩
    rw [← hz'eq, hval z' (hsub hz')]
    exact hW.payoff_le hn heX hy (hsub hz')
  · push Not at hrange
    have hbA : ∀ w ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τG},
        signal G g (expectedOrderStat F.measure n) n w < b ↔ w ∈ Set.univ :=
      fun w hw => ⟨fun _ => trivial, fun _ => hrange w hw⟩
    have hne : ∀ᵐ w ∂G.measure, signal G g (expectedOrderStat F.measure n) n w ≠ b := by
      filter_upwards [hW.ae_mem] with w hw
      exact (hrange w hw).ne
    rw [payoffW, payoff_women_eq F.measure G.measure hM.measure_singleton hW.measure_singleton
      hM.integrable hM.null hW.null hβ hγ.injOn law hlaw MeasurableSet.univ hbA hne y j,
      probReal_univ, sum_rankProb_one (by omega)]
    exact hW.payoff_top_le hn heX hy hrange


/-- **Separating equilibrium of the matching contest.** In an admissible matching contest with
$n$ men and $k$ women, assume $n=k\ge 2$. Let $F,G$ be their respective distribution functions,
with densities $f,g$ and support endpoints $\tau_F,\tau_G$. For $1\le i\le m$, write
$f_{(i,m)}$ for the density of the $i$-th lowest of $m$ independent draws from $F$, so
$f_{(i,m)}(x)=m\binom{m-1}{i-1}F(x)^{i-1}(1-F(x))^{m-i}f(x)$, and use $g_{(i,m)}$ for $G$.
Set $f_{(0,m)}=g_{(0,m)}=0$. Write $e_i=\mathbb E Y_{(i,n)}$ and $a_i=\mathbb E X_{(i,n)}$
for the expected $i$-th lowest of $n$ women's and men's draws, respectively.
Set $d_i(s)=f_{(i,n-1)}(s)$ and $A(s)=\sum_{i=1}^{n-1}(d_{i-1}(s)-d_i(s))e_i$. Define
$\beta(x)=\int_0^x sA(s)\,ds+\int_0^x s d_{n-1}(s)e_n\,ds$.
Define $\gamma$ by exchanging the two sides, using $g_{(i,n-1)}$ and $a_i$ instead.
Then $\beta$ is strictly increasing on $[0,\tau_F]$ and $\gamma$ on $[0,\tau_G]$.
The profile in which each man of type $x$ bids $\beta(x)$ and each woman of type $y$ bids
$\gamma(y)$ is a symmetric strictly separating equilibrium.

Source's version: Proposition 1 considers $n\ge k$, starts its sum at $i=n-k+1$, and gives
the women's strategy analogously.

Source: H. C. Hoppe, B. Moldovanu and A. Sela, “The theory of assortative matching based on
costly signals”, Review of Economic Studies 76 (2009), 253–281, Section 3.1, Proposition 1
and equation (1), and its proof in Appendix B, specialized to $k=n$. The payoff bound for a
bid above every equilibrium bid is derived here. -/
theorem separatingEquilibrium (C : AdmissibleMatchingContest) (hk : C.val.k = C.val.n)
    (hn : 2 ≤ C.val.n) :
    StrictMonoOn (signal C.val.F C.val.f (expectedOrderStat C.val.G.measure C.val.n) C.val.n)
        (supportF C.val) ∧
      StrictMonoOn (signal C.val.G C.val.g (expectedOrderStat C.val.F.measure C.val.n) C.val.n)
        (supportG C.val) ∧
      matchingContest.1 C
        (signal C.val.F C.val.f (expectedOrderStat C.val.G.measure C.val.n) C.val.n)
        (signal C.val.G C.val.g (expectedOrderStat C.val.F.measure C.val.n) C.val.n) := by
  have hM := side_men C
  have hW := side_women C
  have heY : ∀ r, 1 ≤ r → r < C.val.n → expectedOrderStat C.val.G.measure C.val.n r <
      expectedOrderStat C.val.G.measure C.val.n (r + 1) :=
    fun r hr hrn => hW.expectedOrderStat_lt hr hrn
  have heX : ∀ r, 1 ≤ r → r < C.val.n → expectedOrderStat C.val.F.measure C.val.n r <
      expectedOrderStat C.val.F.measure C.val.n (r + 1) :=
    fun r hr hrn => hM.expectedOrderStat_lt hr hrn
  have hβ := hM.signal_strictMonoOn hn heY
  have hγ := hW.signal_strictMonoOn hn heX
  refine ⟨hβ, hγ, (matchingContest.2 C _ _).2 ⟨⟨fun x hx => hM.signal_nonneg hn heY hx,
    fun y hy => hW.signal_nonneg hn heX hy, ?_, ?_⟩, hβ, hγ, hM.differentiableOn_signal _ _,
    hW.differentiableOn_signal _ _⟩⟩
  · clear heX heY
    revert hk hn hM hW hβ hγ
    obtain ⟨⟨n, k, τF, τG, F, G, f, g, law⟩, hC⟩ := C
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlaw, -⟩ := hC
    intro hk hn hM hW hβ hγ
    dsimp only at hk hn hM hW hβ hγ hlaw ⊢
    subst hk
    intro i x hx b hb
    exact men_best_response hM hW hn law hlaw hγ hx hb i
  · clear heX heY
    revert hk hn hM hW hβ hγ
    obtain ⟨⟨n, k, τF, τG, F, G, f, g, law⟩, hC⟩ := C
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlaw, -⟩ := hC
    intro hk hn hM hW hβ hγ
    dsimp only at hk hn hM hW hβ hγ hlaw ⊢
    subst hk
    intro j y hy b hb
    exact women_best_response hM hW hn law hlaw hβ hy hb j

end MathlibExt.GameTheory.Matching.MatchingContest
