/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OptimisticOptimization.Assumptions
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The near-optimality dimension of a function with a power-law peak

Let `E` be a real normed space of finite dimension `D`, `K ⊆ E`, and let `f : K → ℝ` have a peak of
order `α > 0` at `x* ∈ K`: `f x* - f x` lies between `c₁ ‖x - x*‖ ^ α` and `c₂ ‖x - x*‖ ^ α` near
`x*` and is at least `c₁ r₀ ^ α` away from it. Suppose also that `K` contains, near `x*`, a ball of
radius proportional to the distance. For the semi-metric `ℓ x y = L ‖x - y‖ ^ β` on `K`, the
near-optimality dimension of `f` is `max 0 (D (1/β - 1/α))` for every `η > 0`; it is `0` when
`β = α`. The maximizer may lie on the boundary of `K`, as for a cube.

## Implementation notes

Points of `K` whose open `ℓ`-balls of radius `η ε` are disjoint are at distance at least
`r = (η ε / L) ^ (1/β)` from each other, and points at distance larger than `2 r` have disjoint
`ℓ`-balls. The `ε`-optimal points lie in the closed ball of radius `R = (ε / c₁) ^ (1/α)` at `x*`
for small `ε`, and the points of `K` in the closed ball of radius `R' = (ε / c₂) ^ (1/α)` at `x*`
are `ε`-optimal. Comparing Haar measures of balls gives the two bounds: at most
`((R + r/2) / (r/2)) ^ D` points at mutual distances at least `r` lie in the first ball, and a
greedy choice finds `n` points at mutual distances larger than `2 r` in a ball of radius `κ R'`
inside `K` and the second ball whenever `n (2 r) ^ D ≤ (κ R') ^ D`.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695 (not read; unverified).
-/

@[expose] public section

open Set Metric MeasureTheory Module

namespace Cslib.MachineLearning.OptimisticOptimization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- At most `((R + r) / r) ^ D` points within `R` of `z` are at mutual distances at least `2 r`.
private theorem card_mul_pow_le {ι : Type*} {S : Finset ι} {p : ι → E} {z : E} {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 < r) (hS : ∀ i ∈ S, ‖p i - z‖ ≤ R)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * r ≤ ‖p i - p j‖) :
    (S.card : ℝ) * r ^ finrank ℝ E ≤ (R + r) ^ finrank ℝ E := by
  borelize E
  set μ : Measure E := Measure.addHaar
  have hdisj : (S : Set ι).PairwiseDisjoint fun i => ball (p i) r := fun i hi j hj hij =>
    ball_disjoint_ball (by rw [dist_eq_norm]; linarith [hsep i hi j hj hij])
  have hsub : (⋃ i ∈ S, ball (p i) r) ⊆ ball z (R + r) := by
    intro y hy
    obtain ⟨i, hi, hyx⟩ := mem_iUnion₂.1 hy
    rw [mem_ball, dist_eq_norm] at hyx ⊢
    have h1 := hS i hi
    have h2 : ‖y - z‖ ≤ ‖y - p i‖ + ‖p i - z‖ := by
      simpa using norm_add_le (y - p i) (p i - z)
    linarith
  have hmono := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun i _ => measurableSet_ball),
    Finset.sum_congr rfl (fun i _ => Measure.addHaar_ball_of_pos μ (p i) hr), Finset.sum_const,
    nsmul_eq_mul, Measure.addHaar_ball_of_pos μ z (by linarith), ← mul_assoc] at hmono
  have hc := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ 0 one_pos).ne'
    measure_ball_lt_top.ne).mp hmono
  have h3 := ENNReal.toReal_le_of_le_ofReal (by positivity) hc
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h3

-- If `n (2 r) ^ D ≤ R ^ D`, some `n` points within `R` of `z` are at mutual distances `> 2 r`.
private theorem exists_finset_sep {z : E} {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) :
    ∀ n : ℕ, (n : ℝ) * (2 * r) ^ finrank ℝ E ≤ R ^ finrank ℝ E →
      ∃ S : Finset E, S.card = n ∧ (∀ x ∈ S, ‖x - z‖ ≤ R) ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * r < ‖x - y‖ := by
  classical
  borelize E
  set μ : Measure E := Measure.addHaar
  intro n
  induction n with
  | zero => exact fun _ => ⟨∅, rfl, by simp, by simp⟩
  | succ n ih =>
    intro hn
    have hpow : 0 < (2 * r) ^ finrank ℝ E := by positivity
    push_cast at hn
    obtain ⟨S, hcard, hSR, hSsep⟩ := ih (by nlinarith)
    have hlt : (n : ℝ) * (2 * r) ^ finrank ℝ E < R ^ finrank ℝ E := by nlinarith
    have hnot : ¬ closedBall z R ⊆ ⋃ x ∈ S, closedBall x (2 * r) := by
      intro hsub
      have h2 := (measure_mono (μ := μ) hsub).trans
        (measure_biUnion_finset_le (μ := μ) S fun x => closedBall x (2 * r))
      rw [Finset.sum_congr rfl fun x _ => Measure.addHaar_closedBall μ x (by positivity),
        Finset.sum_const, nsmul_eq_mul, hcard, Measure.addHaar_closedBall μ z hR,
        ← mul_assoc] at h2
      have h4 := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ 0 one_pos).ne'
        measure_ball_lt_top.ne).mp h2
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
      linarith
    obtain ⟨y, hy, hyS⟩ := not_subset.1 hnot
    have hfar : ∀ x ∈ S, 2 * r < ‖y - x‖ := fun x hx => by
      by_contra h
      exact hyS (mem_iUnion₂.2 ⟨x, hx, by rw [mem_closedBall, dist_eq_norm]; linarith⟩)
    have hyS' : y ∉ S := fun h => by
      have := hfar y h
      rw [sub_self, norm_zero] at this
      linarith
    refine ⟨insert y S, by rw [Finset.card_insert_of_notMem hyS', hcard], fun x hx => ?_,
      fun x hx w hw hxw => ?_⟩
    · rcases Finset.mem_insert.1 hx with h | h
      · rw [h]
        rwa [mem_closedBall, dist_eq_norm] at hy
      · exact hSR x h
    · rcases Finset.mem_insert.1 hx with h1 | h1 <;> rcases Finset.mem_insert.1 hw with h2 | h2
      · exact absurd (h1.trans h2.symm) hxw
      · rw [h1]
        exact hfar w h2
      · rw [h2, norm_sub_rev]
        exact hfar x h1
      · exact hSsep x h1 w h2 hxw

/-- **Near-optimality dimension of a power-law peak.** Let $E$ be a real normed space of finite
dimension $D$, let $K \subseteq E$, $f : K \to \mathbb R$ and $x^* \in K$, and let
$\alpha, \beta, L, c_1, r_0, \kappa > 0$ and $c_2 \ge c_1$. Suppose that, for $x \in K$,
$c_1 \|x - x^*\|^\alpha \le f(x^*) - f(x) \le c_2 \|x - x^*\|^\alpha$ whenever
$\|x - x^*\| \le r_0$ and $f(x^*) - f(x) \ge c_1 r_0^\alpha$ whenever $\|x - x^*\| \ge r_0$, so
that $f$ attains its maximum at $x^*$, and that, for every $\rho$ with $0 < \rho \le r_0$, some
closed ball of radius $\kappa \rho$ lies in $K$ and in the closed ball of radius $\rho$ at $x^*$.
Let $\ell(x, y) = L \|x - y\|^\beta$ for $x, y \in K$. Then, for every $\eta > 0$, the
$\eta$-near-optimality dimension of $f$ with respect to $\ell$ is
$$\max\Bigl(0, D\Bigl(\frac 1\beta - \frac 1\alpha\Bigr)\Bigr):$$
it is the least $d \ge 0$ for which there are $\varepsilon_0 > 0$ and $C > 0$ such that, for
$0 < \varepsilon \le \varepsilon_0$, every finite set of points $x \in K$ with
$f(x) \ge f(x^*) - \varepsilon$ whose open $\ell$-balls in $K$ of radius $\eta \varepsilon$ are
pairwise disjoint has at most $C \varepsilon^{-d}$ points. In particular it is $0$ when
$\beta = \alpha$.

Source: derived here. Background: S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed
bandits*, Journal of Machine Learning Research 12 (2011), 1655–1695 (not read; unverified). -/
theorem isNearOptimalityDimension_powerLawPeak {K : Set E} {f : K → ℝ} {xs : K}
    {α β L c₁ c₂ r₀ κ η : ℝ} (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L) (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hr₀ : 0 < r₀) (hκ : 0 < κ) (hη : 0 < η)
    (hnear : ∀ x : K, ‖(x : E) - xs‖ ≤ r₀ →
      c₁ * ‖(x : E) - xs‖ ^ α ≤ f xs - f x ∧ f xs - f x ≤ c₂ * ‖(x : E) - xs‖ ^ α)
    (hfar : ∀ x : K, r₀ ≤ ‖(x : E) - xs‖ → c₁ * r₀ ^ α ≤ f xs - f x)
    (hK : ∀ ρ, 0 < ρ → ρ ≤ r₀ → ∃ z, closedBall z (κ * ρ) ⊆ K ∩ closedBall (xs : E) ρ)
    (ℓ : SemiMetric K) (hℓ : ∀ x y : K, ℓ x y = L * ‖(x : E) - y‖ ^ β) :
    IsNearOptimalityDimension ℓ f η (max 0 (finrank ℝ E * (1 / β - 1 / α))) := by
  set D := finrank ℝ E
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hr₀α : 0 < c₁ * r₀ ^ α := by positivity
  -- `f` attains its maximum at `xs`, and the `ε`-optimal points are those with `f xs - f x ≤ ε`
  have hmax : ∀ x : K, f x ≤ f xs := fun x => by
    rcases le_total ‖(x : E) - xs‖ r₀ with h | h
    · have := (hnear x h).1
      have : 0 ≤ c₁ * ‖(x : E) - xs‖ ^ α := by positivity
      linarith
    · linarith [hfar x h]
  have hopt : ∀ ε (x : K), x ∈ epsilonOptimalSet f ε ↔ f xs - f x ≤ ε := fun ε x => by
    rw [mem_epsilonOptimalSet_of_isMaxOn (isMaxOn_univ_iff.2 hmax)]
    constructor <;> intro h <;> linarith
  -- the open `ℓ`-ball of radius `s > 0` is the trace on `K` of the open ball of radius
  -- `(s / L) ^ (1/β)`
  have hball : ∀ s, 0 < s → ∀ x y : K, y ∈ ℓ.ball x s ↔ ‖(x : E) - y‖ < (s / L) ^ β⁻¹ :=
    fun s hs x y => by
      rw [SemiMetric.mem_ball, hℓ, Real.lt_rpow_inv_iff_of_pos (norm_nonneg _) (div_pos hs hL).le
        hβ, lt_div_iff₀ hL, mul_comm]
  -- the ratio of the radius of a ball at `xs` to the radius of the `ℓ`-balls
  have hratio : ∀ c, 0 < c → ∀ ε, 0 < ε → (ε / c) ^ α⁻¹ / (η * ε / L) ^ β⁻¹ =
      (1 / c) ^ α⁻¹ / (η / L) ^ β⁻¹ * ε ^ (α⁻¹ - β⁻¹) := fun c hc ε hε => by
    have e1 : (ε / c) ^ α⁻¹ = ε ^ α⁻¹ * (1 / c) ^ α⁻¹ := by
      rw [← Real.mul_rpow hε.le (by positivity)]
      ring_nf
    have e2 : (η * ε / L) ^ β⁻¹ = (η / L) ^ β⁻¹ * ε ^ β⁻¹ := by
      rw [← Real.mul_rpow (by positivity) hε.le]
      ring_nf
    have h1 : 0 < (η / L) ^ β⁻¹ := by positivity
    have h2 : 0 < ε ^ β⁻¹ := by positivity
    rw [e1, e2, Real.rpow_sub hε]
    field_simp
  refine ⟨⟨le_max_left _ _, ?_⟩, ?_⟩
  · -- the upper bound
    set m := max 0 (1 / β - 1 / α) with hmdef
    set a := 2 * ((1 / c₁) ^ α⁻¹ / (η / L) ^ β⁻¹) with hadef
    have ha : 0 ≤ a := by positivity
    refine ⟨min 1 (c₁ * r₀ ^ α / 2), lt_min one_pos (by positivity), (1 + a) ^ D, by positivity,
      fun ε hε hε₀ S hS hdisj => ?_⟩
    have hε1 : ε ≤ 1 := hε₀.trans (min_le_left _ _)
    have hε2 : ε ≤ c₁ * r₀ ^ α / 2 := hε₀.trans (min_le_right _ _)
    have hrat := hratio c₁ hc₁ ε hε
    set r := (η * ε / L) ^ β⁻¹
    have hr : 0 < r := by positivity
    have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * (r / 2) ≤ ‖(x : E) - y‖ := by
      intro x hx y hy hxy
      by_contra hlt
      have hyx : y ∈ ℓ.ball x (η * ε) := (hball _ (by positivity) x y).2 (by linarith)
      exact Set.disjoint_left.1 (hdisj hx hy hxy) hyx (ℓ.mem_ball_self (by positivity))
    have hSR : ∀ x ∈ S, ‖(x : E) - xs‖ ≤ (ε / c₁) ^ α⁻¹ := fun x hx => by
      have hfx := (hopt ε x).1 (hS hx)
      rcases le_total r₀ ‖(x : E) - xs‖ with h | h
      · linarith [hfar x h]
      · have h1 := (hnear x h).1
        rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) hα, le_div_iff₀ hc₁]
        linarith
    have hcount := card_mul_pow_le (p := ((↑) : K → E)) (by positivity) (half_pos hr) hSR hsep
    have hu : 1 + a * ε ^ (α⁻¹ - β⁻¹) ≤ (1 + a) * ε ^ (-m) := by
      have hm0 : 0 ≤ m := le_max_left _ _
      have hm1 : 1 / β - 1 / α ≤ m := le_max_right _ _
      rw [one_div, one_div] at hm1
      have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (neg_nonpos.2 hm0)
      have h2 : ε ^ (α⁻¹ - β⁻¹) ≤ ε ^ (-m) :=
        Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
      nlinarith
    have hcard : (S.card : ℝ) ≤ (1 + a * ε ^ (α⁻¹ - β⁻¹)) ^ D := by
      calc (S.card : ℝ) ≤ ((ε / c₁) ^ α⁻¹ + r / 2) ^ D / (r / 2) ^ D := by
            rw [le_div_iff₀ (by positivity)]; exact hcount
        _ = (1 + 2 * ((ε / c₁) ^ α⁻¹ / r)) ^ D := by
            rw [← div_pow]; congr 1; field_simp; ring
        _ = (1 + a * ε ^ (α⁻¹ - β⁻¹)) ^ D := by rw [hrat, hadef]; ring
    have hmD : max 0 ((D : ℝ) * (1 / β - 1 / α)) = m * D := by
      rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg D), zero_mul, mul_comm]
    calc (S.card : ℝ) ≤ (1 + a * ε ^ (α⁻¹ - β⁻¹)) ^ D := hcard
      _ ≤ ((1 + a) * ε ^ (-m)) ^ D := pow_le_pow_left₀ (by positivity) hu D
      _ = (1 + a) ^ D * ε ^ (-max 0 ((D : ℝ) * (1 / β - 1 / α))) := by
          rw [mul_pow, hmD, ← neg_mul, Real.rpow_mul_natCast hε.le]
  · -- the lower bound
    rintro d' ⟨hd'0, ε₀, hε₀, C, hC, hcond⟩
    refine max_le hd'0 (le_of_not_gt fun hlt => ?_)
    set e := (D : ℝ) * (1 / β - 1 / α)
    set g := e - d'
    have hg : 0 < g := sub_pos.2 hlt
    set b := κ * ((1 / c₂) ^ α⁻¹ / (η / L) ^ β⁻¹) / 2 with hbdef
    have hb : 0 < b := by positivity
    set M := (C + 1) / b ^ D with hMdef
    have hM : 0 < M := by positivity
    set ε := min (min ε₀ 1) (min (c₂ * r₀ ^ α) (M ^ (-g⁻¹)))
    have hε : 0 < ε := lt_min (lt_min hε₀ one_pos) (lt_min (by positivity) (by positivity))
    have hεε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hεr₀ : ε ≤ c₂ * r₀ ^ α := (min_le_right _ _).trans (min_le_left _ _)
    have hεM : ε ≤ M ^ (-g⁻¹) := (min_le_right _ _).trans (min_le_right _ _)
    have hrat := hratio c₂ hc₂ ε hε
    set R := (ε / c₂) ^ α⁻¹
    set r := (η * ε / L) ^ β⁻¹
    have hR : 0 < R := by positivity
    have hr : 0 < r := by positivity
    have hRr₀ : R ≤ r₀ := by
      rw [Real.rpow_inv_le_iff_of_pos (by positivity) hr₀.le hα, div_le_iff₀ hc₂]
      linarith
    obtain ⟨z, hz⟩ := hK R hR hRr₀
    -- the number of points: `(κ R / (2 r)) ^ D ≥ (C + 1) ε ^ (-d')`
    have hgε : M ≤ ε ^ (-g) := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hεM (neg_nonpos.2 hg.le)
      rwa [← Real.rpow_mul hM.le, neg_mul_neg, inv_mul_cancel₀ hg.ne', Real.rpow_one] at h
    have hX : (C + 1) * ε ^ (-d') ≤ (κ * R / (2 * r)) ^ D := by
      have e1 : κ * R / (2 * r) = b * ε ^ (α⁻¹ - β⁻¹) := by
        rw [show κ * R / (2 * r) = κ * (R / r) / 2 by ring, hrat, hbdef]
        ring
      have e2 : (α⁻¹ - β⁻¹) * D = -d' + -g := by
        rw [show g = e - d' from rfl, show e = (D : ℝ) * (1 / β - 1 / α) from rfl, one_div,
          one_div]
        ring
      rw [e1, mul_pow, ← Real.rpow_mul_natCast hε.le, e2, Real.rpow_add hε]
      have hd : 0 < ε ^ (-d') := by positivity
      have hk : 0 < b ^ D := by positivity
      have : C + 1 = b ^ D * M := by
        rw [hMdef]
        field_simp
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hgε (mul_pos hk hd).le]
    set n := ⌊(κ * R / (2 * r)) ^ D⌋₊
    have hn : (n : ℝ) * (2 * r) ^ D ≤ (κ * R) ^ D := by
      have h2 : (n : ℝ) ≤ (κ * R) ^ D / (2 * r) ^ D := by
        rw [← div_pow]
        exact Nat.floor_le (by positivity)
      rwa [le_div_iff₀ (by positivity)] at h2
    obtain ⟨S, hcard, hSR, hsep⟩ := exists_finset_sep (z := z) (by positivity) hr n hn
    have hSK : ∀ x ∈ S, x ∈ K ∧ ‖x - xs‖ ≤ R := fun x hx => by
      have h := hz (by rw [mem_closedBall, dist_eq_norm]; exact hSR x hx)
      exact ⟨h.1, by rw [← dist_eq_norm]; exact h.2⟩
    classical
    set T : Finset K := S.subtype (· ∈ K)
    have hTcard : T.card = n := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem fun x hx => (hSK x hx).1, hcard]
    have hSopt : (T : Set K) ⊆ epsilonOptimalSet f ε := fun x hx => by
      have h := (hSK x (Finset.mem_subtype.1 hx)).2
      rw [hopt]
      have h1 := (hnear x (h.trans hRr₀)).2
      rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) hα, le_div_iff₀ hc₂] at h
      linarith
    have hdisj : (T : Set K).PairwiseDisjoint fun x => ℓ.ball x (η * ε) := by
      intro x hx y hy hxy
      refine Set.disjoint_left.2 fun w hwx hwy => ?_
      have h1 := (hball _ (by positivity) x w).1 hwx
      have h2 := (hball _ (by positivity) y w).1 hwy
      have h3 := hsep x (Finset.mem_subtype.1 hx) y (Finset.mem_subtype.1 hy)
        (Subtype.coe_injective.ne hxy)
      have h4 : ‖(x : E) - y‖ ≤ ‖(x : E) - w‖ + ‖(y : E) - w‖ := by
        simpa [norm_sub_rev (y : E) w] using norm_sub_le_norm_sub_add_norm_sub (x : E) w y
      linarith
    have hle := hcond ε hε hεε₀ T hSopt hdisj
    have hfl := Nat.lt_floor_add_one ((κ * R / (2 * r)) ^ D)
    have h1 : 1 ≤ ε ^ (-d') := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by linarith)
    rw [hTcard] at hle
    linarith

end Cslib.MachineLearning.OptimisticOptimization
