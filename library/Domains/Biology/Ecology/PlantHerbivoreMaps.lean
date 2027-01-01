/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Dissipativity and herbivore extinction in monotone plant–herbivore maps

Two discrete-time models of edible plant biomass $P_t$ and herbivore density $H_t$, with a plant
growth map $F$ and attack parameter $a > 0$:
$P_{t+1} = F(P_t) e^{-a H_t}$ in both, and $H_{t+1} = P_t (1 - e^{-a H_t})$ in Model I
(herbivores attack before plant growth) or $H_{t+1} = F(P_t) (1 - e^{-a H_t})$ in Model II
(after it). Let $F$ be nondecreasing on $[0, \infty)$ with $F(0) = 0$, continuous on
$(0, \infty)$ and convergent at infinity, and let $K$ be its largest fixed point. Then every
nonnegative solution is eventually below $K + \varepsilon$ for every $\varepsilon > 0$; the
herbivores die out when $a K < 1$, the plants then following their own growth map in the limit;
and when $K = 0$ the origin is globally asymptotically stable.

## Main results

* `plantHerbivore_dissipative_herbivore_extinction`: dissipativity, herbivore extinction for
  $a K < 1$, and global asymptotic stability of the origin for $K = 0$, in both models.

## References

* [Y. Kang and D. Armbruster, *Noise and seasonal effects on the dynamics of plant-herbivore
  models with monotonic plant growth functions* (Lemma 4.1, Theorem 4.2)][kang2011noise]
  (not read; unverified)
-/

public section

namespace Domains.Biology.Ecology.PlantHerbivoreMaps

open Filter Set
open scoped Topology

/-- Above its largest fixed point a nondecreasing growth map with a limit at infinity lies
strictly below the diagonal. -/
private theorem apply_lt_of_largest_fixedPoint_lt {F : ℝ → ℝ} {C K : ℝ}
    (hFmono : MonotoneOn F (Ici 0)) (hFcont : ContinuousOn F (Ioi 0))
    (hFlim : Tendsto F atTop (𝓝 C)) (hK0 : 0 ≤ K) (hKmax : ∀ P, K < P → F P ≠ P)
    {P : ℝ} (hP : K < P) : F P < P := by
  have hle : ∀ x, 0 ≤ x → F x ≤ C := by
    intro x hx
    refine ge_of_tendsto hFlim ?_
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hFmono (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hy)) hy
  by_contra hcon
  have hgt : P < F P := lt_of_le_of_ne (not_lt.mp hcon) (hKmax P hP).symm
  have hP0 : 0 < P := lt_of_le_of_lt hK0 hP
  set M := max P C + 1 with hM
  have hPM : P ≤ M := by
    have := le_max_left P C
    linarith
  have hFM : F M < M := by
    have h1 := hle M (by linarith)
    have h2 := le_max_right P C
    linarith
  have hcont : ContinuousOn (fun x => F x - x) (Icc P M) :=
    (hFcont.mono (show Icc P M ⊆ Ioi 0 from fun x hx => lt_of_lt_of_le hP0 hx.1)).sub
      continuousOn_id
  have h0 : (0 : ℝ) ∈ Icc (F M - M) (F P - P) := ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hPM hcont h0
  exact hKmax x (lt_of_lt_of_le hP hx.1) (sub_eq_zero.mp hx0)

/-- A nonnegative sequence contracted by a factor $q < 1$ from some time on tends to zero. -/
private theorem tendsto_zero_of_le_mul {x : ℕ → ℝ} {q : ℝ} (hx : ∀ t, 0 ≤ x t) (hq0 : 0 ≤ q)
    (hq1 : q < 1) {T : ℕ} (hstep : ∀ t, T ≤ t → x (t + 1) ≤ q * x t) :
    Tendsto x atTop (𝓝 0) := by
  have hpow : ∀ n, x (n + T) ≤ q ^ n * x T := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc x (n + 1 + T) = x ((n + T) + 1) := by rw [Nat.add_right_comm]
        _ ≤ q * x (n + T) := hstep _ (Nat.le_add_left _ _)
        _ ≤ q * (q ^ n * x T) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (n + 1) * x T := by ring
  have hlim : Tendsto (fun n => q ^ n * x T) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (x T)
  exact (tendsto_add_atTop_iff_nat T).mp (squeeze_zero (fun n => hx _) hpow hlim)

/-- **Dissipativity and herbivore extinction in monotone plant–herbivore maps.** Let the plant
growth map $F$ satisfy $F(0) = 0$, be nondecreasing on $[0, \infty)$ and continuous on
$(0, \infty)$, and satisfy $F(P) \to C$ as $P \to \infty$. Let $K$ be its largest fixed point:
$F(K) = K$, and $F(P) \ne P$ for every $P > K$. Let $a > 0$. Plant biomass $P_t$ and herbivore
density $H_t$, both nonnegative at $t = 0$, follow $P_{t+1} = F(P_t) e^{-a H_t}$, and a selector
chooses between $H_{t+1} = P_t (1 - e^{-a H_t})$ (Model I, herbivores attacking before plant
growth) and $H_{t+1} = F(P_t) (1 - e^{-a H_t})$ (Model II, attacking after it). Then:

1. for every $\varepsilon > 0$, eventually $P_t \le K + \varepsilon$ and $H_t \le K + \varepsilon$;
2. if $a K < 1$, then $H_t \to 0$ and $P_{t+1} - F(P_t) \to 0$;
3. if $K = 0$, that is, $F$ has no positive fixed point, then $P_t \to 0$, $H_t \to 0$ and
   $\max\{P_t, H_t\} \le \max\{P_0, H_0\}$ for every $t$.

The reading of attraction to the plant-only dynamics as $P_{t+1} - F(P_t) \to 0$ is introduced
here.

Source: Derived here from the repository page
[Herbivore extinction and persistence thresholds in monotone plant–herbivore maps](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/discrete-plant-herbivore-maps-with-monotone-plant-growth/herbivore-extinction-and-persistence-thresholds-in-monotone-plant-herbivore-maps.md),
which credits [Y. Kang and D. Armbruster, *Noise and seasonal effects on the dynamics of
plant-herbivore models with monotonic plant growth functions* (Lemma 4.1,
Theorem 4.2)][kang2011noise] (not read; unverified). -/
theorem plantHerbivore_dissipative_herbivore_extinction (F : ℝ → ℝ) (C : ℝ) (hF0 : F 0 = 0)
    (hFmono : MonotoneOn F (Ici 0)) (hFcont : ContinuousOn F (Ioi 0))
    (hFlim : Tendsto F atTop (𝓝 C)) (K : ℝ) (hK : F K = K) (hKmax : ∀ P, K < P → F P ≠ P)
    (a : ℝ) (ha : 0 < a) (afterGrowth : Bool) (P H : ℕ → ℝ) (hP0 : 0 ≤ P 0) (hH0 : 0 ≤ H 0)
    (hP : ∀ t, P (t + 1) = F (P t) * Real.exp (-(a * H t)))
    (hH : ∀ t, H (t + 1) =
      (if afterGrowth then F (P t) else P t) * (1 - Real.exp (-(a * H t)))) :
    (∀ ε > 0, ∀ᶠ t in atTop, P t ≤ K + ε ∧ H t ≤ K + ε) ∧
      (a * K < 1 → Tendsto H atTop (𝓝 0) ∧
        Tendsto (fun t => P (t + 1) - F (P t)) atTop (𝓝 0)) ∧
      (K = 0 → Tendsto P atTop (𝓝 0) ∧ Tendsto H atTop (𝓝 0) ∧
        ∀ t, max (P t) (H t) ≤ max (P 0) (H 0)) := by
  -- Basic facts about `F` and the exponential factors.
  have hK0 : 0 ≤ K := le_of_not_gt fun h => hKmax 0 h hF0
  have hFnn : ∀ x, 0 ≤ x → 0 ≤ F x := fun x hx => by
    have := hFmono (mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Ici 0) (mem_Ici.mpr hx) hx
    rwa [hF0] at this
  have hFle : ∀ x, 0 ≤ x → F x ≤ max x K := by
    intro x hx
    rcases le_or_gt x K with hxK | hxK
    · calc F x ≤ F K := hFmono (mem_Ici.mpr hx) (mem_Ici.mpr hK0) hxK
        _ = K := hK
        _ ≤ max x K := le_max_right _ _
    · exact (apply_lt_of_largest_fixedPoint_lt hFmono hFcont hFlim hK0 hKmax hxK).le.trans
        (le_max_left _ _)
  have hexp_le : ∀ y, 0 ≤ y → Real.exp (-y) ≤ 1 := fun y hy =>
    Real.exp_le_one_iff.mpr (by linarith)
  have hone_sub : ∀ y, 1 - Real.exp (-y) ≤ y := fun y => by
    linarith [Real.add_one_le_exp (-y)]
  -- Nonnegativity of the solution.
  have hnn : ∀ t, 0 ≤ P t ∧ 0 ≤ H t := by
    intro t
    induction t with
    | zero => exact ⟨hP0, hH0⟩
    | succ t ih =>
      have haH : 0 ≤ a * H t := mul_nonneg ha.le ih.2
      refine ⟨?_, ?_⟩
      · rw [hP t]
        exact mul_nonneg (hFnn _ ih.1) (Real.exp_pos _).le
      · rw [hH t]
        refine mul_nonneg ?_ (by linarith [hexp_le _ haH])
        cases afterGrowth
        · exact ih.1
        · exact hFnn _ ih.1
  -- The herbivores' food and the bound `Q t = max (P t) K`.
  set food : ℕ → ℝ := fun t => if afterGrowth then F (P t) else P t with hfood_def
  set Q : ℕ → ℝ := fun t => max (P t) K with hQ_def
  have hfood_nn : ∀ t, 0 ≤ food t := fun t => by
    simp only [hfood_def]
    cases afterGrowth
    · exact (hnn t).1
    · exact hFnn _ (hnn t).1
  have hfood_le : ∀ t, food t ≤ Q t := fun t => by
    simp only [hfood_def, hQ_def]
    cases afterGrowth
    · exact le_max_left _ _
    · exact hFle _ (hnn t).1
  have hPstep : ∀ t, P (t + 1) ≤ F (P t) := fun t => by
    rw [hP t]
    calc F (P t) * Real.exp (-(a * H t)) ≤ F (P t) * 1 :=
          mul_le_mul_of_nonneg_left (hexp_le _ (mul_nonneg ha.le (hnn t).2)) (hFnn _ (hnn t).1)
      _ = F (P t) := mul_one _
  have hHstep : ∀ t, H (t + 1) ≤ food t := fun t => by
    rw [hH t]
    calc food t * (1 - Real.exp (-(a * H t))) ≤ food t * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(a * H t))]) (hfood_nn t)
      _ = food t := mul_one _
  have hQanti : Antitone Q := antitone_nat_of_succ_le fun t =>
    max_le ((hPstep t).trans (hFle _ (hnn t).1)) (le_max_right _ _)
  -- `Q` decreases to `K`.
  have hQbdd : BddBelow (range Q) := ⟨K, by rintro _ ⟨t, rfl⟩; exact le_max_right _ _⟩
  have hQconv := tendsto_atTop_ciInf hQanti hQbdd
  have hKL : K ≤ ⨅ t, Q t := le_ciInf fun t => le_max_right _ _
  have hLK : ⨅ t, Q t = K := by
    by_contra hne
    set L := ⨅ t, Q t with hL
    have hKL' : K < L := lt_of_le_of_ne hKL (Ne.symm hne)
    have hPQ : ∀ t, P t = Q t := by
      intro t
      have hQt : K < Q t := lt_of_lt_of_le hKL' (ciInf_le hQbdd t)
      have hPt : K < P t := by
        by_contra h
        have : Q t = K := max_eq_right (not_lt.mp h)
        linarith
      exact (max_eq_left hPt.le).symm
    have hPconv : Tendsto P atTop (𝓝 L) := by
      rw [show P = Q from funext hPQ]
      exact hQconv
    have hL0 : 0 < L := lt_of_le_of_lt hK0 hKL'
    have hFP : Tendsto (fun t => F (P t)) atTop (𝓝 (F L)) :=
      ((hFcont.continuousAt (Ioi_mem_nhds hL0)).tendsto).comp hPconv
    have hP1 : Tendsto (fun t => P (t + 1)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hPconv
    have hle : L ≤ F L := le_of_tendsto_of_tendsto' hP1 hFP hPstep
    have hlt : F L < L := apply_lt_of_largest_fixedPoint_lt hFmono hFcont hFlim hK0 hKmax hKL'
    linarith
  rw [hLK] at hQconv
  have hev : ∀ ε > 0, ∃ N, ∀ t, N ≤ t → Q t < K + ε := fun ε hε =>
    eventually_atTop.mp (hQconv.eventually (gt_mem_nhds (by linarith)))
  -- Herbivore extinction when `a * K < 1`.
  have hext : a * K < 1 → Tendsto H atTop (𝓝 0) ∧
      Tendsto (fun t => P (t + 1) - F (P t)) atTop (𝓝 0) := by
    intro haK
    set ε := (1 - a * K) / (2 * a) with hε_def
    have hε : 0 < ε := div_pos (by linarith) (by linarith)
    have hq1 : a * (K + ε) < 1 := by
      have : a * ε = (1 - a * K) / 2 := by
        rw [hε_def]
        field_simp
      nlinarith
    have hq0 : 0 ≤ a * (K + ε) := mul_nonneg ha.le (by linarith)
    obtain ⟨N, hN⟩ := hev ε hε
    have hHlim : Tendsto H atTop (𝓝 0) := by
      refine tendsto_zero_of_le_mul (fun t => (hnn t).2) hq0 hq1 (T := N) fun t ht => ?_
      have haH : 0 ≤ a * H t := mul_nonneg ha.le (hnn t).2
      have hfood_lt : food t ≤ K + ε := ((hfood_le t).trans (hN t ht).le)
      rw [hH t]
      calc food t * (1 - Real.exp (-(a * H t))) ≤ food t * (a * H t) :=
            mul_le_mul_of_nonneg_left (hone_sub _) (hfood_nn t)
        _ ≤ (K + ε) * (a * H t) := mul_le_mul_of_nonneg_right hfood_lt haH
        _ = a * (K + ε) * H t := by ring
    refine ⟨hHlim, ?_⟩
    have hgap : ∀ t, 0 ≤ F (P t) - P (t + 1) ∧ F (P t) - P (t + 1) ≤ Q 0 * (a * H t) := by
      intro t
      have haH : 0 ≤ a * H t := mul_nonneg ha.le (hnn t).2
      have hFP0 : 0 ≤ F (P t) := hFnn _ (hnn t).1
      have heq : F (P t) - P (t + 1) = F (P t) * (1 - Real.exp (-(a * H t))) := by
        rw [hP t]
        ring
      have hFQ : F (P t) ≤ Q 0 := (hFle _ (hnn t).1).trans (hQanti (Nat.zero_le t))
      refine ⟨?_, ?_⟩
      · rw [heq]
        exact mul_nonneg hFP0 (by linarith [hexp_le _ haH])
      · rw [heq]
        calc F (P t) * (1 - Real.exp (-(a * H t))) ≤ F (P t) * (a * H t) :=
              mul_le_mul_of_nonneg_left (hone_sub _) hFP0
          _ ≤ Q 0 * (a * H t) := mul_le_mul_of_nonneg_right hFQ haH
    have hbound : Tendsto (fun t => Q 0 * (a * H t)) atTop (𝓝 0) := by
      simpa using (hHlim.const_mul a).const_mul (Q 0)
    have hsq : Tendsto (fun t => F (P t) - P (t + 1)) atTop (𝓝 0) :=
      squeeze_zero (fun t => (hgap t).1) (fun t => (hgap t).2) hbound
    simpa using hsq.neg
  refine ⟨fun ε hε => ?_, hext, fun hK0' => ?_⟩
  · -- Dissipativity.
    obtain ⟨N, hN⟩ := hev ε hε
    refine eventually_atTop.mpr ⟨N + 1, fun t ht => ⟨?_, ?_⟩⟩
    · exact (le_max_left _ _).trans (hN t (by omega)).le
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      exact (hHstep s).trans ((hfood_le s).trans (hN s (by omega)).le)
  · -- Global asymptotic stability of the origin when `K = 0`.
    have hHlim := (hext (by rw [hK0', mul_zero]; exact one_pos)).1
    have hQK : ∀ t, Q t = P t := fun t => by
      simp only [hQ_def, hK0']
      exact max_eq_left (hnn t).1
    have hPlim : Tendsto P atTop (𝓝 0) := by
      have := hQconv
      rw [hK0'] at this
      exact this.congr hQK
    refine ⟨hPlim, hHlim, fun t => ?_⟩
    have hPle : ∀ s, P s ≤ P 0 := fun s => by
      rw [← hQK s, ← hQK 0]
      exact hQanti (Nat.zero_le s)
    rcases t with _ | s
    · exact le_rfl
    · refine max_le ((hPle _).trans (le_max_left _ _)) ?_
      calc H (s + 1) ≤ food s := hHstep s
        _ ≤ Q s := hfood_le s
        _ = P s := hQK s
        _ ≤ P 0 := hPle s
        _ ≤ max (P 0) (H 0) := le_max_left _ _

end Domains.Biology.Ecology.PlantHerbivoreMaps
