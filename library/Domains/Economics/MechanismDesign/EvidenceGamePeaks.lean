/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MechanismDesign.EvidenceGames
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Algebra.Order.Field

/-!
# Peaks of mixtures in evidence games

In an evidence game, the principal's payoff `h_q x = ∑ t, q t * h t x` under every belief `q` is
single-peaked, with peak `v q`. Hart, Kremer and Perry note that the peak of a mixture of beliefs
lies between the peaks of the beliefs mixed, so that every peak lies between the least and the
greatest peak `v t` of a type, and rewards outside that interval are strictly worse for the
principal than its nearer endpoint, whatever the type; and that the peak depends continuously on
the belief.

## Main results

* `EvidenceGame.value_mix_between_and_continuousOn`: the in-betweenness of the peaks, the interval
  of rewards, and the continuity of the peak.

## Implementation notes

* The derivative of `h_q` is `∑ t, q t * h t'`, linear in `q`. For a single-peaked function, a
  point lies below the peak exactly when the derivative is positive there, and above it exactly
  when the derivative is negative there. Both the in-betweenness and the continuity follow: the
  source derives the continuity from the Maximum Theorem.
* The interval's endpoints are the infimum and the supremum of the peaks of the types over the
  finite nonempty set of types, which are their minimum and maximum, and likewise for a finite
  family of beliefs.

## References

* S. Hart, I. Kremer and M. Perry, *Evidence games: truth and commitment*, American Economic
  Review 107(3) (2017), 690–713, https://doi.org/10.1257/aer.20150913; the published version, as
  posted by S. Hart (the version read): Section III.A (p. 698), the in-betweenness property of the
  peaks and (1), and Appendix A (p. 706), the continuity of the peak in the proof of
  Proposition 1.
-/

@[expose] public section

open Finset Filter Topology MathlibExt.Probability.FiniteDist
  MathlibExt.Analysis.Calculus.SinglePeaked

namespace Domains.Economics.MechanismDesign.EvidenceGames

namespace EvidenceGame

variable {T : Type*} [Fintype T] (G : EvidenceGame T)

/-! ### Single-peaked functions -/

-- A point lies below the peak of a single-peaked function exactly when the derivative is
-- positive there.
private theorem lt_peak_iff {f : ℝ → ℝ} (hf : IsSinglePeaked f) {x : ℝ} :
    x < peak f ↔ 0 < deriv f x := by
  obtain ⟨h0, hlt, hgt⟩ := peak_spec hf
  refine ⟨hlt x, fun h => ?_⟩
  by_contra hx
  rcases (not_lt.1 hx).lt_or_eq with hx | hx
  · exact absurd h (not_lt.2 (hgt x hx).le)
  · rw [← hx, h0] at h
    exact lt_irrefl 0 h

-- A point lies above the peak of a single-peaked function exactly when the derivative is
-- negative there.
private theorem peak_lt_iff {f : ℝ → ℝ} (hf : IsSinglePeaked f) {x : ℝ} :
    peak f < x ↔ deriv f x < 0 := by
  obtain ⟨h0, hlt, hgt⟩ := peak_spec hf
  refine ⟨hgt x, fun h => ?_⟩
  by_contra hx
  rcases (not_lt.1 hx).lt_or_eq with hx | hx
  · exact absurd h (not_lt.2 (hlt x hx).le)
  · rw [hx, h0] at h
    exact lt_irrefl 0 h

-- A single-peaked function is strictly increasing up to its peak.
private theorem strictMonoOn_Iic_peak {f : ℝ → ℝ} (hf : IsSinglePeaked f) :
    StrictMonoOn f (Set.Iic (peak f)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) hf.1.continuous.continuousOn fun y hy => by
    rw [interior_Iic] at hy
    exact (peak_spec hf).2.1 y hy

-- A single-peaked function is strictly decreasing from its peak.
private theorem strictAntiOn_Ici_peak {f : ℝ → ℝ} (hf : IsSinglePeaked f) :
    StrictAntiOn f (Set.Ici (peak f)) :=
  strictAntiOn_of_deriv_neg (convex_Ici _) hf.1.continuous.continuousOn fun y hy => by
    rw [interior_Ici] at hy
    exact (peak_spec hf).2.2 y hy

/-! ### The principal's payoffs -/

-- The derivative of the principal's payoff under a belief is the average of the derivatives.
private theorem deriv_mixPayoff (q : T → ℝ) (x : ℝ) :
    deriv (G.mixPayoff q) x = ∑ t, q t * deriv (G.payoff t) x := by
  have h : G.mixPayoff q = ∑ t, fun y => q t * G.payoff t y := by
    funext y
    simp [mixPayoff]
  rw [h, deriv_sum fun t _ => ((G.differentiable_payoff t).const_mul (q t)).differentiableAt]
  exact sum_congr rfl fun t _ => deriv_const_mul _ (G.differentiable_payoff t).differentiableAt

-- The belief concentrated on a type is a probability vector.
private theorem isDist_single [DecidableEq T] (t : T) : IsDist (Pi.single t (1 : ℝ)) := by
  refine ⟨fun s => ?_, by simp⟩
  by_cases hs : s = t <;> simp [hs]

-- The principal's payoff under the belief concentrated on a type is the payoff of the type.
private theorem mixPayoff_single [DecidableEq T] (t : T) :
    G.mixPayoff (Pi.single t 1) = G.payoff t := by
  funext x
  simp [mixPayoff, Pi.single_apply]

-- The principal's payoff of each type is single-peaked, with peak the value of the type.
private theorem isSinglePeaked_payoff (t : T) : IsSinglePeaked (G.payoff t) := by
  classical
  rw [← G.mixPayoff_single t]
  exact G.isSinglePeaked_mixPayoff (isDist_single t)

private theorem typeValue_eq_peak [DecidableEq T] (t : T) :
    G.typeValue t = peak (G.payoff t) := by
  rw [typeValue, value, G.mixPayoff_single t]

/-! ### Peaks of mixtures -/

-- The peak of a convex combination of probability vectors lies between their peaks.
private theorem value_mix_between {n : ℕ} (lam : Fin n → ℝ) (qs : Fin n → T → ℝ)
    (hlam : ∀ i, 0 < lam i) (hsum : ∑ i, lam i = 1) (hqs : ∀ i, IsDist (qs i)) :
    (⨅ i, G.value (qs i)) ≤ G.value (fun t => ∑ i, lam i * qs i t) ∧
      G.value (fun t => ∑ i, lam i * qs i t) ≤ ⨆ i, G.value (qs i) := by
  set q : T → ℝ := fun t => ∑ i, lam i * qs i t with hq
  have hne : (univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hsum
    exact zero_ne_one hsum
  have hqd : IsDist q := by
    refine ⟨fun t => sum_nonneg fun i _ => mul_nonneg (hlam i).le ((hqs i).1 t), ?_⟩
    simp only [hq]
    rw [sum_comm]
    simp_rw [← mul_sum, (hqs _).2, mul_one]
    exact hsum
  have hderiv : ∀ x, deriv (G.mixPayoff q) x = ∑ i, lam i * deriv (G.mixPayoff (qs i)) x := by
    intro x
    simp_rw [deriv_mixPayoff, hq, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring
  have hsp := G.isSinglePeaked_mixPayoff hqd
  have hv0 : deriv (G.mixPayoff q) (G.value q) = 0 := (peak_spec hsp).1
  have hbdd : BddBelow (Set.range fun i => G.value (qs i)) := (Set.finite_range _).bddBelow
  have hbdd' : BddAbove (Set.range fun i => G.value (qs i)) := (Set.finite_range _).bddAbove
  constructor
  · by_contra h
    have hpos : 0 < deriv (G.mixPayoff q) (G.value q) := by
      rw [hderiv]
      refine sum_pos (fun i _ => mul_pos (hlam i) ?_) hne
      refine (lt_peak_iff (G.isSinglePeaked_mixPayoff (hqs i))).1 ?_
      exact lt_of_lt_of_le (not_le.1 h) (ciInf_le hbdd i)
    rw [hv0] at hpos
    exact lt_irrefl 0 hpos
  · by_contra h
    have hneg : deriv (G.mixPayoff q) (G.value q) < 0 := by
      rw [hderiv]
      refine sum_neg (fun i _ => mul_neg_of_pos_of_neg (hlam i) ?_) hne
      refine (peak_lt_iff (G.isSinglePeaked_mixPayoff (hqs i))).1 ?_
      exact lt_of_le_of_lt (le_ciSup hbdd' i) (not_le.1 h)
    rw [hv0] at hneg
    exact lt_irrefl 0 hneg

-- Every peak lies between the least and the greatest peak of a type.
private theorem value_between_typeValue [DecidableEq T] {q : T → ℝ} (hq : IsDist q) :
    (⨅ t, G.typeValue t) ≤ G.value q ∧ G.value q ≤ ⨆ t, G.typeValue t := by
  have hsp := G.isSinglePeaked_mixPayoff hq
  have hv0 : deriv (G.mixPayoff q) (G.value q) = 0 := (peak_spec hsp).1
  have hbdd : BddBelow (Set.range fun t => G.typeValue t) := (Set.finite_range _).bddBelow
  have hbdd' : BddAbove (Set.range fun t => G.typeValue t) := (Set.finite_range _).bddAbove
  obtain ⟨s, hs⟩ : ∃ s, 0 < q s := by
    by_contra h
    push Not at h
    have : ∑ t, q t ≤ 0 := sum_nonpos fun t _ => h t
    rw [hq.2] at this
    exact absurd this (by norm_num)
  constructor
  · by_contra h
    have hpos : 0 < deriv (G.mixPayoff q) (G.value q) := by
      rw [deriv_mixPayoff]
      have hd : ∀ t, 0 < deriv (G.payoff t) (G.value q) := fun t => by
        refine (lt_peak_iff (G.isSinglePeaked_payoff t)).1 ?_
        rw [← G.typeValue_eq_peak t]
        exact lt_of_lt_of_le (not_le.1 h) (ciInf_le hbdd t)
      exact sum_pos' (fun t _ => mul_nonneg (hq.1 t) (hd t).le) ⟨s, mem_univ s, mul_pos hs (hd s)⟩
    rw [hv0] at hpos
    exact lt_irrefl 0 hpos
  · by_contra h
    have hneg : deriv (G.mixPayoff q) (G.value q) < 0 := by
      rw [deriv_mixPayoff]
      have hd : ∀ t, deriv (G.payoff t) (G.value q) < 0 := fun t => by
        refine (peak_lt_iff (G.isSinglePeaked_payoff t)).1 ?_
        rw [← G.typeValue_eq_peak t]
        exact lt_of_le_of_lt (le_ciSup hbdd' t) (not_le.1 h)
      exact sum_neg' (fun t _ => mul_nonpos_of_nonneg_of_nonpos (hq.1 t) (hd t).le)
        ⟨s, mem_univ s, mul_neg_of_pos_of_neg hs (hd s)⟩
    rw [hv0] at hneg
    exact lt_irrefl 0 hneg

-- The peak depends continuously on the probability vector.
private theorem continuousOn_value : ContinuousOn G.value {q | IsDist q} := by
  intro q₀ hq₀
  have hsp₀ := G.isSinglePeaked_mixPayoff hq₀
  have hcont : ∀ x, Continuous fun q : T → ℝ => ∑ t, q t * deriv (G.payoff t) x := fun x =>
    continuous_finsetSum _ fun t _ => (continuous_apply t).mul continuous_const
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a ha
    have h0 : 0 < ∑ t, q₀ t * deriv (G.payoff t) a := by
      rw [← deriv_mixPayoff]
      exact (lt_peak_iff hsp₀).1 ha
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((hcont a).continuousAt.eventually (lt_mem_nhds h0)), self_mem_nhdsWithin] with q hq hqd
    refine (lt_peak_iff (G.isSinglePeaked_mixPayoff hqd)).2 ?_
    rw [deriv_mixPayoff]
    exact hq
  · intro b hb
    have h0 : ∑ t, q₀ t * deriv (G.payoff t) b < 0 := by
      rw [← deriv_mixPayoff]
      exact (peak_lt_iff hsp₀).1 hb
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((hcont b).continuousAt.eventually (gt_mem_nhds h0)), self_mem_nhdsWithin] with q hq hqd
    refine (peak_lt_iff (G.isSinglePeaked_mixPayoff hqd)).2 ?_
    rw [deriv_mixPayoff]
    exact hq

/-! ### The three items -/

/-- **Peaks of mixtures of single-peaked utilities lie between the peaks.** Let a finite set $T$ of
types carry the principal's payoffs $h_t(x)$ from rewarding type $t$ with $x \in \mathbb{R}$, and
for a vector $q = (q_t)_{t \in T}$ write $h_q(x) = \sum_{t \in T} q_t h_t(x)$. A function
$f : \mathbb{R} \to \mathbb{R}$ is single-peaked if it is differentiable and some point $v$ has
$f'(v) = 0$, $f'(x) > 0$ for $x < v$ and $f'(x) < 0$ for $x > v$; then $v$ is the peak of $f$.
Let $\Delta(T)$ be the set of probability vectors on $T$ and assume (SP): $h_q$ is single-peaked
for every $q \in \Delta(T)$. Write $v(q)$ for the peak of $h_q$ and $v(t)$ for the peak of $h_t$,
which is $h_q$ for the vector $q$ with $q_t = 1$ and zeros elsewhere. Then:

1. if $q = \sum_{i=1}^n \lambda_i q_i$ with $\lambda_i > 0$, $\sum_{i=1}^n \lambda_i = 1$ and
   $q_1, \ldots, q_n \in \Delta(T)$, then $\min_i v(q_i) \le v(q) \le \max_i v(q_i)$;
2. with $x_0 = \min_{t \in T} v(t)$ and $x_1 = \max_{t \in T} v(t)$, every $v(q)$ with
   $q \in \Delta(T)$ lies in $X = [x_0, x_1]$, and replacing a reward outside $X$ by the nearer
   endpoint raises every $h_t$: $h_t(x) < h_t(x_0)$ for every $x < x_0$, and
   $h_t(x) < h_t(x_1)$ for every $x > x_1$;
3. $q \mapsto v(q)$ is continuous on $\Delta(T)$.

Source: S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
Review* 107(3) (2017), 690–713, the published version, as posted by S. Hart (the version read):
the in-betweenness property of the peaks, with (1), and the restriction of the rewards to $X$, a
reward below $x_0$ or above $x_1$ being worse for the principal than $x_0$ or $x_1$ (Section III.A,
p. 698), and the continuity of $v$, used in the proof of Proposition 1 (Appendix A, p. 706), where
it is derived from the Maximum Theorem; these are stated there for a finite set of types and
differentiable payoffs $h_t$ satisfying (SP). -/
theorem value_mix_between_and_continuousOn [DecidableEq T] :
    (∀ (n : ℕ) (lam : Fin n → ℝ) (qs : Fin n → T → ℝ), (∀ i, 0 < lam i) → ∑ i, lam i = 1 →
      (∀ i, IsDist (qs i)) →
        (⨅ i, G.value (qs i)) ≤ G.value (fun t => ∑ i, lam i * qs i t) ∧
          G.value (fun t => ∑ i, lam i * qs i t) ≤ ⨆ i, G.value (qs i)) ∧
    (∀ q : T → ℝ, IsDist q →
      (⨅ t, G.typeValue t) ≤ G.value q ∧ G.value q ≤ ⨆ t, G.typeValue t) ∧
    (∀ t x, x < ⨅ s, G.typeValue s → G.payoff t x < G.payoff t (⨅ s, G.typeValue s)) ∧
    (∀ t x, ⨆ s, G.typeValue s < x → G.payoff t x < G.payoff t (⨆ s, G.typeValue s)) ∧
    ContinuousOn G.value {q | IsDist q} := by
  have hbdd : BddBelow (Set.range fun t => G.typeValue t) := (Set.finite_range _).bddBelow
  have hbdd' : BddAbove (Set.range fun t => G.typeValue t) := (Set.finite_range _).bddAbove
  refine ⟨fun n lam qs hlam hsum hqs => G.value_mix_between lam qs hlam hsum hqs,
    fun q hq => G.value_between_typeValue hq, fun t x hx => ?_, fun t x hx => ?_,
    G.continuousOn_value⟩
  · have hle : (⨅ s, G.typeValue s) ≤ peak (G.payoff t) := by
      rw [← G.typeValue_eq_peak t]
      exact ciInf_le hbdd t
    exact strictMonoOn_Iic_peak (G.isSinglePeaked_payoff t) (Set.mem_Iic.2 (hx.le.trans hle))
      (Set.mem_Iic.2 hle) hx
  · have hle : peak (G.payoff t) ≤ ⨆ s, G.typeValue s := by
      rw [← G.typeValue_eq_peak t]
      exact le_ciSup hbdd' t
    exact strictAntiOn_Ici_peak (G.isSinglePeaked_payoff t) (Set.mem_Ici.2 hle)
      (Set.mem_Ici.2 (hle.trans hx.le)) hx

end EvidenceGame

end Domains.Economics.MechanismDesign.EvidenceGames
