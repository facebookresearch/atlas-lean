/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNLLN
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Integral feedback from intein-charge conservation

The feedback condition applies to both concentrations and molecule counts. For the
deterministic reaction equation, the charge integrates an affine function of the output.
Every convergent trajectory has the same positive limiting output for fixed charges,
setpoint rates and sensing coefficients.
-/

public section

namespace Biology.InteinFeedback

open Filter Topology Set
open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNLLN

variable {l m r : ℕ}

/-- **Intein feedback in a reaction network.** The plant has $l+1$ species, with input the
first and output the last, and the controller has $m$ species. Their active C- and N-terminal
segment counts are $c_i,n_i$ and their charges are $q_i=c_i-n_i$. The first $m$ reactions
create one controller molecule each from the empty complex at rates $\mu_i+\theta_i x_L$,
where $x_L$ is the output. Both coefficient vectors are nonnegative and their dot products
with $q$ have opposite strict signs. Each of the other $r$ reactions conserves controller
charge. Plant reactions leave the controller unchanged and depend only on plant levels;
controller reactions can change only the input among plant species and can sense only the
output. There is no separate dilution term. Rates are evaluated on nonnegative states;
`value` reads a concentration or a count as a real number.

Source: S. Anastassov, M. Filo, C. H. Chang and M. Khammash, *A cybergenetic framework for
engineering intein-mediated integral feedback control systems*, Nat Commun (2023),
Eqs. (1)–(3) and Fig. 2 (not read; unverified). -/
structure IsInteinFeedback {A : Type*} [Zero A] [LE A] (value : A → ℝ)
    (G : ReactionNetwork (Fin (l + 1) ⊕ Fin m) (Fin m ⊕ Fin r))
    (v : Fin m ⊕ Fin r → (Fin (l + 1) ⊕ Fin m → A) → ℝ)
    (c n : Fin m → ℕ) (q μ θ : Fin m → ℝ) : Prop where
  charge : ∀ i, q i = (c i : ℝ) - n i
  reference_nonneg : 0 ≤ μ
  sensing_nonneg : 0 ≤ θ
  opposite : (q ⬝ᵥ μ) * (q ⬝ᵥ θ) < 0
  nonneg : ∀ j x, 0 ≤ x → 0 ≤ v j x
  source : ∀ i, G.src (.inl i) = 0
  product : ∀ i, G.prod (.inl i) = Pi.single (.inr i) 1
  rate : ∀ i x, 0 ≤ x → v (.inl i) x = μ i + θ i * value (x (.inl (Fin.last l)))
  conserve : ∀ j, q ⬝ᵥ (fun i => reactionVector G (.inr j) (.inr i)) = 0
  ports : ∀ j,
    ((∀ i, reactionVector G (.inr j) (.inr i) = 0) ∧
      ∀ x y, 0 ≤ x → 0 ≤ y → (∀ i, x (.inl i) = y (.inl i)) → v (.inr j) x = v (.inr j) y) ∨
    ((∀ i, i ≠ 0 → reactionVector G (.inr j) (.inl i) = 0) ∧
      ∀ x y, 0 ≤ x → 0 ≤ y → (∀ i, x (.inr i) = y (.inr i)) →
        x (.inl (Fin.last l)) = y (.inl (Fin.last l)) → v (.inr j) x = v (.inr j) y)

variable {G : ReactionNetwork (Fin (l + 1) ⊕ Fin m) (Fin m ⊕ Fin r)}
  {v : Fin m ⊕ Fin r → (Fin (l + 1) ⊕ Fin m → ℝ) → ℝ}
  {c n : Fin m → ℕ} {q μ θ : Fin m → ℝ} {x : ℝ → Fin (l + 1) ⊕ Fin m → ℝ}

private theorem charge_derivative (h : IsInteinFeedback id G v c n q μ θ)
    (hx : IsSolution G v x) {t : ℝ} (ht : 0 ≤ t) (hn : 0 ≤ x t) :
    HasDerivAt (fun s => q ⬝ᵥ (fun i => x s (.inr i)))
      (q ⬝ᵥ μ + (q ⬝ᵥ θ) * x t (.inl (Fin.last l))) t := by
  have hs (j : Fin m) : q ⬝ᵥ (fun i => reactionVector G (.inl j) (.inr i)) = q j := by
    simp [dotProduct, reactionVector, h.source, h.product, Pi.single_apply]
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hx.hasDerivAt t ht (.inr i)).const_mul (q i)).congr_deriv ?_
  calc
    _ = ∑ j, v j (x t) * (q ⬝ᵥ (fun i => reactionVector G j (.inr i))) := by
      simp only [dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_left_comm ..
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp only [hs, h.conserve, mul_zero, Finset.sum_const_zero, add_zero, h.rate _ _ hn, id_eq]
      simp only [dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

private theorem limit_derivative_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (g t) t)
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) : b = 0 := by
  -- On each late unit interval a derivative equals the increment over that interval.
  have hi : Tendsto (fun t => f (t + 1) - f t) atTop (𝓝 b) := by
    intro U hU
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hg.eventually hU)
    change ∀ᶠ t in atTop, f (t + 1) - f t ∈ U
    filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f g (show t < t + 1 by linarith)
      (fun s hs => (hd s (ht0.trans hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => hd s (ht0.trans hs.1.le))
    simpa [he] using hT u (ht.trans hu.1.le)
  have hi' : Tendsto (fun t => f (t + 1) - f t) atTop (𝓝 (a - a)) :=
    (hf.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hf
  exact (tendsto_nhds_unique hi hi').trans (sub_self a)

/-- **Intein-charge integration and deterministic perfect adaptation.** For an intein feedback
network with charge vector $q$ and coefficients $\mu,\theta$, let $(x,z)$ be a nonnegative
solution of the reaction equation for $t\ge 0$, with plant output $x_L$ and controller state
$z$. At every such time the change in $q^\top z$ from time zero is the integral of
$q^\top\mu+(q^\top\theta)x_L$. If the whole trajectory converges to a finite limit, then
$x_L$ tends to $-q^\top\mu/(q^\top\theta)>0$. The other reaction rates are arbitrary subject
to the feedback conditions, so the conclusion applies for every choice of plant parameters
and constant disturbance preserving those conditions.

Source: S. Anastassov, M. Filo, C. H. Chang and M. Khammash, *A cybergenetic framework for
engineering intein-mediated integral feedback control systems*, Nat Commun (2023),
Theorem 1, Eqs. (1)–(3) and Remarks 1.1–1.2 (not read; unverified). -/
theorem deterministic_adaptation (h : IsInteinFeedback id G v c n q μ θ)
    (hx : IsSolution G v x) (hn : ∀ t, 0 ≤ t → 0 ≤ x t) :
    (∀ t : ℝ, 0 ≤ t → q ⬝ᵥ (fun i => x t (.inr i)) = q ⬝ᵥ (fun i => x 0 (.inr i)) +
      ∫ s in (0 : ℝ)..t, q ⬝ᵥ μ + (q ⬝ᵥ θ) * x s (.inl (Fin.last l))) ∧
    (∀ y, Tendsto x atTop (𝓝 y) →
      Tendsto (fun t => x t (.inl (Fin.last l))) atTop (𝓝 (-(q ⬝ᵥ μ) / (q ⬝ᵥ θ))) ∧
      0 < -(q ⬝ᵥ μ) / (q ⬝ᵥ θ)) := by
  have hd := fun t ht => charge_derivative h hx ht (hn t ht)
  constructor
  · intro t ht
    have hc : ContinuousOn (fun s => x s (.inl (Fin.last l))) (Icc 0 t) :=
      (continuousOn_pi.mp hx.continuousOn _).mono Icc_subset_Ici_self
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hd s (by rw [uIcc_of_le ht] at hs; exact hs.1))
      ((continuousOn_const.add (continuousOn_const.mul hc)).intervalIntegrable_of_Icc ht)]
    exact (add_sub_cancel ..).symm
  · intro y hy
    have ho := tendsto_pi_nhds.mp hy (.inl (Fin.last l))
    have hz : Tendsto (fun t => q ⬝ᵥ (fun i => x t (.inr i))) atTop
        (𝓝 (q ⬝ᵥ (fun i => y (.inr i)))) :=
      tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp hy (.inr i)).const_mul (q i)
    have he := limit_derivative_zero hd hz
      (tendsto_const_nhds.add (ho.const_mul (q ⬝ᵥ θ)))
    have hθ : q ⬝ᵥ θ ≠ 0 := right_ne_zero_of_mul (ne_of_lt h.opposite)
    have heq : y (.inl (Fin.last l)) = -(q ⬝ᵥ μ) / (q ⬝ᵥ θ) := by
      rw [eq_div_iff hθ, mul_comm]
      exact eq_neg_of_add_eq_zero_right he
    refine ⟨heq ▸ ho, ?_⟩
    rcases mul_neg_iff.mp h.opposite with ⟨hp, hm⟩ | ⟨hm, hp⟩
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos hp) hm
    · exact div_pos (neg_pos.mpr hm) hp

end Biology.InteinFeedback
