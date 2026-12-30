/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.OnlineGradientDescent
public import MathlibExt.Analysis.InnerProductSpace.ConvexProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
import MathlibExt.Analysis.Convex.GradientDescent
import MathlibExt.Analysis.Convex.ConstrainedOptimization
import Mathlib.Algebra.Order.Chebyshev

/-!
# Online gradient descent when only the value of the loss is observed

In online convex optimization with bandit feedback the learner chooses a point in each round and
observes only the value of the loss at that point, not its gradient. A step of size $\delta$ along a
random coordinate direction still gives an estimate of the gradient, and projected online gradient
descent on these estimates has small expected regret when the losses are smooth. This file proves
the bound $D^2/(2\eta) + \eta n d^2 F^2/(2\delta^2) + n\beta\delta(\sqrt d\, D + 2\delta)/4$ on the
expected regret over $n$ rounds in dimension $d$, against an adversary that may adapt to the past
probes, and the bound $D(nd)^{3/4}\sqrt{\beta F} + 2F\sqrt{nd}$ for tuned parameters.

## Main results

* `bandit_gradient_descent`: the bound for every probe size and step size, and the bound for the
  tuned ones.

## Implementation notes

The probes are pairs of a coordinate and a sign (`probe`), the randomness is a sequence
`ω : Fin n → Fin d × Bool` of probes, and the expectation is the average over all such sequences.
The iterates (`banditIter`) are projected online gradient descent (`ogdIter`) on the estimates,
with the nearest-point projection on a closed convex set (`convexProjection`).

* The iterate of round $t$ depends only on the probes of the earlier rounds, by induction on $t$. So
  the average over all sequences of probes can first be taken over the probe of round $t$, the
  others fixed:
  $2d \sum_\omega G(\omega) = \sum_\omega \sum_c G(\omega \text{ with } \omega_t := c)$.
* Over the $2d$ probes of a round, at the point $x$: by convexity and the descent lemma,
  $f(x \pm \delta e_i) - f(x) \mp \delta \partial_i f(x)$ lies in $[0, \beta\delta^2/2]$. So the
  average of $f(x + \delta u) - f(x)$ is at most $\beta\delta^2/2$, the averaged estimate
  $\sum_i e_i (f(x + \delta e_i) - f(x - \delta e_i))/(2\delta)$ is within $\beta\delta/4$ of
  $\nabla f(x)$ in each coordinate, and
  $f(x) - f(x^\ast) \le \langle \nabla f(x), x - x^\ast \rangle$. With
  $\sum_i |v_i| \le \sqrt d\, \|v\|$ this bounds the loss at the played point minus the loss at
  $x^\ast$ by the linear loss $\langle g_t, x_t - x^\ast \rangle$ plus
  $\beta\delta(\sqrt d\, D + 2\delta)/4$, on average.
* Along every sequence of probes, the regret bound of projected online gradient descent
  (`ogd_regret`) for the linear losses $x \mapsto \langle g_t, x - x^\ast \rangle$, with
  $\|g_t\| \le dF/\delta$, bounds the sum of these linear losses by
  $D^2/(2\eta) + \eta n d^2 F^2/(2\delta^2)$.

Rounds are counted from $0$ in Lean and from $1$ in the docstrings.

## References

* A. D. Flaxman, A. T. Kalai and H. B. McMahan, *Online Convex Optimization in the Bandit Setting:
  Gradient Descent without a Gradient*, Proceedings of the Sixteenth Annual ACM-SIAM Symposium on
  Discrete Algorithms (SODA 2005) (not read; unverified)
-/

@[expose] public section

open Finset MathlibExt.Analysis.InnerProductSpace.ConvexProjection
open scoped NNReal

namespace Cslib.MachineLearning.BanditConvexOptimization

variable {d n : ℕ}

/-! ### Probes -/

section Probe

-- The probe of a coordinate `i` and a sign: the vector `e_i` or `-e_i`.
@[nolint docBlame]
noncomputable def probe (c : Fin d × Bool) : EuclideanSpace ℝ (Fin d) :=
  (if c.2 then (1 : ℝ) else -1) • EuclideanSpace.single c.1 1

-- The sign of a probe.
private def sgn (b : Bool) : ℝ := if b then 1 else -1

private theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

private theorem sum_sgn : ∑ b : Bool, sgn b = 0 := by simp [sgn]

private theorem norm_probe (c : Fin d × Bool) : ‖probe c‖ = 1 := by
  have h1 : ‖EuclideanSpace.single c.1 (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp
  rw [probe, norm_smul, h1]
  cases c.2 <;> simp

private theorem inner_probe (c : Fin d × Bool) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (probe c) v = sgn c.2 * v c.1 := by
  rw [probe, inner_smul_left, EuclideanSpace.inner_single_left]
  simp [sgn]

private theorem inner_probe_right (c : Fin d × Bool) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v (probe c) = sgn c.2 * v c.1 := by
  rw [real_inner_comm, inner_probe]

end Probe

/-! ### One round -/

section Round

variable {β : ℝ≥0}

-- The estimate `(d / δ) φ(x + δ u) u` of the gradient of `φ` at `x` from the probe `u`.
@[nolint docBlame]
noncomputable def probeEstimate (δ : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin d × Bool)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) / δ * φ (x + δ • probe c)) • probe c

-- `∑ᵢ |vᵢ| ≤ √d ‖v‖`.
private theorem sum_abs_le (v : EuclideanSpace ℝ (Fin d)) : ∑ i, |v i| ≤ √d * ‖v‖ := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |v i|)
  rw [card_univ, Fintype.card_fin] at h
  have hn : ‖v‖ ^ 2 = ∑ i, |v i| ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Real.norm_eq_abs]
  have h0 : 0 ≤ ∑ i, |v i| := sum_nonneg fun i _ => abs_nonneg _
  calc ∑ i, |v i| = √((∑ i, |v i|) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ √(d * ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by rw [hn]; exact h)
    _ = √d * ‖v‖ := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg v)]

private theorem inner_eq_sum (u v : EuclideanSpace ℝ (Fin d)) : inner ℝ u v = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

-- In one round, averaged over the probe, the loss at the played point minus the loss at `xs`
-- exceeds the estimated linear loss by at most `β δ (√d D + 2 δ) / 4`.
private theorem round_le {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (hdiff : Differentiable ℝ φ) (hsmooth : LipschitzWith β (gradient φ)) {δ : ℝ} (hδ : 0 < δ)
    (x xs : EuclideanSpace ℝ (Fin d)) {D : ℝ} (hxD : ‖x - xs‖ ≤ D) :
    ∑ c, (φ (x + δ • probe c) - φ xs - inner ℝ (probeEstimate δ φ c x) (x - xs)) ≤
      2 * d * (β * δ * (√d * D + 2 * δ) / 4) := by
  set g := gradient φ x with hg
  set v := x - xs with hv
  set κ : ℝ := d / δ with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (Nat.cast_nonneg d) hδ.le
  have hκδ : κ * δ = d := div_mul_cancel₀ _ hδ.ne'
  -- the first-order and second-order bounds along a probe
  have hA : ∀ c : Fin d × Bool, 0 ≤ φ (x + δ • probe c) - φ x - δ * (sgn c.2 * g c.1) ∧
      φ (x + δ • probe c) - φ x - δ * (sgn c.2 * g c.1) ≤ β * δ ^ 2 / 2 := by
    intro c
    have hin : inner ℝ g (δ • probe c) = δ * (sgn c.2 * g c.1) := by
      rw [real_inner_smul_right, inner_probe_right]
    have hn : ‖δ • probe c‖ = δ := by rw [norm_smul, norm_probe, mul_one, Real.norm_of_nonneg hδ.le]
    constructor
    · have h := MathlibExt.Analysis.Convex.ConstrainedOptimization.add_inner_gradient_sub_le
        hconv (Set.mem_univ x) (Set.mem_univ (x + δ • probe c)) (hdiff x)
      rw [add_sub_cancel_left, ← hg, hin] at h
      have h' : φ x + δ * (sgn c.2 * g c.1) ≤ φ (x + δ • probe c) := h
      linarith
    · have h := MetaMathlibExt.gradientDescent_descent_lemma β.coe_nonneg hdiff hsmooth x
        (δ • probe c)
      rw [← hg, hin, hn] at h
      have h' : φ (x + δ • probe c) ≤ φ x + δ * (sgn c.2 * g c.1) + β * δ ^ 2 / 2 := by
        convert h using 2
        ring
      linarith
  have hfo : φ x - φ xs ≤ ∑ i, g i * v i := by
    have h := MathlibExt.Analysis.Convex.ConstrainedOptimization.add_inner_gradient_sub_le
      hconv (Set.mem_univ x) (Set.mem_univ xs) (hdiff x)
    have : inner ℝ g (xs - x) = -∑ i, g i * v i := by
      rw [← neg_sub, inner_neg_right, inner_eq_sum]
    rw [← hg, this] at h
    linarith
  have hterm : ∀ c : Fin d × Bool, φ (x + δ • probe c) - φ xs - inner ℝ (probeEstimate δ φ c x) v =
      φ (x + δ • probe c) - φ xs - κ * φ (x + δ • probe c) * (sgn c.2 * v c.1) := by
    intro c
    rw [probeEstimate, real_inner_smul_left, inner_probe]
  have hpair : ∀ i : Fin d,
      (φ (x + δ • probe (i, true)) - φ xs - inner ℝ (probeEstimate δ φ (i, true) x) v) +
        (φ (x + δ • probe (i, false)) - φ xs - inner ℝ (probeEstimate δ φ (i, false) x) v) ≤
      β * δ ^ 2 + κ * (|v i| * (β * δ ^ 2 / 2)) + 2 * (φ x - φ xs) - 2 * d * (g i * v i) := by
    intro i
    rw [hterm, hterm]
    obtain ⟨ht0, ht1⟩ := hA (i, true)
    obtain ⟨hf0, hf1⟩ := hA (i, false)
    simp only [sgn, ite_true, Bool.false_eq_true, ite_false] at ht0 ht1 hf0 hf1 ⊢
    set Pt := φ (x + δ • probe (i, true))
    set Pf := φ (x + δ • probe (i, false))
    have hb : -(v i * ((Pt - φ x - δ * g i) - (Pf - φ x + δ * g i))) ≤
        |v i| * (β * δ ^ 2 / 2) := by
      have hab : |(Pt - φ x - δ * g i) - (Pf - φ x + δ * g i)| ≤ β * δ ^ 2 / 2 := by
        rw [abs_le]
        constructor <;> nlinarith
      calc -(v i * ((Pt - φ x - δ * g i) - (Pf - φ x + δ * g i)))
          ≤ |v i * ((Pt - φ x - δ * g i) - (Pf - φ x + δ * g i))| := neg_le_abs _
        _ = |v i| * |(Pt - φ x - δ * g i) - (Pf - φ x + δ * g i)| := abs_mul _ _
        _ ≤ |v i| * (β * δ ^ 2 / 2) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    have hk := mul_le_mul_of_nonneg_left hb hκ0
    have hid : Pt - φ xs - κ * Pt * (1 * v i) + (Pf - φ xs - κ * Pf * (-1 * v i)) =
        (Pt - φ x - δ * g i) + (Pf - φ x + δ * g i) + 2 * (φ x - φ xs) - 2 * (κ * δ) * (g i * v i) +
          κ * -(v i * ((Pt - φ x - δ * g i) - (Pf - φ x + δ * g i))) := by ring
    rw [hid, hκδ]
    linarith
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  calc ∑ i, ((φ (x + δ • probe (i, true)) - φ xs - inner ℝ (probeEstimate δ φ (i, true) x) v) +
        (φ (x + δ • probe (i, false)) - φ xs - inner ℝ (probeEstimate δ φ (i, false) x) v))
      ≤ ∑ i, (β * δ ^ 2 + κ * (|v i| * (β * δ ^ 2 / 2)) + 2 * (φ x - φ xs) -
          2 * d * (g i * v i)) := sum_le_sum fun i _ => hpair i
    _ = d * (β * δ ^ 2) + κ * (β * δ ^ 2 / 2) * ∑ i, |v i| + 2 * d * (φ x - φ xs) -
          2 * d * ∑ i, g i * v i := by
        simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← mul_sum, ← sum_mul]
        ring
    _ ≤ d * (β * δ ^ 2) + κ * (β * δ ^ 2 / 2) * (√d * D) + 2 * d * (∑ i, g i * v i) -
          2 * d * ∑ i, g i * v i := by
        have h1 : ∑ i, |v i| ≤ √d * D := (sum_abs_le v).trans
          (mul_le_mul_of_nonneg_left hxD (Real.sqrt_nonneg _))
        have h2 : 0 ≤ κ * (β * δ ^ 2 / 2) := mul_nonneg hκ0 (by positivity)
        have h3 : (0 : ℝ) ≤ 2 * d := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 h2, mul_le_mul_of_nonneg_left hfo h3]
    _ = 2 * d * (β * δ * (√d * D + 2 * δ) / 4) := by
        have : κ * (β * δ ^ 2 / 2) = d * β * δ / 2 := by
          rw [show κ * (β * δ ^ 2 / 2) = (κ * δ) * β * δ / 2 by ring, hκδ]
        rw [this]
        ring

end Round

/-! ### The iterates -/

section Iterates

-- The estimated gradient of round `t` at the point `x`; it is `0` after the last round.
@[nolint docBlame]
noncomputable def estimateAt (f : Fin n → (Fin n → Fin d × Bool) → EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ) (ω : Fin n → Fin d × Bool) (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if h : t < n then probeEstimate δ (f ⟨t, h⟩ ω) (ω ⟨t, h⟩) x else 0

-- The iterates of projected online gradient descent on the estimated gradients: `x₀`, then
-- `x_{t+1} = P_K(x_t - η g_t)` with the estimate `g_t = (d / δ) f_t(x_t + δ u_t) u_t`, where `u_t`
-- is the probe of round `t` and `P_K` the projection on `K`.
@[nolint docBlame]
noncomputable def banditIter (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Fin n → (Fin n → Fin d × Bool) → EuclideanSpace ℝ (Fin d) → ℝ) (δ η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin n → Fin d × Bool) : ℕ → EuclideanSpace ℝ (Fin d) :=
  ogdIter (convexProjection K) (estimateAt f δ ω) η x₀

variable {K : Set (EuclideanSpace ℝ (Fin d))}
  {f : Fin n → (Fin n → Fin d × Bool) → EuclideanSpace ℝ (Fin d) → ℝ} {δ η : ℝ}
  {x₀ : EuclideanSpace ℝ (Fin d)}

private theorem step_fin (ω : Fin n → Fin d × Bool) (t : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    estimateAt f δ ω t x = probeEstimate δ (f t ω) (ω t) x := by
  simp [estimateAt, t.2]

private theorem banditIter_mem (hKne : K.Nonempty) (hKc : IsClosed K) (hKv : Convex ℝ K)
    (hx₀ : x₀ ∈ K) (ω : Fin n → Fin d × Bool) : ∀ t, banditIter K f δ η x₀ ω t ∈ K
  | 0 => hx₀
  | _ + 1 => convexProjection_mem hKne hKc.isComplete hKv _

-- The iterate of round `t` depends only on the probes of the earlier rounds.
private theorem banditIter_congr
    (hadapt : ∀ t ω ω', (∀ s, s < t → ω s = ω' s) → f t ω = f t ω') :
    ∀ (t : ℕ) (ω ω' : Fin n → Fin d × Bool), (∀ s : Fin n, (s : ℕ) < t → ω s = ω' s) →
      banditIter K f δ η x₀ ω t = banditIter K f δ η x₀ ω' t
  | 0, _, _, _ => rfl
  | t + 1, ω, ω', h => by
      have ih := banditIter_congr hadapt t ω ω' fun s hs => h s (by omega)
      unfold banditIter at ih ⊢
      change convexProjection K (_ - η • estimateAt f δ ω t _) =
        convexProjection K (_ - η • estimateAt f δ ω' t _)
      rw [ih]
      congr 3
      unfold estimateAt
      by_cases ht : t < n
      · rw [dite_eq_left ht, dite_eq_left ht, h ⟨t, ht⟩ (by simp),
          hadapt ⟨t, ht⟩ ω ω' fun s hs => h s (by have : (s : ℕ) < t := hs; omega)]
      · rw [dite_eq_right ht, dite_eq_right ht]

end Iterates

/-! ### The regret -/

section Regret

-- Averaging over the probe of round `t`, the others fixed.
private theorem card_mul_sum_eq {α : Type*} [Fintype α] {n : ℕ} (t : Fin n)
    (G : (Fin n → α) → ℝ) :
    (Fintype.card α : ℝ) * ∑ ω, G ω = ∑ ω, ∑ c, G (Function.update ω t c) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := t.pos; omega⟩
  set e := Fin.insertNthEquiv (fun _ : Fin (m + 1) => α) t
  have h1 : ∑ ω, G ω = ∑ p : α × (Fin m → α), G (Fin.insertNth t p.1 p.2) :=
    (e.sum_comp G).symm
  have h2 : ∑ ω, ∑ c, G (Function.update ω t c) =
      ∑ p : α × (Fin m → α), ∑ c, G (Fin.insertNth t c p.2) := by
    rw [← e.sum_comp]
    refine sum_congr rfl fun p _ => sum_congr rfl fun c _ => ?_
    simp [e, Fin.insertNthEquiv_apply, Fin.update_insertNth]
  rw [h1, h2, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [sum_comm]

variable {β : ℝ≥0} {K : Set (EuclideanSpace ℝ (Fin d))}
  {f : Fin n → (Fin n → Fin d × Bool) → EuclideanSpace ℝ (Fin d) → ℝ} {δ η D F : ℝ}
  {x₀ xs : EuclideanSpace ℝ (Fin d)}

-- The bound on the sum over all probe sequences.
private theorem sum_regret_le (hKne : K.Nonempty) (hKc : IsClosed K) (hKv : Convex ℝ K)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hadapt : ∀ t ω ω', (∀ s, s < t → ω s = ω' s) → f t ω = f t ω')
    (hconv : ∀ t ω, ConvexOn ℝ Set.univ (f t ω)) (hdiff : ∀ t ω, Differentiable ℝ (f t ω))
    (hsmooth : ∀ t ω, LipschitzWith β (gradient (f t ω))) (hx₀ : x₀ ∈ K) (hxs : xs ∈ K)
    (hδ : 0 < δ) (hη : 0 ≤ η) (hηD : 0 < η ∨ D = 0)
    (hF : ∀ t ω, ∀ x ∈ K, ∀ c, |f t ω (x + δ • probe c)| ≤ F) :
    ∑ ω, ∑ t, (f t ω (banditIter K f δ η x₀ ω t + δ • probe (ω t)) - f t ω xs) ≤
      (2 * d : ℝ) ^ n * (D ^ 2 / (2 * η) + η * n * d ^ 2 * F ^ 2 / (2 * δ ^ 2) +
        n * (β * δ * (√d * D + 2 * δ) / 4)) := by
  set X := fun ω (t : ℕ) => banditIter K f δ η x₀ ω t with hX
  set B : ℝ := β * δ * (√d * D + 2 * δ) / 4 with hB
  have hcard : (Fintype.card (Fin n → Fin d × Bool) : ℝ) = (2 * d : ℝ) ^ n := by
    simp [Fintype.card_prod, Fintype.card_bool, mul_comm]
  -- the rounds, averaged over their probes
  have hround : ∀ t : Fin n, ∑ ω, (f t ω (X ω t + δ • probe (ω t)) - f t ω xs -
      inner ℝ (estimateAt f δ ω t (X ω t)) (X ω t - xs)) ≤ (2 * d : ℝ) ^ n * B := by
    intro t
    have hupd : ∀ (ω : Fin n → Fin d × Bool) (c : Fin d × Bool),
        f t (Function.update ω t c) = f t ω ∧ X (Function.update ω t c) t = X ω t := by
      intro ω c
      have hlt : ∀ s : Fin n, s < t → Function.update ω t c s = ω s := fun s hs =>
        Function.update_of_ne (ne_of_lt hs) _ _
      exact ⟨hadapt t _ _ hlt, banditIter_congr hadapt t _ _ fun s hs => hlt s hs⟩
    have h := card_mul_sum_eq t (fun ω => f t ω (X ω t + δ • probe (ω t)) - f t ω xs -
      inner ℝ (estimateAt f δ ω t (X ω t)) (X ω t - xs))
    simp only [Function.update_self, step_fin] at h
    have hsum : ∀ ω : Fin n → Fin d × Bool, ∑ c : Fin d × Bool,
        (f t (Function.update ω t c) (X (Function.update ω t c) t + δ • probe c) -
          f t (Function.update ω t c) xs - inner ℝ (probeEstimate δ (f t (Function.update ω t c)) c
            (X (Function.update ω t c) t)) (X (Function.update ω t c) t - xs)) ≤
        2 * d * B := by
      intro ω
      simp only [fun c => (hupd ω c).1, fun c => (hupd ω c).2]
      exact round_le (hconv t ω) (hdiff t ω) (hsmooth t ω) hδ _ _
        (hD _ (banditIter_mem (f := f) (δ := δ) (η := η) hKne hKc hKv hx₀ ω t) _ hxs)
    have hle := sum_le_sum fun ω (_ : ω ∈ univ) => hsum ω
    rw [← h, sum_const, card_univ, nsmul_eq_mul, hcard] at hle
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
      Nat.cast_ofNat] at hle
    simp only [step_fin]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have : IsEmpty (Fin n → Fin 0 × Bool) := ⟨fun ω => (ω t).1.elim0⟩
      simp [t.pos.ne']
    · have hd' : (0 : ℝ) < 2 * d := by positivity
      have h2 : (2 * d : ℝ) * ∑ ω, (f t ω (X ω t + δ • probe (ω t)) - f t ω xs -
          inner ℝ (probeEstimate δ (f t ω) (ω t) (X ω t)) (X ω t - xs)) ≤
          (2 * d) * ((2 * d : ℝ) ^ n * B) := by linarith
      exact le_of_mul_le_mul_left h2 hd'
  -- the iterates follow projected online gradient descent on the linear losses
  have hogd : ∀ ω, ∑ t : Fin n, inner ℝ (estimateAt f δ ω t (X ω t)) (X ω t - xs) ≤
      D ^ 2 / (2 * η) + η * n * d ^ 2 * F ^ 2 / (2 * δ ^ 2) := by
    intro ω
    rcases hηD with hη' | hD0
    swap
    · have h0 : ∀ t : Fin n, X ω t - xs = 0 := fun t => by
        have := hD _ (banditIter_mem (f := f) (δ := δ) (η := η) hKne hKc hKv hx₀ ω t) _ hxs
        rw [hD0] at this
        exact norm_le_zero_iff.mp this
      simp only [h0, inner_zero_right, sum_const_zero]
      positivity
    have h := ogd_regret (f := fun t x => inner ℝ (estimateAt f δ ω t x) (x - xs)) hη'
      (lipschitzWith_convexProjection hKne hKc.isComplete hKv) xs
      (convexProjection_eq_self_of_mem hKne hKc.isComplete hKv hxs)
      (fun t x => by rw [← inner_add_right]; simp) x₀ n
    simp only [sub_self, inner_zero_right, sub_zero] at h
    change ∑ t ∈ range n, inner ℝ (estimateAt f δ ω t (X ω t)) (X ω t - xs) ≤
      ‖x₀ - xs‖ ^ 2 / (2 * η) + η / 2 * ∑ t ∈ range n, ‖estimateAt f δ ω t (X ω t)‖ ^ 2 at h
    rw [← Fin.sum_univ_eq_sum_range (fun t => inner ℝ (estimateAt f δ ω t (X ω t)) (X ω t - xs)),
      ← Fin.sum_univ_eq_sum_range (fun t => ‖estimateAt f δ ω t (X ω t)‖ ^ 2)] at h
    have hg : ∀ t : Fin n, ‖estimateAt f δ ω t (X ω t)‖ ^ 2 ≤ (d * F / δ) ^ 2 := by
      intro t
      rw [step_fin, probeEstimate, norm_smul, norm_probe, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) hδ.le)]
      have h1 := hF t ω (X ω t) (banditIter_mem (f := f) (δ := δ) (η := η) hKne hKc hKv hx₀ ω t)
        (ω t)
      have h2 : (d : ℝ) / δ * |f t ω (X ω t + δ • probe (ω t))| ≤ d * F / δ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)) hδ.le
      exact pow_le_pow_left₀ (by positivity) h2 2
    have hsg : ∑ t : Fin n, ‖estimateAt f δ ω t (X ω t)‖ ^ 2 ≤ n * (d * F / δ) ^ 2 := by
      calc _ ≤ ∑ _t : Fin n, (d * F / δ) ^ 2 := sum_le_sum fun t _ => hg t
        _ = n * (d * F / δ) ^ 2 := by simp
    have hx := hD _ hx₀ _ hxs
    have hx2 : ‖x₀ - xs‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    calc _ ≤ ‖x₀ - xs‖ ^ 2 / (2 * η) + η / 2 * ∑ t : Fin n, ‖estimateAt f δ ω t (X ω t)‖ ^ 2 := h
      _ ≤ D ^ 2 / (2 * η) + η / 2 * (n * (d * F / δ) ^ 2) := by
          gcongr
      _ = _ := by field_simp
  calc ∑ ω, ∑ t, (f t ω (X ω t + δ • probe (ω t)) - f t ω xs)
      = ∑ t, ∑ ω, (f t ω (X ω t + δ • probe (ω t)) - f t ω xs -
          inner ℝ (estimateAt f δ ω t (X ω t)) (X ω t - xs)) +
        ∑ ω, ∑ t : Fin n, inner ℝ (estimateAt f δ ω t (X ω t)) (X ω t - xs) := by
        rw [sum_comm (f := fun ω (t : Fin n) => inner ℝ (estimateAt f δ ω t (X ω t)) (X ω t - xs)),
          ← sum_add_distrib]
        conv_lhs => rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ _t : Fin n, (2 * d : ℝ) ^ n * B +
        ∑ _ω : Fin n → Fin d × Bool, (D ^ 2 / (2 * η) + η * n * d ^ 2 * F ^ 2 / (2 * δ ^ 2)) :=
        add_le_add (sum_le_sum fun t _ => hround t) (sum_le_sum fun ω _ => hogd ω)
    _ = _ := by
        rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul, hcard,
          Fintype.card_fin]
        ring

end Regret

/-! ### The tuned parameters -/

section Tuned

-- The bound of item 1 at the tuned parameters, in terms of `u = n^{1/4}`, `v = d^{1/4}`,
-- `p = √β` and `q = √F`.
private theorem tuned_eq {u v p q D : ℝ} (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q) :
    D ^ 2 / (2 * (D * (2 * v * q / (p * u)) / (v ^ 4 * q ^ 2 * u ^ 2))) +
        D * (2 * v * q / (p * u)) / (v ^ 4 * q ^ 2 * u ^ 2) * u ^ 4 * (v ^ 4) ^ 2 * (q ^ 2) ^ 2 /
          (2 * (2 * v * q / (p * u)) ^ 2) +
        u ^ 4 * (p ^ 2 * (2 * v * q / (p * u)) * (v ^ 2 * D + 2 * (2 * v * q / (p * u))) / 4) =
      D * (u ^ 3 * v ^ 3) * (p * q) + 2 * q ^ 2 * (u ^ 2 * v ^ 2) := by
  field_simp
  ring

end Tuned

/-! ### The theorem -/

/-- **Online gradient descent that observes one value of a smooth convex loss per round has
expected regret at most
$D^2/(2\eta) + \eta n d^2 F^2/(2\delta^2) + n\beta\delta(\sqrt d\, D + 2\delta)/4$, and at most
$D (nd)^{3/4}\sqrt{\beta F} + 2F\sqrt{nd}$ for a tuned step size and probe size.** Let $d$ and $n$
be natural numbers, and let $K \subseteq \mathbb{R}^d$ be closed and convex, with $\|x - y\| \le D$
for all $x, y \in K$, where $\|\cdot\|$ is the Euclidean norm; let $P_K$ be the projection on $K$,
which maps a point to the nearest point of $K$. In each round $t = 1, \dots, n$ an adversary
chooses a loss $f_t : \mathbb{R}^d \to \mathbb{R}$ that is convex and differentiable, with
$\|\nabla f_t(x) - \nabla f_t(y)\| \le \beta \|x - y\|$ for all $x, y$; the loss $f_t$ may depend
on the probes of the earlier rounds, but not on those of round $t$ and later. The learner starts
from a point $x_1 \in K$. In round $t$ it draws a coordinate $i_t \in \{1, \dots, d\}$ and a sign
$\varepsilon_t \in \{-1, 1\}$, uniformly and independently of the other rounds, and with the probe
$u_t = \varepsilon_t e_{i_t}$, where $e_i$ is the $i$-th unit vector, it plays the point
$z_t = x_t + \delta u_t$, observes only the number $y_t = f_t(z_t)$, forms the estimate
$g_t = (d / \delta)\, y_t\, u_t$ of the gradient and moves to $x_{t+1} = P_K(x_t - \eta g_t)$.
Write $E$ for the average over the $(2d)^n$ equally likely sequences of probes; if $d = 0 < n$
there is no such sequence, and $E$ stands for $0$. A division by $0$ gives $0$. Then, for every
fixed point $x^\ast \in K$:

1. for all $\delta > 0$ and $\eta > 0$, if $|f_t(x + \delta e)| \le F$ for every round $t$, every
   $x \in K$ and every vector $e = \pm e_i$, then
   $$E\Bigl[\sum_{t=1}^{n} \bigl(f_t(z_t) - f_t(x^\ast)\bigr)\Bigr] \le \frac{D^2}{2\eta} +
     \frac{\eta n d^2 F^2}{2\delta^2} + \frac{n \beta \delta (\sqrt d\, D + 2\delta)}{4};$$
2. if $F > 0$ and $\beta > 0$, the probe size is $\delta = 2\sqrt{\sqrt d\, F / \beta}\; n^{-1/4}$,
   the step size is $\eta = D \delta / (d F \sqrt n)$ and the bound by $F$ of item 1 holds for this
   $\delta$, then the same expected regret is at most
   $D\, (nd)^{3/4} \sqrt{\beta F} + 2 F \sqrt{nd}$.

Source: derived here. Background: A. D. Flaxman, A. T. Kalai and H. B. McMahan, *Online Convex
Optimization in the Bandit Setting: Gradient Descent without a Gradient*, Proceedings of the
Sixteenth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2005) (not read; unverified). -/
theorem bandit_gradient_descent {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsClosed K) (hKv : Convex ℝ K) {D : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    {β : ℝ≥0} {f : Fin n → (Fin n → Fin d × Bool) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadapt : ∀ t ω ω', (∀ s, s < t → ω s = ω' s) → f t ω = f t ω')
    (hconv : ∀ t ω, ConvexOn ℝ Set.univ (f t ω)) (hdiff : ∀ t ω, Differentiable ℝ (f t ω))
    (hsmooth : ∀ t ω, LipschitzWith β (gradient (f t ω))) {x₀ xs : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ K) (hxs : xs ∈ K) {F : ℝ} :
    (∀ δ η : ℝ, 0 < δ → 0 < η → (∀ t ω, ∀ x ∈ K, ∀ c, |f t ω (x + δ • probe c)| ≤ F) →
      (∑ ω, ∑ t, (f t ω (banditIter K f δ η x₀ ω t + δ • probe (ω t)) - f t ω xs)) /
          (2 * d : ℝ) ^ n ≤
        D ^ 2 / (2 * η) + η * n * d ^ 2 * F ^ 2 / (2 * δ ^ 2) +
          n * β * δ * (√d * D + 2 * δ) / 4) ∧
    (0 < F → 0 < β → ∀ δ η : ℝ, δ = 2 * √(√d * F / β) / (n : ℝ) ^ (1 / 4 : ℝ) →
      η = D * δ / (d * F * √n) → (∀ t ω, ∀ x ∈ K, ∀ c, |f t ω (x + δ • probe c)| ≤ F) →
      (∑ ω, ∑ t, (f t ω (banditIter K f δ η x₀ ω t + δ • probe (ω t)) - f t ω xs)) /
          (2 * d : ℝ) ^ n ≤
        D * ((n : ℝ) * d) ^ (3 / 4 : ℝ) * √(β * F) + 2 * F * √(n * d)) := by
  have hKne : K.Nonempty := ⟨x₀, hx₀⟩
  have hD0 : 0 ≤ D := by
    obtain ⟨y, hy⟩ := hKne
    simpa using hD y hy y hy
  refine ⟨fun δ η hδ hη hF => ?_, fun hF0 hβ0 δ η hδ hη hF => ?_⟩
  · have h := sum_regret_le hKne hKc hKv hD hadapt hconv hdiff hsmooth hx₀ hxs hδ hη.le
      (Or.inl hη) hF
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [univ_eq_empty, sum_empty, sum_const_zero, zero_div]
        positivity
      · have : IsEmpty (Fin n → Fin 0 × Bool) := ⟨fun ω => (ω ⟨0, hn⟩).1.elim0⟩
        simp only [univ_eq_empty, sum_empty, zero_div]
        positivity
    · have hpos : (0 : ℝ) < (2 * d : ℝ) ^ n := by positivity
      rw [div_le_iff₀ hpos]
      linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : IsEmpty (Fin n → Fin 0 × Bool) := ⟨fun ω => (ω ⟨0, hn⟩).1.elim0⟩
      simp
    set u : ℝ := (n : ℝ) ^ (1 / 4 : ℝ) with hu
    set v : ℝ := (d : ℝ) ^ (1 / 4 : ℝ) with hv
    set p : ℝ := √β with hp
    set q : ℝ := √F with hq
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hu0 : 0 < u := Real.rpow_pos_of_pos hn' _
    have hv0 : 0 < v := Real.rpow_pos_of_pos hd' _
    have hp0 : 0 < p := Real.sqrt_pos.2 hβ0
    have hq0 : 0 < q := Real.sqrt_pos.2 hF0
    have h4 : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 4 : ℝ)) ^ 4 = x := fun x hx => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
    have hu4 : u ^ 4 = n := h4 n hn'.le
    have hv4 : v ^ 4 = d := h4 d hd'.le
    have hp2 : p ^ 2 = β := Real.sq_sqrt β.coe_nonneg
    have hq2 : q ^ 2 = F := Real.sq_sqrt hF0.le
    have hsq4 : ∀ x : ℝ, 0 < x → √(x ^ 4) = x ^ 2 := fun x hx => by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hsn : √(n : ℝ) = u ^ 2 := by rw [← hu4, hsq4 u hu0]
    have hsd : √(d : ℝ) = v ^ 2 := by rw [← hv4, hsq4 v hv0]
    have hsnd : √((n : ℝ) * d) = u ^ 2 * v ^ 2 := by
      rw [Real.sqrt_mul hn'.le, hsn, hsd]
    have hsβF : √((β : ℝ) * F) = p * q := Real.sqrt_mul β.coe_nonneg F
    have h34 : ((n : ℝ) * d) ^ (3 / 4 : ℝ) = u ^ 3 * v ^ 3 := by
      rw [Real.mul_rpow hn'.le hd'.le, hu, hv, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hn'.le, ← Real.rpow_mul hd'.le]
      norm_num
    have hδ' : δ = 2 * v * q / (p * u) := by
      rw [hδ, hsd, ← hp2, ← hq2, show v ^ 2 * q ^ 2 / p ^ 2 = (v * q / p) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
      field_simp
    have hδ0 : 0 < δ := by rw [hδ']; positivity
    have hη' : η = D * (2 * v * q / (p * u)) / (v ^ 4 * q ^ 2 * u ^ 2) := by
      rw [hη, hδ', hv4, hq2, hsn]
    have hη0 : 0 ≤ η := by rw [hη']; positivity
    have hηD : 0 < η ∨ D = 0 := by
      rcases hD0.lt_or_eq with h | h
      · exact Or.inl (by rw [hη']; positivity)
      · exact Or.inr h.symm
    have h := sum_regret_le hKne hKc hKv hD hadapt hconv hdiff hsmooth hx₀ hxs hδ0 hη0 hηD hF
    have hpos : (0 : ℝ) < (2 * d : ℝ) ^ n := by positivity
    rw [div_le_iff₀ hpos]
    refine h.trans (le_of_eq ?_)
    rw [mul_comm]
    congr 1
    rw [h34, hsβF, hsnd, hδ', hη', hsd, ← hu4, ← hv4, ← hp2, ← hq2]
    convert tuned_eq hu0 hv0 hp0 hq0 (D := D) using 2

end Cslib.MachineLearning.BanditConvexOptimization
