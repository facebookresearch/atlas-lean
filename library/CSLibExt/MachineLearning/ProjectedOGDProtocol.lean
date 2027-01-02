/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Analysis.Convex.OnlineGradientDescentStronglyConvex
public import CSLibExt.MachineLearning.OnlineGradientDescentRegretBounds
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open scoped BigOperators InnerProductSpace
open MathlibExt.Analysis.Convex.OnlineGradientDescentStronglyConvex

namespace Cslib.MachineLearning


namespace ProjectedOGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One projected move with its comparator certificate.** For a positive step size the
returned point $x^+$ is feasible, and for every feasible comparator $u$ and supplied direction $v$
$$
\langle v,x-u\rangle\le\frac{\|x-u\|^2-\|x^+-u\|^2}{2\eta}+\frac{\eta}{2}\|v\|^2.
$$

Source: Zinkevich, [*Online Convex Programming and Generalized Infinitesimal Gradient Ascent*,
Algorithm 1 and proof of Theorem 1](https://cdn.aaai.org/ICML/2003/ICML03-120.pdf#page=3),
for the Euclidean projected step. This uses the comparator-distance property on an inner
product space; no global Lipschitz property of the projection is required. -/
@[expose] public noncomputable def certifiedMove {K : Set E} (proj : E → K)
    (hproj : ∀ (y : E) (z : K), ‖(proj y : E) - (z : E)‖ ≤ ‖y - (z : E)‖)
    (x : K) (v : E) (η : ℝ) (hη : 0 < η) :
    { next : K // next = proj ((x : E) - η • v) ∧ ∀ u : K,
      ⟪v, (x : E) - (u : E)⟫_ℝ ≤ (‖(x : E) - (u : E)‖^2 - ‖(next : E) - (u : E)‖^2) /
        (2 * η) + η / 2 * ‖v‖^2 } :=
  ⟨proj ((x : E) - η • v), rfl, fun u =>
    OnlineGradientDescentRegretBounds.descent_step_of_nonexpansive
      (proj := fun y => (proj y : E)) (fun y z hz => hproj y ⟨z, hz⟩) u.property x v hη⟩

/-- **Projected online play from a finite history.** The action at round $t$ depends only on
the $t$ loss/direction pairs revealed before it. The zero-length history returns the initial
action. Each subsequent action uses the direction from the last revealed pair at the previous
action and projects the result back to the feasible set.

Source: Hazan, [*Introduction to Online Convex Optimization*, 2nd ed., §3.1, Algorithm 8,
p. 42](https://arxiv.org/pdf/1909.05207v3#page=64), for the online update and its order of
play. Here indices start at zero and histories carry loss/direction functions. -/
@[expose] public noncomputable def historyPlay {K : Set E} (proj : E → K)
    (hproj : ∀ (y : E) (z : K), ‖(proj y : E) - (z : E)‖ ≤ ‖y - (z : E)‖)
    (η : ℕ → ℝ) (hη : ∀ t, 0 < η t) (x0 : K) :
    ∀ t : ℕ, (Fin t → (E → ℝ) × (E → E)) → K
  | 0, _ => x0
  | t + 1, H =>
    let x := historyPlay proj hproj η hη x0 t (fun i => H i.castSucc)
    (certifiedMove proj hproj x ((H (Fin.last t)).2 x) (η t) (hη t)).val

private theorem history_eq {K : Set E} (proj : E → K)
    (hproj : ∀ (y : E) (z : K), ‖(proj y : E) - (z : E)‖ ≤ ‖y - (z : E)‖)
    (η : ℕ → ℝ) (hη : ∀ t, 0 < η t) (x0 : K) (f : ℕ → E → ℝ) (v : ℕ → E → E) (t : ℕ) :
    (historyPlay proj hproj η hη x0 t (fun i => (f i.val, v i.val)) : E) =
      ogdIterVarying (fun y => (proj y : E)) v η (x0 : E) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ogdIterVarying_succ]
    change (proj (_ - η t • v t _) : E) = _
    rw [← ih]; rfl

/-- **Regret with inexact directions and a terminal distance credit.** Suppose the
projection satisfies $\|\mathrm{proj}(y)-z\|\le\|y-z\|$ for every $y$ and every feasible $z$. Fix a
feasible comparator $u$ and a constant step size $\eta>0$. At play $x_t$, use $v_t$ for the
projected update and suppose $f_t(x_t)-f_t(u)\le\langle g_t,x_t-u\rangle$. Write
$R_T=\sum_{t<T}(f_t(x_t)-f_t(u))$ and $P_t=\|x_t-u\|^2/(2\eta)$. Then
$$
R_T+P_T\le P_0+\sum_{t<T}\left(\frac{\eta}{2}\|v_t\|^2+\langle g_t-v_t,x_t-u\rangle\right).
$$
The error term is signed. The inequality uses the comparator inequalities at the plays,
requires no unbiasedness, and includes the empty horizon.

Sources:
- Nemirovski, Juditsky, Lan and Shapiro, [Lemma 2.1 and (2.33)–(2.37), pp. 1582–1583](https://www2.isye.gatech.edu/~nemirovs/SIOPT_RSA_2009.pdf#page=9),
  derive the observed-direction energy and signed error before taking expectations. In (2.36)
  the error is observed minus true, with a minus sign. For a squared Euclidean potential the
  one-step inequality has the form used here; summing it without dropping the terminal potential
  gives the displayed credit.
- Bedi, Sarma and Rajawat, [Algorithm 1, (9), p. 10](https://arxiv.org/pdf/1710.05133#page=10) and
  [Appendix C, (95)–(99), p. 35](https://arxiv.org/pdf/1710.05133#page=35), give the inexact projected update and
  expand its signed cross term in an analysis of dynamic regret.
- Zinkevich, [Algorithm 1 and proof of Theorem 1, pp. 3–4](https://cdn.aaai.org/ICML/2003/ICML03-120.pdf#page=3), gives the
  exact-gradient Euclidean potential argument. Here the comparator need not be an optimizer
  and the directions and losses may vary without a stochastic model. -/
public theorem regret_inexact {K : Set E} (proj : E → K)
    (hproj : ∀ (y : E) (z : K), ‖(proj y : E) - (z : E)‖ ≤ ‖y - (z : E)‖)
    (η : ℝ) (hη : 0 < η) (x0 u : K) (f : ℕ → E → ℝ) (g v : ℕ → E → E) (T : ℕ) :
    let x := fun t => historyPlay proj hproj (fun _ => η) (fun _ => hη) x0 t
      (fun i => (f i.val, v i.val))
    (∀ t < T, f t (x t) + ⟪g t (x t), (u : E) - (x t : E)⟫_ℝ ≤ f t u) →
      (∑ t ∈ Finset.range T, (f t (x t) - f t u)) + ‖(x T : E) - (u : E)‖^2 / (2 * η) ≤
        ‖(x0 : E) - (u : E)‖^2 / (2 * η) + ∑ t ∈ Finset.range T,
          (η / 2 * ‖v t (x t)‖^2 + ⟪g t (x t) - v t (x t), (x t : E) - (u : E)⟫_ℝ) := by
  let x := fun t => historyPlay proj hproj (fun _ => η) (fun _ => hη) x0 t
    (fun i => (f i.val, v i.val))
  let P := fun t => ‖(x t : E) - (u : E)‖^2 / (2 * η)
  change (∀ t < T, f t (x t) + _ ≤ f t u) → _ + P T ≤ P 0 + _
  intro sub
  have one (t : ℕ) (ht : t < T) : f t (x t) - f t u ≤ (P t - P (t + 1)) +
      (η / 2 * ‖v t (x t)‖^2 + ⟪g t (x t) - v t (x t), (x t : E) - u⟫_ℝ) := by
    have step := (certifiedMove proj hproj (x t) (v t (x t)) η hη).property.2 u
    change ⟪v t (x t), (x t : E) - (u : E)⟫_ℝ ≤
      (‖(x t : E) - (u : E)‖^2 - ‖(x (t + 1) : E) - (u : E)‖^2) / (2 * η) + _ at step
    rw [sub_div] at step
    change _ ≤ P t - P (t + 1) + _ at step
    have lin := sub t ht
    rw [← neg_sub (x t : E) (u : E), inner_neg_right] at lin
    rw [inner_sub_left]; linarith only [step, lin]
  have total := Finset.sum_le_sum (s := Finset.range T) fun t ht ↦ one t (Finset.mem_range.mp ht)
  rw [Finset.sum_add_distrib, Finset.sum_range_sub'] at total
  linarith only [total]

/-- **Regret under a cumulative direction-error budget.** Suppose the projection satisfies
$\|\mathrm{proj}(y)-z\|\le\|y-z\|$ for every $y$ and every feasible $z$. Fix a feasible comparator
$u$ and constant step $\eta>0$. Let $x_t$ be the projected iterates using the supplied directions
$v_t$; suppose $f_t(x_t)-f_t(u)\le\langle g_t,x_t-u\rangle$ at each play before $T$. If
$\|x_t-u\|\le D$ for those plays, $D\ge 0$, and $\sum_{t<T}\|g_t-v_t\|\le B$, then
$$
\sum_{t<T}(f_t(x_t)-f_t(u))\le
\frac{\|x_0-u\|^2}{2\eta}+\frac{\eta}{2}\sum_{t<T}\|v_t\|^2+DB.
$$
Only distances to this comparator are bounded. The energy uses the supplied directions and the
nonnegative terminal potential is dropped.

Sources:
- Zhang and Cutkosky, [§2, (2), and §3, pp. 2–3](https://arxiv.org/pdf/2506.12781v1#page=3), bound the feedback discrepancy
  by the sum of the error norms times the distances to the comparator, then use the domain
  diameter. Here a bound on those realized distances alone gives the extra cost $DB$.
- Hazan, [§3.1, Algorithm 8 and (3.1)–(3.3), pp. 42–44](https://arxiv.org/pdf/1909.05207v3#page=64), gives the
  exact-gradient projection argument. The terminal and error terms follow from the signed
  potential estimate before applying Cauchy–Schwarz. -/
public theorem regret_inexact_of_error_budget {K : Set E} (proj : E → K)
    (hproj : ∀ (y : E) (z : K), ‖(proj y : E) - (z : E)‖ ≤ ‖y - (z : E)‖)
    (η : ℝ) (hη : 0 < η) (x0 u : K) (f : ℕ → E → ℝ) (g v : ℕ → E → E)
    (T : ℕ) {D B : ℝ} (hD : 0 ≤ D) :
    let x := fun t => historyPlay proj hproj (fun _ => η) (fun _ => hη) x0 t
      (fun i => (f i.val, v i.val))
    (∀ t < T, f t (x t) + ⟪g t (x t), (u : E) - (x t : E)⟫_ℝ ≤ f t u) →
    (∀ t < T, ‖(x t : E) - (u : E)‖ ≤ D) →
    (∑ t ∈ Finset.range T, ‖g t (x t) - v t (x t)‖) ≤ B →
      (∑ t ∈ Finset.range T, (f t (x t) - f t u)) ≤ ‖(x0 : E) - (u : E)‖^2 / (2 * η) +
        (∑ t ∈ Finset.range T, η / 2 * ‖v t (x t)‖^2) + D * B := by
  intro x sub radius budget
  have cert := regret_inexact proj hproj η hη x0 u f g v T sub
  change _ + ‖(x T : E) - (u : E)‖^2 / (2 * η) ≤ _ + ∑ t ∈ Finset.range T,
    (η / 2 * ‖v t (x t)‖^2 + ⟪g t (x t) - v t (x t), (x t : E) - u⟫_ℝ) at cert
  rw [Finset.sum_add_distrib] at cert
  have err : (∑ t ∈ Finset.range T, ⟪g t (x t) - v t (x t), (x t : E) - u⟫_ℝ) ≤ D * B := by
    calc _ ≤ ∑ t ∈ Finset.range T, ‖g t (x t) - v t (x t)‖ * D := by
              refine Finset.sum_le_sum fun t ht => ?_
              exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
                (radius t (Finset.mem_range.mp ht)) (norm_nonneg _))
         _ = _ := Finset.sum_mul .. |>.symm
         _ ≤ D * B := by simpa only [mul_comm D] using mul_le_mul_of_nonneg_right budget hD
  have terminal := div_nonneg (sq_nonneg ‖(x T : E) - (u : E)‖) (by positivity : 0 ≤ 2 * η)
  linarith only [cert, err, terminal]

end ProjectedOGD

/-- Online convex optimization and projected online gradient descent.

For a set `K` in a real inner product space `E`, a map `proj : E → K` satisfying
`‖proj y - z‖ ≤ ‖y - z‖` for every `y : E` and `z : K`,
positive step sizes, and a feasible initial point, construct a learner, its round payments,
and its regret against feasible comparators. At round `t` the learner receives only the
`t` previously revealed loss/subgradient pairs, so it plays before the current loss is
revealed. Each revealed loss is convex on the feasible set and its subgradient inequality
holds for all feasible points. The learner starts at `x0`, follows the projected-gradient
update, and agrees with `ogdIterVarying`. Its payment is the current loss at its play, and
its regret after `T` rounds is the sum of loss differences against the comparator.

Sources: Martin Zinkevich, "Online Convex Programming and Generalized Infinitesimal
Gradient Ascent", ICML, 2003; Elad Hazan, *Introduction to Online Convex Optimization*,
MIT Press, 2022. -/
public noncomputable def projected_online_gradient_descent_protocol
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (proj : E → K)
    (hproj : ∀ (y : E) (z : K), ‖(proj y : E) - (z : E)‖ ≤ ‖y - (z : E)‖)
    (η : ℕ → ℝ) (hη : ∀ t, 0 < η t) (x0 : K) :
    Σ' (play : ∀ t : ℕ, (Fin t → (E → ℝ) × (E → E)) → K)
      (paid : (ℕ → E → ℝ) → (ℕ → E → E) → ℕ → ℝ)
      (regret : (ℕ → E → ℝ) → (ℕ → E → E) → K → ℕ → ℝ),
      ∀ (f : ℕ → E → ℝ) (g : ℕ → E → E),
        (∀ t, ConvexOn ℝ K (f t)) →
        (∀ (t : ℕ) (x : E), x ∈ K → ∀ (y : E), y ∈ K →
          f t x + ⟪g t x, y - x⟫_ℝ ≤ f t y) →
        let x : ℕ → K := fun t => play t (fun s : Fin t => (f s.val, g s.val))
        x 0 = x0 ∧
        (∀ t, x (t + 1) = proj ((x t : E) - η t • g t (x t : E))) ∧
        (∀ t, (x t : E) = ogdIterVarying (fun y => (proj y : E)) g η (x0 : E) t) ∧
        (∀ t, paid f g t = f t (x t : E)) ∧
        (∀ (u : K) (T : ℕ), regret f g u T =
          ∑ t ∈ Finset.range T, (f t (x t : E) - f t (u : E))) := by
  let play := ProjectedOGD.historyPlay proj hproj η hη x0
  let x (f : ℕ → E → ℝ) (g : ℕ → E → E) (t : ℕ) := play t (fun i => (f i.val, g i.val))
  exact ⟨play, fun f g t => f t (x f g t),
    fun f g u T => ∑ t ∈ Finset.range T, (f t (x f g t) - f t u), fun f g _ _ =>
      ⟨rfl, fun _ => rfl, ProjectedOGD.history_eq proj hproj η hη x0 f g, fun _ => rfl,
        fun _ _ => rfl⟩⟩

-- Keep the established name of the linked protocol definition.
attribute [nolint defsWithUnderscore] projected_online_gradient_descent_protocol

end Cslib.MachineLearning
