/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Sion
import MathlibExt.Analysis.Convex.LinearProgrammingFiniteIndices
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import MathlibExt.InformationTheory.Pinsker

/-!
# Regularization toward the previous strategies in sequential zero-sum games

A two-player zero-sum game with imperfect information and perfect recall is written in sequence
form. Each player has a forest of information sets: a finite set `H` of information sets, a finite
set `A h` of actions at each `h`, and `par h`, which is `none` if `h` is initial and the pair `⟨h',
a'⟩` of an information set and an action that leads to `h` otherwise; a rank on `H` that increases
along `par` excludes cycles. A plan (`IsPlan`) puts a mass `x ⟨h, a⟩ ≥ 0` on each pair, and the
masses at `h` add up to the mass `parMass par x h` of the pair that leads to `h`, or to `1` if `h`
is initial. The first player's payoff is `x ⬝ᵥ (G *ᵥ y)` for a real matrix `G`. For weights `b h >
0` and plans `x` and `x'` with `x'` positive, `seqKL par b x x'` is the sum over information sets
with `parMass par x h > 0` of the relative entropy of the conditional action probabilities of `x`
with respect to those of `x'`, weighted by `b h * parMass par x h`.

From plans with positive entries and `η > 0`, each step of the run is an equilibrium of the game
regularized toward the previous plans: `x (k + 1)` maximizes
`u ⬝ᵥ (G *ᵥ y (k + 1)) - η * seqKL par₁ b₁ u (x k)` over the plans `u`, and `y (k + 1)` minimizes
`x (k + 1) ⬝ᵥ (G *ᵥ w) + η * seqKL par₂ b₂ w (y k)` over the plans `w`.

## Results

* `proximal_step_bounds`: the plans of the run have positive entries, each step satisfies a
  three-point inequality for each player, and the divergence from every equilibrium does not
  increase.
* `proximal_tendsto`: in every game the run converges to an equilibrium whose supports contain
  those of every equilibrium; no equilibrium needs to have positive entries.

## Implementation notes

Positivity: a zero of `x (k + 1)` of least rank would have positive incoming mass, and moving toward
the positive plan `x k` would give an unbounded entropy gain per unit step as the step tends to
zero. The three-point inequality is the limit of the optimality of `x (k + 1)` against the segment
toward a plan `u`. For the convergence, the linear programs over plans are solved by
`MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype` applied to the
flow constraints, and an equilibrium exists by `Sion.exists_isSaddlePointOn`; averaging over the
alternatives of each pair gives an equilibrium `(xs, ys)` with the largest supports, against which
the payoffs fall short of the value by a multiple of the mass outside the supports. The divergence
from `(xs, ys)` then makes those masses summable and bounds the conditional probabilities along the
supports below. At a limit point, plans supported in the supports do no better (Pinsker's inequality
`MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_nonneg` at the information sets
reached with positive mass), duality extends this to all plans up to the mass outside the supports,
the divergence from the limit point tends to `0`, and the regret of each player is bounded, so the
limit is an equilibrium.

## References

* J. Perolat, R. Munos, J.-B. Lespiau, S. Omidshafiei, M. Rowland, P. Ortega, N. Burch, T. Anthony,
  D. Balduzzi, B. De Vylder, G. Piliouras, M. Lanctot and K. Tuyls, *From Poincaré Recurrence to
  Convergence in Imperfect Information Games: Finding Equilibrium via Regularization*,
  arXiv:2002.08456v1, 2020, Section 6.
* B. von Stengel, *Efficient Computation of Behavior Strategies*, Games and Economic Behavior 14,
  1996 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GameTheory.ProximalLastIterate

open Finset Filter Topology Matrix

variable {H : Type*} {A : H → Type*}

/-- **Mass of the pair that leads to an information set.** Let a player have a set $H$ of
information sets, a finite set $A(h)$ of actions at each $h \in H$, and for each $h$ either nothing,
when $h$ is initial, or one pair $(h', a')$ of an information set and an action that leads to $h$.
For real masses $x$ on the pairs $(h, a)$ and an information set $h$, the mass $x_p(h)$ is $1$ if
$h$ is initial and $x(h', a')$ if $(h', a')$ leads to $h$.

Source: introduced here. -/
def parMass (par : H → Option (Σ h, A h)) (x : (Σ h, A h) → ℝ) (h : H) : ℝ :=
  (par h).elim 1 x

section Defs

variable [∀ h, Fintype (A h)]

/-- **Plans in sequence form.** Let a player have a set $H$ of information sets, a finite set $A(h)$
of actions at each $h \in H$, and for each $h$ either nothing, when $h$ is initial, or one pair
$(h', a')$ of an information set and an action that leads to $h$. Real masses $x$ on the pairs $(h,
a)$ form a plan when $x(h, a) \ge 0$ for every pair and $\sum_a x(h, a) = x_p(h)$ for every $h$,
where $x_p(h)$ is $1$ if $h$ is initial and $x(h', a')$ if $(h', a')$ leads to $h$.

Source: the realization plans of the sequence form of B. von Stengel, *Efficient Computation of
Behavior Strategies*, Games and Economic Behavior 14, 1996 (not read; unverified), here for a forest
of information sets of one player. -/
def IsPlan (par : H → Option (Σ h, A h)) (x : (Σ h, A h) → ℝ) : Prop :=
  (∀ s, 0 ≤ x s) ∧ ∀ h, ∑ a, x ⟨h, a⟩ = parMass par x h

/-- **Divergence of two plans, weighted over the information sets.** Let a player have a set $H$ of
information sets, a finite set $A(h)$ of actions at each $h \in H$, and for each $h$ either nothing,
when $h$ is initial, or one pair $(h', a')$ of an information set and an action that leads to $h$.
Let $H$ be finite, let $b(h)$ be real weights, and for real masses $x$ on the pairs let $x_p(h)$ be
$1$ if $h$ is initial and $x(h', a')$ if $(h', a')$ leads to $h$. For real masses $x$ and $x'$ on
the pairs, $$D(x \,\|\, x') = \sum_h b(h) \sum_a x(h, a) \log \frac{x(h, a) / x_p(h)}{x'(h, a) /
x'_p(h)},$$ where division by $0$ gives $0$, $\log 0 = 0$ and $\log t = \log |t|$ for $t < 0$. For
plans with $x'$ positive, this is the sum over $h$ with $x_p(h) > 0$ of the relative entropy of the
conditional action probabilities of $x$ with respect to those of $x'$, weighted by $b(h)x_p(h)$.

Source: the regularization of J. Perolat, R. Munos, J.-B. Lespiau, S. Omidshafiei, M. Rowland, P.
Ortega, N. Burch, T. Anthony, D. Balduzzi, B. De Vylder, G. Piliouras, M. Lanctot and K. Tuyls,
*From Poincaré Recurrence to Convergence in Imperfect Information Games: Finding Equilibrium via
Regularization*, arXiv:2002.08456v1, 2020, Section 6, with the weight $b(h)$ in place of the number
of histories of $h$. -/
noncomputable def seqKL [Fintype H] (par : H → Option (Σ h, A h)) (b : H → ℝ)
    (x x' : (Σ h, A h) → ℝ) : ℝ :=
  ∑ h, b h * ∑ a, x ⟨h, a⟩ *
    Real.log ((x ⟨h, a⟩ / parMass par x h) / (x' ⟨h, a⟩ / parMass par x' h))

end Defs

/-! ### Plans -/

section Plans

variable {par : H → Option (Σ h, A h)} {x u x' : (Σ h, A h) → ℝ}

private theorem parMass_pos (hx : ∀ s, 0 < x s) (h : H) : 0 < parMass par x h := by
  unfold parMass
  cases par h with
  | none => exact zero_lt_one
  | some s => exact hx s

private theorem parMass_comb (t : ℝ) (h : H) :
    parMass par (fun s => (1 - t) * x s + t * u s) h =
      (1 - t) * parMass par x h + t * parMass par u h := by
  unfold parMass
  cases par h with
  | none => simp
  | some s => rfl

variable [∀ h, Fintype (A h)]

private theorem parMass_nonneg (hx : IsPlan par x) (h : H) : 0 ≤ parMass par x h := by
  unfold parMass
  cases par h with
  | none => exact zero_le_one
  | some s => exact hx.1 s

private theorem le_parMass (hx : IsPlan par x) (h : H) (a : A h) : x ⟨h, a⟩ ≤ parMass par x h :=
  (hx.2 h) ▸ single_le_sum (f := fun a => x ⟨h, a⟩) (fun a _ => hx.1 ⟨h, a⟩) (mem_univ a)

private theorem isPlan_comb (hx : IsPlan par x) (hu : IsPlan par u) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : IsPlan par (fun s => (1 - t) * x s + t * u s) := by
  refine ⟨fun s => add_nonneg (mul_nonneg (by linarith) (hx.1 s)) (mul_nonneg ht0 (hu.1 s)),
    fun h => ?_⟩
  rw [parMass_comb, sum_add_distrib, ← mul_sum, ← mul_sum, hx.2 h, hu.2 h]

-- The masses of a plan are at most `1`.
private theorem parMass_le_one {rank : H → ℕ}
    (hrank : ∀ h h' a, par h = some ⟨h', a⟩ → rank h' < rank h) (hx : IsPlan par x) (h : H) :
    parMass par x h ≤ 1 := by
  induction hn : rank h using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    unfold parMass
    rcases hp : par h with _ | ⟨h', a⟩
    · exact le_rfl
    · exact (le_parMass hx h' a).trans (ih _ (hn ▸ hrank h h' a hp) h' rfl)

private theorem le_one {rank : H → ℕ}
    (hrank : ∀ h h' a, par h = some ⟨h', a⟩ → rank h' < rank h) (hx : IsPlan par x)
    (s : Σ h, A h) : x s ≤ 1 :=
  (le_parMass hx s.1 s.2).trans (parMass_le_one hrank hx s.1)

-- The average of finitely many plans is a plan.
private theorem isPlan_avg {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → (Σ h, A h) → ℝ}
    (hX : ∀ i, IsPlan par (X i)) :
    IsPlan par (fun s => (∑ i, X i s) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨fun s => div_nonneg (sum_nonneg fun i _ => (hX i).1 s) hN.le, fun h => ?_⟩
  rw [← sum_div, sum_comm]
  simp only [fun i => (hX i).2 h]
  unfold parMass
  cases par h with
  | none => simp [hN.ne']
  | some s => simp

-- The plans form a convex set.
private theorem convex_plans : Convex ℝ {x : (Σ h, A h) → ℝ | IsPlan par x} := by
  intro p hp q hq a b ha hb hab
  have e : a • p + b • q = fun s => (1 - b) * p s + b * q s := by
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hab]
    ring
  change IsPlan par (a • p + b • q)
  rw [e]
  exact isPlan_comb hp hq hb (by linarith)

-- The plans form a compact set.
private theorem isCompact_plans {rank : H → ℕ}
    (hrank : ∀ h h' a, par h = some ⟨h', a⟩ → rank h' < rank h) :
    IsCompact {x : (Σ h, A h) → ℝ | IsPlan par x} := by
  have hset : {x : (Σ h, A h) → ℝ | IsPlan par x} =
      (⋂ s, {x | 0 ≤ x s}) ∩ ⋂ h, {x | ∑ a, x ⟨h, a⟩ = parMass par x h} := by
    ext x
    simp [IsPlan]
  have hcont : ∀ h, Continuous fun x : (Σ h, A h) → ℝ => parMass par x h := fun h => by
    unfold parMass
    cases par h with
    | none => exact continuous_const
    | some s => exact continuous_apply s
  have hclosed : IsClosed {x : (Σ h, A h) → ℝ | IsPlan par x} := by
    rw [hset]
    exact (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter
      (isClosed_iInter fun h => isClosed_eq (continuous_finsetSum _ fun a _ =>
        continuous_apply _) (hcont h))
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed
    fun x hx s _ => ⟨hx.1 s, le_one hrank hx s⟩

end Plans

/-! ### Relative entropies -/

section Entropy

-- Gibbs' inequality, in the form needed for unnormalized vectors.
private theorem sum_mul_log_le {α : Type*} [Fintype α] {p q : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 < q a) {m n : ℝ} (hm : ∑ a, p a = m) (hn : ∑ a, q a = n) (hn0 : 0 < n) :
    ∑ a, p a * Real.log (q a / n) ≤ ∑ a, p a * Real.log (p a / m) := by
  rcases (hm ▸ sum_nonneg fun a _ => hp a : 0 ≤ m).lt_or_eq with hm0 | hm0
  · set q' : α → ℝ := fun a => q a * m / n with hq'
    have hq'0 : ∀ a, 0 < q' a := fun a => div_pos (mul_pos (hq a) hm0) hn0
    have hsum : ∑ a, p a = ∑ a, q' a := by
      simp only [hq', ← sum_div, ← sum_mul, hn, hm]
      field_simp
    have h := (Real.sum_mul_log_div_nonneg_eq_zero_iff p q' hp (fun a => (hq'0 a).le)
      (fun a h => ((hq'0 a).ne' h).elim) hsum).1
    have e : ∀ a, p a * Real.log (p a / q' a) =
        p a * Real.log (p a / m) - p a * Real.log (q a / n) := by
      intro a
      rcases (hp a).lt_or_eq with hpa | hpa
      · rw [Real.log_div hpa.ne' (hq'0 a).ne', Real.log_div hpa.ne' hm0.ne',
          Real.log_div (hq a).ne' hn0.ne', hq', Real.log_div (mul_pos (hq a) hm0).ne' hn0.ne',
          Real.log_mul (hq a).ne' hm0.ne']
        ring
      · rw [← hpa]
        ring
    rw [sum_congr rfl fun a _ => e a, sum_sub_distrib] at h
    linarith
  · have hz : ∀ a, p a = 0 := fun a =>
      (sum_eq_zero_iff_of_nonneg fun a _ => hp a).1 (hm.trans hm0.symm) a (mem_univ a)
    simp [hz]

variable [Fintype H] [∀ h, Fintype (A h)] {par : H → Option (Σ h, A h)} {b : H → ℝ}
  {x u x' : (Σ h, A h) → ℝ}

-- The relative entropy from a plan to a plan with positive entries, as a difference of
-- logarithms of the conditional probabilities.
private theorem seqKL_eq (hx : IsPlan par x) (hx' : ∀ s, 0 < x' s) :
    seqKL par b x x' = ∑ h, b h * ∑ a, x ⟨h, a⟩ *
      (Real.log (x ⟨h, a⟩ / parMass par x h) - Real.log (x' ⟨h, a⟩ / parMass par x' h)) := by
  refine sum_congr rfl fun h _ => congrArg _ (sum_congr rfl fun a _ => ?_)
  rcases (hx.1 ⟨h, a⟩).lt_or_eq with hxa | hxa
  · have hm := hxa.trans_le (le_parMass hx h a)
    rw [Real.log_div (div_pos hxa hm).ne' (div_pos (hx' _) (parMass_pos hx' h)).ne']
  · rw [← hxa]
    ring

-- The relative entropy from a plan to a plan with positive entries is nonnegative.
private theorem seqKL_nonneg (hb : ∀ h, 0 < b h) (hx : IsPlan par x) (hx'p : IsPlan par x')
    (hx' : ∀ s, 0 < x' s) : 0 ≤ seqKL par b x x' := by
  rw [seqKL_eq hx hx']
  refine sum_nonneg fun h _ => mul_nonneg (hb h).le ?_
  simp only [mul_sub, sum_sub_distrib, sub_nonneg]
  exact sum_mul_log_le (fun a => hx.1 ⟨h, a⟩) (fun a => hx' ⟨h, a⟩) (hx.2 h) (hx'p.2 h)
    (parMass_pos hx' h)

end Entropy

/-! ### One regularized step -/

section Step

variable [Fintype H] [∀ h, Fintype (A h)] {par : H → Option (Σ h, A h)} {b : H → ℝ}
  {x u x' z w : (Σ h, A h) → ℝ}

-- The cross entropy term `∑ h, b h * ∑ a, z (h, a) * log (w (h, a) / w (parent of h))`.
private noncomputable def cross (par : H → Option (Σ h, A h)) (b : H → ℝ)
    (z w : (Σ h, A h) → ℝ) : ℝ :=
  ∑ h, b h * ∑ a, z ⟨h, a⟩ * Real.log (w ⟨h, a⟩ / parMass par w h)

private theorem seqKL_eq_cross (hz : IsPlan par z) (hw : ∀ s, 0 < w s) :
    seqKL par b z w = cross par b z z - cross par b z w := by
  rw [seqKL_eq hz hw, cross, cross, ← sum_sub_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_sub, ← sum_sub_distrib]
  simp only [mul_sub]

-- Gibbs' inequality for plans.
private theorem cross_le (hb : ∀ h, 0 < b h) (hz : IsPlan par z) (hw : IsPlan par w)
    (hw0 : ∀ s, 0 < w s) : cross par b z w ≤ cross par b z z :=
  sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (sum_mul_log_le (fun a => hz.1 ⟨h, a⟩)
    (fun a => hw0 ⟨h, a⟩) (hz.2 h) (hw.2 h) (parMass_pos hw0 h)) (hb h).le

private theorem cross_comb (t : ℝ) :
    cross par b (fun s => (1 - t) * z s + t * u s) w =
      (1 - t) * cross par b z w + t * cross par b u w := by
  simp only [cross, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun h _ => sum_congr rfl fun a _ => by ring

private theorem dotProduct_comb (t : ℝ) (g : (Σ h, A h) → ℝ) :
    (fun s => (1 - t) * z s + t * u s) ⬝ᵥ g = (1 - t) * (z ⬝ᵥ g) + t * (u ⬝ᵥ g) := by
  simp only [dotProduct, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

-- One step, before the limit: moving from the maximizer `x'` toward a plan `u` by `t`, the
-- gain in the linear payoff is bounded by the change of the cross entropies.
private theorem step_le (hb : ∀ h, 0 < b h) {η : ℝ} (hη : 0 < η) {g : (Σ h, A h) → ℝ}
    (hx0 : ∀ s, 0 < x s) (hx' : IsPlan par x')
    (hmax : ∀ z, IsPlan par z → z ⬝ᵥ g - η * seqKL par b z x ≤ x' ⬝ᵥ g - η * seqKL par b x' x)
    (hu : IsPlan par u) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hxt : ∀ s, 0 < (1 - t) * x' s + t * u s) :
    u ⬝ᵥ g - x' ⬝ᵥ g ≤ η * (cross par b u (fun s => (1 - t) * x' s + t * u s) -
      cross par b x' (fun s => (1 - t) * x' s + t * u s) - cross par b u x + cross par b x' x) := by
  set xt := fun s => (1 - t) * x' s + t * u s with hxtdef
  have hxtp : IsPlan par xt := isPlan_comb hx' hu ht0.le ht1
  have h1 := hmax xt hxtp
  have e1 : xt ⬝ᵥ g = (1 - t) * (x' ⬝ᵥ g) + t * (u ⬝ᵥ g) := dotProduct_comb t g
  have e2 : cross par b xt xt = (1 - t) * cross par b x' xt + t * cross par b u xt :=
    cross_comb t
  have e3 : cross par b xt x = (1 - t) * cross par b x' x + t * cross par b u x := cross_comb t
  rw [seqKL_eq_cross hxtp hx0, seqKL_eq_cross hx' hx0, e1, e2, e3] at h1
  have hg : η * cross par b x' xt ≤ η * cross par b x' x' :=
    mul_le_mul_of_nonneg_left (cross_le hb hx' hxtp hxt) hη.le
  have key : t * (u ⬝ᵥ g - x' ⬝ᵥ g) ≤ t * (η * (cross par b u xt - cross par b x' xt -
      cross par b u x + cross par b x' x)) := by
    linear_combination h1 + hg
  exact le_of_mul_le_mul_left key ht0

-- The conditional probabilities along the segment from `x'` to `u` converge to those of `x'`
-- when `x'` has positive entries.
private theorem tendsto_cross_comb (hx'0 : ∀ s, 0 < x' s) (z : (Σ h, A h) → ℝ) :
    Tendsto (fun t => cross par b z (fun s => (1 - t) * x' s + t * u s)) (𝓝[>] 0)
      (𝓝 (cross par b z x')) := by
  refine (tendsto_finsetSum _ fun h _ => (tendsto_finsetSum _ fun a _ => ?_).const_mul _).mono_left
    nhdsWithin_le_nhds
  have hc : ∀ c d : ℝ, Tendsto (fun t : ℝ => (1 - t) * c + t * d) (𝓝 0) (𝓝 c) := fun c d => by
    have : Continuous fun t : ℝ => (1 - t) * c + t * d := by fun_prop
    simpa using this.tendsto 0
  have hm : Tendsto (fun t : ℝ => parMass par (fun s => (1 - t) * x' s + t * u s) h) (𝓝 0)
      (𝓝 (parMass par x' h)) := by
    simp only [parMass_comb]
    exact hc _ _
  exact (((hc _ _).div hm (parMass_pos hx'0 h).ne').log
    (div_pos (hx'0 _) (parMass_pos hx'0 h)).ne').const_mul _

-- One step, after the limit, for a maximizer with positive entries.
private theorem step_le_of_pos (hb : ∀ h, 0 < b h) {η : ℝ} (hη : 0 < η)
    {g : (Σ h, A h) → ℝ} (hx0 : ∀ s, 0 < x s) (hx' : IsPlan par x') (hx'0 : ∀ s, 0 < x' s)
    (hmax : ∀ z, IsPlan par z → z ⬝ᵥ g - η * seqKL par b z x ≤ x' ⬝ᵥ g - η * seqKL par b x' x)
    (hu : IsPlan par u) :
    u ⬝ᵥ g - x' ⬝ᵥ g ≤
      η * (seqKL par b u x - seqKL par b u x' - seqKL par b x' x) := by
  have hlim : Tendsto (fun t => η * (cross par b u (fun s => (1 - t) * x' s + t * u s) -
      cross par b x' (fun s => (1 - t) * x' s + t * u s) - cross par b u x + cross par b x' x))
      (𝓝[>] 0) (𝓝 (η * (cross par b u x' - cross par b x' x' - cross par b u x +
        cross par b x' x))) :=
    ((((tendsto_cross_comb hx'0 u).sub (tendsto_cross_comb hx'0 x')).sub_const _).add_const
      _).const_mul η
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), u ⬝ᵥ g - x' ⬝ᵥ g ≤ η * (cross par b u
      (fun s => (1 - t) * x' s + t * u s) - cross par b x' (fun s => (1 - t) * x' s + t * u s) -
      cross par b u x + cross par b x' x) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact step_le hb hη hx0 hx' hmax hu ht.1 (by linarith [ht.2]) fun s =>
      add_pos_of_pos_of_nonneg (mul_pos (by linarith [ht.2]) (hx'0 s))
        (mul_nonneg ht.1.le (hu.1 s))
  have h := ge_of_tendsto hlim hev
  rw [seqKL_eq_cross hu hx0, seqKL_eq_cross hu hx'0, seqKL_eq_cross hx' hx0]
  convert h using 2
  ring

private theorem sum_le_of_nonpos {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, f i ≤ 0)
    (i : ι) : ∑ j, f j ≤ f i := by
  have := single_le_sum (f := fun j => -f j) (fun j _ => neg_nonneg.2 (hf j)) (mem_univ i)
  simp only [sum_neg_distrib] at this
  linarith

-- The mediant of two fractions is at least the smaller one.
private theorem min_le_mediant {p q m n t : ℝ} (hm : 0 < m) (hn : 0 < n) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    min (p / m) (q / n) ≤ ((1 - t) * p + t * q) / ((1 - t) * m + t * n) := by
  have hd : 0 < (1 - t) * m + t * n := by
    rcases ht0.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hm.le) (mul_pos h hn)
    · rw [← h]
      simpa using hm
  rw [le_div_iff₀ hd]
  have h1 : min (p / m) (q / n) * m ≤ p := (le_div_iff₀ hm).1 (min_le_left _ _)
  have h2 : min (p / m) (q / n) * n ≤ q := (le_div_iff₀ hn).1 (min_le_right _ _)
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - t),
    mul_le_mul_of_nonneg_left h2 ht0]

-- A maximizer of the regularized payoff has positive entries.
private theorem pos_of_max {rank : H → ℕ}
    (hrank : ∀ h h' a, par h = some ⟨h', a⟩ → rank h' < rank h) (hb : ∀ h, 0 < b h) {η : ℝ}
    (hη : 0 < η) {g : (Σ h, A h) → ℝ} (hx : IsPlan par x) (hx0 : ∀ s, 0 < x s)
    (hx' : IsPlan par x')
    (hmax : ∀ z, IsPlan par z → z ⬝ᵥ g - η * seqKL par b z x ≤ x' ⬝ᵥ g - η * seqKL par b x' x) :
    ∀ s, 0 < x' s := by
  classical
  by_contra hneg
  push Not at hneg
  obtain ⟨s₀, hs₀⟩ := hneg
  obtain ⟨⟨h₀, a₀⟩, hsZ, hmin⟩ := exists_min_image (univ.filter fun s => x' s = 0)
    (fun s => rank s.1) ⟨s₀, by simp [le_antisymm hs₀ (hx'.1 s₀)]⟩
  simp only [mem_filter, mem_univ, true_and] at hsZ hmin
  have hm : 0 < parMass par x' h₀ := by
    unfold parMass
    rcases hp : par h₀ with _ | ⟨h', a'⟩
    · exact zero_lt_one
    · rcases (hx'.1 ⟨h', a'⟩).lt_or_eq with h | h
      · exact h
      · exact absurd (hmin ⟨h', a'⟩ h.symm) (not_le.2 (hrank h₀ h' a' hp))
  set m' := parMass par x' h₀ with hm'
  set xs := x ⟨h₀, a₀⟩
  have hxs : 0 < xs := hx0 _
  -- the lower bound of the cross entropy from `x'`
  set L := ∑ h, b h * ∑ a, x' ⟨h, a⟩ * Real.log (min (x' ⟨h, a⟩ / parMass par x' h)
    (x ⟨h, a⟩ / parMass par x h))
  set C := x ⬝ᵥ g - x' ⬝ᵥ g
  have hbound : ∀ t, 0 < t → t ≤ 1 / 2 → C ≤ η * (b h₀ * (xs * Real.log (2 * t * xs / m')) -
      L - cross par b x x + cross par b x' x) := by
    intro t ht0 ht1
    set xt : (Σ h, A h) → ℝ := fun s => (1 - t) * x' s + t * x s with hxt
    have hxt0 : ∀ s, 0 < xt s := fun s =>
      add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hx'.1 s)) (mul_pos ht0 (hx0 s))
    have hxtp : IsPlan par xt := isPlan_comb hx' hx ht0.le (by linarith)
    have hstep := step_le hb hη hx0 hx' hmax hx ht0 (by linarith) hxt0
    have hct : ∀ h a, xt ⟨h, a⟩ / parMass par xt h ≤ 1 := fun h a =>
      (div_le_one (parMass_pos hxt0 h)).2 (le_parMass hxtp h a)
    -- the cross entropy from `x` is at most its term at the zero
    have hB1 : cross par b x xt ≤ b h₀ * (xs * Real.log (2 * t * xs / m')) := by
      have hterm : ∀ h a, x ⟨h, a⟩ * Real.log (xt ⟨h, a⟩ / parMass par xt h) ≤ 0 := fun h a =>
        mul_nonpos_of_nonneg_of_nonpos (hx.1 _)
          (Real.log_nonpos (div_pos (hxt0 _) (parMass_pos hxt0 h)).le (hct h a))
      have h1 : cross par b x xt ≤ b h₀ * ∑ a, x ⟨h₀, a⟩ *
          Real.log (xt ⟨h₀, a⟩ / parMass par xt h₀) :=
        sum_le_of_nonpos (f := fun h => b h * ∑ a, x ⟨h, a⟩ *
          Real.log (xt ⟨h, a⟩ / parMass par xt h))
          (fun h => mul_nonpos_of_nonneg_of_nonpos (hb h).le (sum_nonpos fun a _ => hterm h a)) h₀
      have h2 := sum_le_of_nonpos (hterm h₀) a₀
      have h3 : xt ⟨h₀, a₀⟩ / parMass par xt h₀ ≤ 2 * t * xs / m' := by
        have e : xt ⟨h₀, a₀⟩ = t * xs := by simp [hxt, hsZ, xs]
        have hd : m' / 2 ≤ parMass par xt h₀ := by
          rw [hxt, parMass_comb]
          nlinarith [parMass_nonneg hx h₀]
        rw [e, div_le_div_iff₀ (parMass_pos hxt0 h₀) hm]
        nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 2 * t * xs)]
      have h4 := Real.log_le_log (div_pos (hxt0 _) (parMass_pos hxt0 h₀)) h3
      have h5 := mul_le_mul_of_nonneg_left h4 hxs.le
      calc cross par b x xt ≤ b h₀ * ∑ a, x ⟨h₀, a⟩ *
            Real.log (xt ⟨h₀, a⟩ / parMass par xt h₀) := h1
        _ ≤ b h₀ * (xs * Real.log (2 * t * xs / m')) :=
            mul_le_mul_of_nonneg_left (h2.trans h5) (hb h₀).le
    -- the cross entropy from `x'` is bounded below
    have hB2 : L ≤ cross par b x' xt := by
      refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (hb h).le
      rcases (hx'.1 ⟨h, a⟩).lt_or_eq with hpos | hzero
      · have hmh := hpos.trans_le (le_parMass hx' h a)
        have hmin0 : 0 < min (x' ⟨h, a⟩ / parMass par x' h) (x ⟨h, a⟩ / parMass par x h) :=
          lt_min (div_pos hpos hmh) (div_pos (hx0 _) (parMass_pos (par := par) hx0 h))
        refine mul_le_mul_of_nonneg_left (Real.log_le_log hmin0 ?_) hpos.le
        have := min_le_mediant (p := x' ⟨h, a⟩) (q := x ⟨h, a⟩) hmh (parMass_pos (par := par) hx0 h)
          ht0.le (by linarith : t ≤ 1)
        rwa [← parMass_comb] at this
      · rw [← hzero]
        simp
    have := mul_le_mul_of_nonneg_left (by linarith : cross par b x xt - cross par b x' xt -
      cross par b x x + cross par b x' x ≤ b h₀ * (xs * Real.log (2 * t * xs / m')) - L -
      cross par b x x + cross par b x' x) hη.le
    exact hstep.trans this
  -- the bound tends to `-∞`
  have hlin : Tendsto (fun t : ℝ => 2 * t * xs / m') (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => 2 * t * xs / m' := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos (mul_pos (mul_pos two_pos ht) hxs) hm
  have hR : Tendsto (fun t : ℝ => η * (b h₀ * (xs * Real.log (2 * t * xs / m')) - L -
      cross par b x x + cross par b x' x)) (𝓝[>] 0) atBot := by
    have h1 := (Real.tendsto_log_nhdsGT_zero.comp hlin).const_mul_atBot hxs
    have h2 := h1.const_mul_atBot (hb h₀)
    have h3 := tendsto_atBot_add_const_right _ (cross par b x' x)
      (tendsto_atBot_add_const_right _ (-cross par b x x) (tendsto_atBot_add_const_right _ (-L) h2))
    refine (h3.const_mul_atBot hη).congr fun t => ?_
    simp only [Function.comp_apply]
    ring
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 (1 / 2) :=
    Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨t, ht, hlt⟩ := (hI.and (hR.eventually (eventually_lt_atBot C))).exists
  linarith [hbound t ht.1 ht.2]

end Step

/-! ### Linear programming over plans -/

section LP

variable [Fintype H] [∀ h, Fintype (A h)] {par : H → Option (Σ h, A h)}

open Classical in
-- The matrix of the flow constraints of the plans.
private noncomputable def flowMat (par : H → Option (Σ h, A h)) : Matrix H (Σ h, A h) ℝ :=
  fun h s => (if s.1 = h then 1 else 0) - (if par h = some s then 1 else 0)

-- The right-hand side of the flow constraints.
private noncomputable def flowRhs (par : H → Option (Σ h, A h)) (h : H) : ℝ :=
  (par h).elim 1 fun _ => 0

private theorem flowMat_mulVec (x : (Σ h, A h) → ℝ) (h : H) :
    (flowMat par *ᵥ x) h = ∑ a, x ⟨h, a⟩ - parMass par x h + flowRhs par h := by
  classical
  have e1 : ∑ s : Σ h, A h, (if s.1 = h then (1 : ℝ) else 0) * x s = ∑ a, x ⟨h, a⟩ := by
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single h (fun h' _ hne => by simp [hne]) (by simp)]
    simp
  have e2 : ∑ s : Σ h, A h, (if par h = some s then (1 : ℝ) else 0) * x s =
      parMass par x h - flowRhs par h := by
    unfold parMass flowRhs
    rcases par h with _ | s
    · simp
    · simp
  simp only [flowMat, mulVec, dotProduct, sub_mul, sum_sub_distrib, e1, e2]
  ring

private theorem isPlan_iff (x : (Σ h, A h) → ℝ) :
    IsPlan par x ↔ (∀ s, 0 ≤ x s) ∧ ∀ h, (flowMat par *ᵥ x) h = flowRhs par h := by
  simp only [IsPlan, flowMat_mulVec]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, fun h => by rw [h1 h]; ring⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0, fun h => by linarith [h1 h]⟩

-- Weak duality for the flow constraints.
private theorem dotProduct_flow {y : (Σ h, A h) → ℝ} (hy : IsPlan par y) (w : H → ℝ) :
    y ⬝ᵥ ((flowMat par)ᵀ *ᵥ w) = flowRhs par ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]
  congr 1
  funext h
  exact ((isPlan_iff y).1 hy).2 h

-- Duality for a linear function bounded below on the plans that vanish on `Z`.
private theorem exists_dual_of_le (c : (Σ h, A h) → ℝ) (m : ℝ) (Z : Finset (Σ h, A h))
    (hfeas : ∃ y, IsPlan par y ∧ ∀ t ∈ Z, y t = 0)
    (hbd : ∀ y, IsPlan par y → (∀ t ∈ Z, y t = 0) → m ≤ y ⬝ᵥ c) :
    ∃ (w : H → ℝ) (l : (Σ h, A h) → ℝ), (∀ t, 0 ≤ l t) ∧ (∀ t, t ∉ Z → l t = 0) ∧
      (∀ t, ((flowMat par)ᵀ *ᵥ w) t ≤ c t + l t) ∧ m ≤ flowRhs par ⬝ᵥ w := by
  classical
  let M : Matrix ((H ⊕ H) ⊕ (Σ h, A h)) (Σ h, A h) ℝ := Matrix.of fun r t => match r with
    | .inl (.inl h) => flowMat par h t
    | .inl (.inr h) => -flowMat par h t
    | .inr t' => if t' = t then (if t ∈ Z then 1 else 0) else 0
  let rhs : (H ⊕ H) ⊕ (Σ h, A h) → ℝ := fun r => match r with
    | .inl (.inl h) => flowRhs par h
    | .inl (.inr h) => -flowRhs par h
    | .inr _ => 0
  have hM1 : ∀ y h, (M *ᵥ y) (.inl (.inl h)) = (flowMat par *ᵥ y) h := fun y h => by
    simp [M, mulVec, dotProduct]
  have hM2 : ∀ y h, (M *ᵥ y) (.inl (.inr h)) = -(flowMat par *ᵥ y) h := fun y h => by
    simp [M, mulVec, dotProduct]
  have hM3 : ∀ y t, (M *ᵥ y) (.inr t) = if t ∈ Z then y t else 0 := fun y t => by
    simp only [M, mulVec, dotProduct, of_apply]
    rw [Finset.sum_eq_single t (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
    by_cases ht : t ∈ Z <;> simp [ht]
  have hfeasM : ∀ y : (Σ h, A h) → ℝ, (∀ t, 0 ≤ y t) → (∀ r, (M *ᵥ y) r ≤ rhs r) →
      IsPlan par y ∧ ∀ t ∈ Z, y t = 0 := by
    intro y hy0 hy
    refine ⟨(isPlan_iff y).2 ⟨hy0, fun h => le_antisymm ?_ ?_⟩, fun t ht => ?_⟩
    · simpa [hM1] using hy (.inl (.inl h))
    · have := hy (.inl (.inr h))
      rw [hM2] at this
      simp only [rhs] at this
      linarith
    · have := hy (.inr t)
      rw [hM3] at this
      simp only [ht, ↓reduceIte] at this
      exact le_antisymm this (hy0 t)
  obtain ⟨y₀, hy₀, hy₀Z⟩ := hfeas
  obtain ⟨xo, d, hxo0, hxo, hd0, hdual, hobj⟩ :=
    MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype M rhs
      (fun t => -c t)
      ⟨y₀, hy₀.1, fun r => by
        rcases r with (h | h) | t
        · rw [hM1, ((isPlan_iff y₀).1 hy₀).2 h]
        · rw [hM2, ((isPlan_iff y₀).1 hy₀).2 h]
        · rw [hM3]
          split_ifs with ht
          · exact (hy₀Z t ht).le
          · exact le_rfl⟩
      ⟨-m, fun y hy0 hy => by
        obtain ⟨hp, hz⟩ := hfeasM y hy0 hy
        have := hbd y hp hz
        simp only [dotProduct, neg_mul, sum_neg_distrib] at this ⊢
        rw [show ∑ i, y i * c i = ∑ i, c i * y i from sum_congr rfl fun i _ => mul_comm _ _]
          at this
        linarith⟩
  set w : H → ℝ := fun h => d (.inl (.inr h)) - d (.inl (.inl h)) with hw
  set l : (Σ h, A h) → ℝ := fun t => if t ∈ Z then d (.inr t) else 0 with hl
  have hMt : ∀ t, (Mᵀ *ᵥ d) t = -((flowMat par)ᵀ *ᵥ w) t + l t := by
    intro t
    have e3 : ∑ t' : Σ h, A h, (if t' = t then (if t ∈ Z then (1 : ℝ) else 0) else 0) *
        d (.inr t') = l t := by
      rw [Finset.sum_eq_single t (fun i _ hi => by simp [hi]) (by simp)]
      simp only [hl, ↓reduceIte]
      split_ifs <;> simp
    simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, M, of_apply, e3, hw,
      mul_sub, sum_sub_distrib, neg_mul, sum_neg_distrib]
    ring
  have hrhs : rhs ⬝ᵥ d = -(flowRhs par ⬝ᵥ w) := by
    simp only [dotProduct, Fintype.sum_sum_type, rhs, hw, mul_sub, sum_sub_distrib, neg_mul,
      sum_neg_distrib, zero_mul, sum_const_zero, add_zero]
    ring
  obtain ⟨hpo, hzo⟩ := hfeasM xo hxo0 hxo
  have hmo := hbd xo hpo hzo
  refine ⟨w, l, fun t => ?_, fun t ht => by simp [hl, ht], fun t => ?_, ?_⟩
  · simp only [hl]
    split_ifs
    · exact hd0 _
    · exact le_rfl
  · have := hdual t
    rw [hMt] at this
    linarith
  · have e : (fun t => -c t) ⬝ᵥ xo = -(xo ⬝ᵥ c) := by
      simp only [dotProduct]
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [e, hrhs] at hobj
    linarith

-- The dual certificate bounds the function below on all plans, with a penalty on `Z`.
private theorem le_of_dual {c l : (Σ h, A h) → ℝ} {w : H → ℝ} {m : ℝ}
    (hl : ∀ t, ((flowMat par)ᵀ *ᵥ w) t ≤ c t + l t) (hm : m ≤ flowRhs par ⬝ᵥ w)
    {y : (Σ h, A h) → ℝ} (hy : IsPlan par y) : m - l ⬝ᵥ y ≤ y ⬝ᵥ c := by
  have h1 : y ⬝ᵥ ((flowMat par)ᵀ *ᵥ w) ≤ y ⬝ᵥ c + l ⬝ᵥ y := by
    simp only [dotProduct, ← sum_add_distrib]
    exact sum_le_sum fun t _ => by nlinarith [hl t, hy.1 t]
  rw [dotProduct_flow hy] at h1
  linarith

-- A linear function bounded below on the plans that vanish on `Z` is bounded below on all
-- plans, up to a multiple of their mass on `Z`.
private theorem exists_penalty (c : (Σ h, A h) → ℝ) (m : ℝ) (Z : Finset (Σ h, A h))
    (hfeas : ∃ y, IsPlan par y ∧ ∀ t ∈ Z, y t = 0)
    (hbd : ∀ y, IsPlan par y → (∀ t ∈ Z, y t = 0) → m ≤ y ⬝ᵥ c) :
    ∃ K, 0 ≤ K ∧ ∀ y, IsPlan par y → m - K * ∑ t ∈ Z, y t ≤ y ⬝ᵥ c := by
  obtain ⟨w, l, hl0, hlZ, hl, hm⟩ := exists_dual_of_le c m Z hfeas hbd
  refine ⟨∑ t, l t, sum_nonneg fun t _ => hl0 t, fun y hy => ?_⟩
  have h := le_of_dual hl hm hy
  have h2 : l ⬝ᵥ y ≤ (∑ t, l t) * ∑ t ∈ Z, y t := by
    classical
    rw [dotProduct, ← sum_subset (subset_univ Z) fun t _ ht => by rw [hlZ t ht, zero_mul],
      mul_sum]
    refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ (hy.1 t)
    exact single_le_sum (fun t _ => hl0 t) (mem_univ t)
  linarith

end LP

/-! ### Convergence tools -/

section Tools

-- A nonnegative sequence that grows at most by the terms of a summable sequence, and tends to `0`
-- along a subsequence, tends to `0`.
private theorem tendsto_zero_of_le_add {f e : ℕ → ℝ} (h0 : ∀ k, 0 ≤ f k) (he0 : ∀ k, 0 ≤ e k)
    (he : Summable e) (hf : ∀ k, f (k + 1) ≤ f k + e k) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (f ∘ φ) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hle : ∀ m d, f (m + d) ≤ f m + ∑' l, e (l + m) := by
    intro m d
    have h1 : f (m + d) ≤ f m + ∑ l ∈ range d, e (l + m) := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc, sum_range_succ, add_comm d m]
        linarith [hf (m + d)]
    have h2 : ∑ l ∈ range d, e (l + m) ≤ ∑' l, e (l + m) :=
      ((summable_nat_add_iff m).2 he).sum_le_tsum _ fun l _ => he0 _
    linarith
  have hT := (hlim.add ((tendsto_sum_nat_add e).comp hφ.tendsto_atTop))
  rw [add_zero] at hT
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hT ε hε
  refine ⟨φ n, fun k hk => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := hn n le_rfl
  have hT0 : 0 ≤ ∑' l, e (l + φ n) := tsum_nonneg fun l => he0 _
  simp only [Function.comp_apply, Real.dist_eq, sub_zero] at h ⊢
  rw [abs_of_nonneg (h0 _)]
  rw [abs_of_nonneg (add_nonneg (h0 _) hT0)] at h
  exact (hle (φ n) d).trans_lt h

-- The terms of a series whose partial sums are bounded above cannot converge to a positive limit.
private theorem le_zero_of_sum_le {a : ℕ → ℝ} {L C : ℝ} (ha : Tendsto a atTop (𝓝 L))
    (hsum : ∀ K, ∑ k ∈ range K, a k ≤ C) : L ≤ 0 := by
  have h1 := Filter.Tendsto.cesaro ha
  have h2 : Tendsto (fun K : ℕ => C / K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine le_of_tendsto_of_tendsto h1 h2 (eventually_atTop.2 ⟨1, fun K hK => ?_⟩)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  change (K : ℝ)⁻¹ * ∑ i ∈ range K, a i ≤ C / K
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hsum K) hK'.le

-- The logarithm is Lipschitz on `[ε, ∞)`.
private theorem abs_log_sub_log_le {a b ε : ℝ} (hε : 0 < ε) (ha : ε ≤ a) (hb : ε ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / ε := by
  have ha0 := hε.trans_le ha
  have hb0 := hε.trans_le hb
  have h1 : Real.log a - Real.log b ≤ |a - b| / ε := by
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
    rw [div_sub_one hb0.ne']
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hε hb).trans' (div_le_div_of_nonneg_right
      (le_abs_self _) hb0.le)
  have h2 : Real.log b - Real.log a ≤ |a - b| / ε := by
    rw [← Real.log_div hb0.ne' ha0.ne', abs_sub_comm]
    refine (Real.log_le_sub_one_of_pos (div_pos hb0 ha0)).trans ?_
    rw [div_sub_one ha0.ne']
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hε ha).trans' (div_le_div_of_nonneg_right
      (le_abs_self _) ha0.le)
  exact abs_sub_le_iff.2 ⟨h1, h2⟩

end Tools

/-! ### Divergences and distances -/

section Distances

variable [Fintype H] [∀ h, Fintype (A h)] {par : H → Option (Σ h, A h)} {b : H → ℝ}
  {x x' xs : (Σ h, A h) → ℝ}

-- The term of the relative entropy at one information set.
private noncomputable def term (par : H → Option (Σ h, A h)) (x x' : (Σ h, A h) → ℝ) (h : H) : ℝ :=
  ∑ a, x ⟨h, a⟩ * (Real.log (x ⟨h, a⟩ / parMass par x h) - Real.log (x' ⟨h, a⟩ / parMass par x' h))

omit [Fintype H] in
private theorem term_nonneg (hx : IsPlan par x) (hx' : IsPlan par x') (hx'0 : ∀ s, 0 < x' s)
    (h : H) : 0 ≤ term par x x' h := by
  simp only [term, mul_sub, sum_sub_distrib, sub_nonneg]
  exact sum_mul_log_le (fun a => hx.1 ⟨h, a⟩) (fun a => hx'0 ⟨h, a⟩) (hx.2 h) (hx'.2 h)
    (parMass_pos hx'0 h)

private theorem term_le (hb : ∀ h, 0 < b h) (hx : IsPlan par x) (hx' : IsPlan par x')
    (hx'0 : ∀ s, 0 < x' s) (h : H) : term par x x' h ≤ seqKL par b x x' / b h := by
  rw [le_div_iff₀ (hb h), mul_comm, seqKL_eq hx hx'0]
  exact single_le_sum (f := fun h => b h * term par x x' h)
    (fun h _ => mul_nonneg (hb h).le (term_nonneg hx hx' hx'0 h)) (mem_univ h)

-- A bound on the relative entropy from `xs` bounds the conditional probabilities below on the
-- support of `xs`.
private theorem exp_le_cond (hb : ∀ h, 0 < b h) (hxs : IsPlan par xs) (hx : IsPlan par x)
    (hx0 : ∀ s, 0 < x s) {C : ℝ} (hC : seqKL par b xs x ≤ C) {h : H} {a : A h}
    (ha : 0 < xs ⟨h, a⟩) :
    Real.exp (-(C / b h - ∑ a', xs ⟨h, a'⟩ * Real.log (xs ⟨h, a'⟩ / parMass par xs h)) /
      xs ⟨h, a⟩) ≤ x ⟨h, a⟩ / parMass par x h := by
  have hc : ∀ a', 0 < x ⟨h, a'⟩ / parMass par x h := fun a' => div_pos (hx0 _) (parMass_pos hx0 h)
  have hd := term_le hb hxs hx hx0 h
  have hterm : ∀ a', 0 ≤ -(xs ⟨h, a'⟩ * Real.log (x ⟨h, a'⟩ / parMass par x h)) := fun a' =>
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hxs.1 _) (Real.log_nonpos (hc a').le
      ((div_le_one (parMass_pos hx0 h)).2 (le_parMass hx h a'))))
  have h1 := single_le_sum (fun a' _ => hterm a') (mem_univ a)
  simp only [term, mul_sub, sum_sub_distrib] at hd
  rw [sum_neg_distrib] at h1
  rw [← Real.exp_log (hc a), Real.exp_le_exp, div_le_iff₀ ha]
  have := hd.trans (div_le_div_of_nonneg_right hC (hb h).le)
  nlinarith

-- Lower bounds, uniform over the plans close to `xs` in relative entropy, on the support of `xs`.
private theorem exists_lower {rank : H → ℕ}
    (hrank : ∀ h h' a, par h = some ⟨h', a⟩ → rank h' < rank h) (hb : ∀ h, 0 < b h)
    (hxs : IsPlan par xs) (C : ℝ) :
    ∃ ε, 0 < ε ∧ ∀ x, IsPlan par x → (∀ s, 0 < x s) → seqKL par b xs x ≤ C →
      ∀ s, 0 < xs s → ε ≤ x s / parMass par x s.1 ∧ ε ≤ x s := by
  classical
  set B : (Σ h, A h) → ℝ := fun s => if 0 < xs s then min 1 (Real.exp
    (-(C / b s.1 - ∑ a', xs ⟨s.1, a'⟩ * Real.log (xs ⟨s.1, a'⟩ / parMass par xs s.1)) /
      xs s)) else 1 with hB
  have hB0 : ∀ s, 0 < B s := fun s => by
    simp only [hB]
    split_ifs
    · exact lt_min one_pos (Real.exp_pos _)
    · exact one_pos
  have hB1 : ∀ s, B s ≤ 1 := fun s => by
    simp only [hB]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  set c := ∏ s, B s with hc
  have hc0 : 0 < c := prod_pos fun s _ => hB0 s
  have hc1 : ∀ s, c ≤ B s := fun s => by
    rw [hc, ← mul_prod_erase univ B (mem_univ s)]
    exact mul_le_of_le_one_right (hB0 s).le (prod_le_one₀ (fun t _ => (hB0 t).le)
      fun t _ => hB1 t)
  have hc1' : c ≤ 1 := prod_le_one₀ (fun t _ => (hB0 t).le) fun t _ => hB1 t
  set R := univ.sup rank
  refine ⟨c ^ (R + 1), pow_pos hc0 _, fun x hx hx0 hC => ?_⟩
  have hcond : ∀ s, 0 < xs s → c ≤ x s / parMass par x s.1 := fun s hs => by
    refine (hc1 s).trans ?_
    simp only [hB, hs, ↓reduceIte]
    exact (min_le_right _ _).trans (exp_le_cond hb hxs hx hx0 hC hs)
  have hmass : ∀ n h, rank h = n → ∀ a, 0 < xs ⟨h, a⟩ → c ^ (n + 1) ≤ x ⟨h, a⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h hn a ha
      have hm := parMass_pos (par := par) hx0 h
      have hpar : c ^ n ≤ parMass par x h := by
        unfold parMass
        rcases hp : par h with _ | ⟨h', a'⟩
        · exact pow_le_one₀ hc0.le hc1'
        · have hr := hrank h h' a' hp
          have ha' : 0 < xs ⟨h', a'⟩ := by
            have := le_parMass hxs h a
            unfold parMass at this
            rw [hp] at this
            exact ha.trans_le this
          exact (pow_le_pow_of_le_one hc0.le hc1' (by omega : rank h' + 1 ≤ n)).trans
            (ih (rank h') (hn ▸ hr) h' rfl a' ha')
      have hca := hcond ⟨h, a⟩ ha
      rw [le_div_iff₀ hm] at hca
      calc c ^ (n + 1) = c ^ n * c := pow_succ _ _
        _ ≤ parMass par x h * c := mul_le_mul_of_nonneg_right hpar hc0.le
        _ ≤ x ⟨h, a⟩ := by linarith
  intro s hs
  have hR : rank s.1 ≤ R := le_sup (mem_univ s.1)
  refine ⟨((pow_le_pow_of_le_one hc0.le hc1' (by omega : 1 ≤ R + 1)).trans (by simp)).trans
    (hcond s hs), ?_⟩
  exact (pow_le_pow_of_le_one hc0.le hc1' (by omega : rank s.1 + 1 ≤ R + 1)).trans
    (hmass _ s.1 rfl s.2 hs)

omit [Fintype H] in
-- Pinsker's inequality at one information set reached with positive mass.
private theorem sq_sum_abs_cond_le (hx : IsPlan par x) (hx' : IsPlan par x')
    (hx'0 : ∀ s, 0 < x' s) (h : H) (hm0 : 0 < parMass par x h) :
    (∑ a, |x ⟨h, a⟩ / parMass par x h - x' ⟨h, a⟩ / parMass par x' h|) ^ 2 ≤
      2 * (term par x x' h / parMass par x h) := by
  set m := parMass par x h with hm
  set m' := parMass par x' h with hm'
  have hm'0 : 0 < m' := parMass_pos hx'0 h
  obtain ⟨a₀, -, -⟩ := (sum_pos_iff_of_nonneg fun a _ => hx.1 ⟨h, a⟩).1
    (by rw [hx.2 h]; exact hm0)
  have : Nonempty (A h) := ⟨a₀⟩
  set p : A h → ℝ := fun a => x ⟨h, a⟩ / m with hp
  set q : A h → ℝ := fun a => x' ⟨h, a⟩ / m' with hq
  have hp0 : ∀ a, 0 ≤ p a := fun a => div_nonneg (hx.1 _) hm0.le
  have hq0 : ∀ a, 0 < q a := fun a => div_pos (hx'0 _) hm'0
  have hp1 : ∑ a, p a = 1 := by rw [hp, ← sum_div, hx.2 h, div_self hm0.ne']
  have hq1 : ∑ a, q a = 1 := by rw [hq, ← sum_div, hx'.2 h, div_self hm'0.ne']
  have hpin := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_nonneg p q hp0
    hq0 hp1 hq1
  have hKL : ∑ a, p a * Real.log (p a / q a) = term par x x' h / m := by
    rw [term, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rcases (hx.1 ⟨h, a⟩).lt_or_eq with hxa | hxa
    · rw [Real.log_div (div_pos hxa hm0).ne' (hq0 a).ne', hp, hq]
      ring
    · simp [hp, ← hxa]
  rwa [hKL] at hpin

omit [Fintype H] in
-- At one information set, the `ℓ¹` distance of two plans is at most the distance of the masses
-- that lead to it plus the square root of twice the relative entropy term there.
private theorem sum_abs_sub_le (hx : IsPlan par x) (hx' : IsPlan par x') (hx'0 : ∀ s, 0 < x' s)
    (h : H) (hle : parMass par x h ≤ 1) :
    ∑ a, |x ⟨h, a⟩ - x' ⟨h, a⟩| ≤ |parMass par x h - parMass par x' h| +
      Real.sqrt (2 * term par x x' h) := by
  set m := parMass par x h with hm
  set m' := parMass par x' h with hm'
  have hm'0 : 0 < m' := parMass_pos hx'0 h
  have hsq := Real.sqrt_nonneg (2 * term par x x' h)
  rcases (parMass_nonneg hx h).lt_or_eq with hm0 | hm0
  · have hpin := sq_sum_abs_cond_le hx hx' hx'0 h hm0
    set p : A h → ℝ := fun a => x ⟨h, a⟩ / m with hp
    set q : A h → ℝ := fun a => x' ⟨h, a⟩ / m' with hq
    have hq0 : ∀ a, 0 < q a := fun a => div_pos (hx'0 _) hm'0
    have hq1 : ∑ a, q a = 1 := by rw [hq, ← sum_div, hx'.2 h, div_self hm'0.ne']
    have htri : ∀ a, |x ⟨h, a⟩ - x' ⟨h, a⟩| ≤ m * |p a - q a| + |m - m'| * q a := by
      intro a
      have e : x ⟨h, a⟩ - x' ⟨h, a⟩ = m * (p a - q a) + (m - m') * q a := by
        have h1 : m ≠ 0 := hm0.ne'
        have h2 : m' ≠ 0 := hm'0.ne'
        simp only [hp, hq]
        field_simp
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hm0, abs_of_pos (hq0 a)]
    have hsum : ∑ a, |x ⟨h, a⟩ - x' ⟨h, a⟩| ≤ m * ∑ a, |p a - q a| + |m - m'| := by
      calc ∑ a, |x ⟨h, a⟩ - x' ⟨h, a⟩| ≤ ∑ a, (m * |p a - q a| + |m - m'| * q a) :=
            sum_le_sum fun a _ => htri a
        _ = m * ∑ a, |p a - q a| + |m - m'| := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum, hq1, mul_one]
    have hterm0 : 0 ≤ term par x x' h := term_nonneg hx hx' hx'0 h
    have hsq' : m * ∑ a, |p a - q a| ≤ Real.sqrt (2 * term par x x' h) := by
      refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
      calc (m * ∑ a, |p a - q a|) ^ 2 = m ^ 2 * (∑ a, |p a - q a|) ^ 2 := by ring
        _ ≤ m ^ 2 * (2 * (term par x x' h / m)) :=
            mul_le_mul_of_nonneg_left hpin (sq_nonneg _)
        _ = 2 * term par x x' h * m := by field_simp
        _ ≤ 2 * term par x x' h * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 * term par x x' h := mul_one _
    linarith
  · have hz : ∀ a, x ⟨h, a⟩ = 0 := fun a => (sum_eq_zero_iff_of_nonneg fun a _ => hx.1 ⟨h, a⟩).1
      ((hx.2 h).trans hm0.symm) a (mem_univ a)
    simp only [hz, zero_sub, abs_neg]
    have hm00 : m = 0 := by rw [hm]; exact hm0.symm
    rw [hm00, zero_sub, abs_neg, abs_of_pos hm'0]
    have : ∑ a, |x' ⟨h, a⟩| = m' := by
      rw [hm', ← hx'.2 h]
      exact sum_congr rfl fun a _ => abs_of_pos (hx'0 _)
    linarith

-- If the relative entropy from `xb` tends to `0`, the plans converge to `xb`.
private theorem tendsto_of_seqKL {rank : H → ℕ}
    (hrank : ∀ h h' a, par h = some ⟨h', a⟩ → rank h' < rank h) (hb : ∀ h, 0 < b h)
    {xb : (Σ h, A h) → ℝ} (hxb : IsPlan par xb) {x : ℕ → (Σ h, A h) → ℝ}
    (hx : ∀ n, IsPlan par (x n)) (hx0 : ∀ n s, 0 < x n s)
    (hD : Tendsto (fun n => seqKL par b xb (x n)) atTop (𝓝 0)) (s : Σ h, A h) :
    Tendsto (fun n => x n s) atTop (𝓝 (xb s)) := by
  have key : ∀ k h, rank h = k →
      Tendsto (fun n => ∑ a, |xb ⟨h, a⟩ - x n ⟨h, a⟩|) atTop (𝓝 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro h hk
      have hpar : Tendsto (fun n => |parMass par xb h - parMass par (x n) h|) atTop (𝓝 0) := by
        unfold parMass
        rcases hp : par h with _ | ⟨h', a'⟩
        · simp
        · have hr := hrank h h' a' hp
          refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) (ih (rank h') (hk ▸ hr) h' rfl)
          exact single_le_sum (f := fun a => |xb ⟨h', a⟩ - x n ⟨h', a⟩|)
            (fun a _ => abs_nonneg _) (mem_univ a')
      have hsq : Tendsto (fun n => Real.sqrt (2 * (seqKL par b xb (x n) / b h))) atTop (𝓝 0) := by
        have := ((hD.div_const (b h)).const_mul 2).sqrt
        simpa using this
      have h0 := hpar.add hsq
      rw [add_zero] at h0
      refine squeeze_zero (fun n => sum_nonneg fun a _ => abs_nonneg _) (fun n => ?_) h0
      refine (sum_abs_sub_le hxb (hx n) (hx0 n) h (parMass_le_one hrank hxb h)).trans ?_
      gcongr
      exact term_le hb hxb (hx n) (hx0 n) h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (key _ s.1 rfl)
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact single_le_sum (f := fun a => |xb ⟨s.1, a⟩ - x n ⟨s.1, a⟩|) (fun a _ => abs_nonneg _)
    (mem_univ s.2)

-- If the plans converge to `xb`, the relative entropy from `xb` tends to `0`.
private theorem tendsto_seqKL_of_tendsto {xb : (Σ h, A h) → ℝ} (hxb : IsPlan par xb)
    {x : ℕ → (Σ h, A h) → ℝ} (hlim : ∀ s, Tendsto (fun n => x n s) atTop (𝓝 (xb s))) :
    Tendsto (fun n => seqKL par b xb (x n)) atTop (𝓝 0) := by
  have hm : ∀ h, Tendsto (fun n => parMass par (x n) h) atTop (𝓝 (parMass par xb h)) := by
    intro h
    unfold parMass
    cases par h with
    | none => exact tendsto_const_nhds
    | some s => exact hlim s
  have hterm : ∀ h a, Tendsto (fun n => xb ⟨h, a⟩ * Real.log ((xb ⟨h, a⟩ / parMass par xb h) /
      (x n ⟨h, a⟩ / parMass par (x n) h))) atTop (𝓝 0) := by
    intro h a
    rcases (hxb.1 ⟨h, a⟩).lt_or_eq with hpos | hzero
    · have hmb := hpos.trans_le (le_parMass hxb h a)
      have hc : 0 < xb ⟨h, a⟩ / parMass par xb h := div_pos hpos hmb
      have h1 : Tendsto (fun n => (xb ⟨h, a⟩ / parMass par xb h) /
          (x n ⟨h, a⟩ / parMass par (x n) h)) atTop (𝓝 1) := by
        have := tendsto_const_nhds (x := xb ⟨h, a⟩ / parMass par xb h) |>.div
          ((hlim ⟨h, a⟩).div (hm h) hmb.ne') hc.ne'
        rwa [div_self hc.ne'] at this
      have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at h2
      simpa using h2.const_mul (xb ⟨h, a⟩)
    · simp [← hzero]
  have := tendsto_finsetSum (univ : Finset H) fun h _ =>
    (tendsto_finsetSum (univ : Finset (A h)) fun a _ => hterm h a).const_mul (b h)
  simpa [seqKL] using this

-- Along a run that stays close to `xs` and whose steps vanish, the change of the relative entropy
-- from a plan supported in the support of `xs` vanishes.
private theorem tendsto_seqKL_sub {rank : H → ℕ}
    (hrank : ∀ h h' a, par h = some ⟨h', a⟩ → rank h' < rank h) (hb : ∀ h, 0 < b h)
    (hxs : IsPlan par xs) {x : ℕ → (Σ h, A h) → ℝ} (hx : ∀ k, IsPlan par (x k))
    (hx0 : ∀ k s, 0 < x k s) {C : ℝ} (hC : ∀ k, seqKL par b xs (x k) ≤ C)
    (hstep : Tendsto (fun k => seqKL par b (x (k + 1)) (x k)) atTop (𝓝 0)) {u : (Σ h, A h) → ℝ}
    (hu : IsPlan par u) (hsupp : ∀ s, 0 < u s → 0 < xs s) :
    Tendsto (fun k => seqKL par b u (x k) - seqKL par b u (x (k + 1))) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hlow⟩ := exists_lower hrank hb hxs C
  set c : ℕ → (Σ h, A h) → ℝ := fun k s => x k s / parMass par (x k) s.1 with hc
  have e : ∀ k, seqKL par b u (x k) - seqKL par b u (x (k + 1)) =
      ∑ h, b h * ∑ a, u ⟨h, a⟩ * (Real.log (c (k + 1) ⟨h, a⟩) - Real.log (c k ⟨h, a⟩)) := by
    intro k
    rw [seqKL_eq hu (hx0 k), seqKL_eq hu (hx0 (k + 1)), ← sum_sub_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    simp only [hc]
    ring
  simp only [e]
  rw [show (0 : ℝ) = ∑ h : H, b h * ∑ a : A h, 0 by simp]
  refine tendsto_finsetSum _ fun h _ => (tendsto_finsetSum _ fun a _ => ?_).const_mul (b h)
  rcases (hu.1 ⟨h, a⟩).lt_or_eq with hpos | hzero
  · have hxs0 := hsupp _ hpos
    -- the bound on the change of the conditional probability
    set B : ℕ → ℝ := fun k => u ⟨h, a⟩ * (Real.sqrt (2 * (seqKL par b (x (k + 1)) (x k) / b h /
      ε)) / ε) with hB
    have hBlim : Tendsto B atTop (𝓝 0) := by
      have := ((((hstep.div_const (b h)).div_const ε).const_mul 2).sqrt.div_const ε).const_mul
        (u ⟨h, a⟩)
      simpa [hB] using this
    refine squeeze_zero_norm (fun k => ?_) hBlim
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    obtain ⟨hc1, hm1⟩ := hlow (x (k + 1)) (hx _) (hx0 _) (hC _) ⟨h, a⟩ hxs0
    obtain ⟨hc0, -⟩ := hlow (x k) (hx _) (hx0 _) (hC _) ⟨h, a⟩ hxs0
    refine (abs_log_sub_log_le hε hc1 hc0).trans (div_le_div_of_nonneg_right ?_ hε.le)
    have hm : ε ≤ parMass par (x (k + 1)) h := hm1.trans (le_parMass (hx _) h a)
    have hpin := sq_sum_abs_cond_le (hx (k + 1)) (hx k) (hx0 k) h (hε.trans_le hm)
    have h1 : |c (k + 1) ⟨h, a⟩ - c k ⟨h, a⟩| ≤
        ∑ a', |x (k + 1) ⟨h, a'⟩ / parMass par (x (k + 1)) h - x k ⟨h, a'⟩ / parMass par (x k) h|
      := single_le_sum (f := fun a' => |x (k + 1) ⟨h, a'⟩ / parMass par (x (k + 1)) h -
        x k ⟨h, a'⟩ / parMass par (x k) h|) (fun a' _ => abs_nonneg _) (mem_univ a)
    refine h1.trans ((le_abs_self _).trans (Real.abs_le_sqrt (hpin.trans ?_)))
    have ht := term_le hb (hx (k + 1)) (hx k) (hx0 k) h
    have ht0 := term_nonneg (hx (k + 1)) (hx k) (hx0 k) h
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc term par (x (k + 1)) (x k) h / parMass par (x (k + 1)) h
        ≤ term par (x (k + 1)) (x k) h / ε := div_le_div_of_nonneg_left ht0 hε hm
      _ ≤ seqKL par b (x (k + 1)) (x k) / b h / ε := div_le_div_of_nonneg_right ht hε.le
  · simp [← hzero]

end Distances

/-! ### Strictly complementary equilibria of the sequence form -/

section Game

variable {H₁ : Type*} {A₁ : H₁ → Type*} [Fintype H₁] [∀ h, Fintype (A₁ h)]
  {par₁ : H₁ → Option (Σ h, A₁ h)} {H₂ : Type*} {A₂ : H₂ → Type*} [Fintype H₂]
  [∀ h, Fintype (A₂ h)] {par₂ : H₂ → Option (Σ h, A₂ h)}

private theorem dotProduct_transpose (G : Matrix (Σ h, A₁ h) (Σ h, A₂ h) ℝ)
    (x : (Σ h, A₁ h) → ℝ) (y : (Σ h, A₂ h) → ℝ) : y ⬝ᵥ (Gᵀ *ᵥ x) = x ⬝ᵥ (G *ᵥ y) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

-- For a pair of one information set and one action of the first player, either some optimal
-- plan of the first player plays it, or some optimal plan of the second player keeps the payoff
-- below the value by a multiple of its mass.
private theorem exists_pos_or_lt {rank₁ : H₁ → ℕ}
    (hrank₁ : ∀ h h' a, par₁ h = some ⟨h', a⟩ → rank₁ h' < rank₁ h)
    (G : Matrix (Σ h, A₁ h) (Σ h, A₂ h) ℝ) (v : ℝ) {x₀ : (Σ h, A₁ h) → ℝ}
    (hx₀ : IsPlan par₁ x₀) (hx₀v : ∀ y, IsPlan par₂ y → v ≤ x₀ ⬝ᵥ (G *ᵥ y))
    {y₀ : (Σ h, A₂ h) → ℝ} (hy₀ : IsPlan par₂ y₀)
    (hy₀v : ∀ x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ y₀) ≤ v) (s : Σ h, A₁ h) :
    (∃ x, IsPlan par₁ x ∧ (∀ y, IsPlan par₂ y → v ≤ x ⬝ᵥ (G *ᵥ y)) ∧ 0 < x s) ∨
      ∃ y, IsPlan par₂ y ∧ ∃ δ, 0 < δ ∧ ∀ x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ y) ≤ v - δ * x s := by
  classical
  -- a dual certificate of the optimality of `x₀`
  obtain ⟨w₀, l₀, -, hl₀Z, hl₀, hm₀⟩ := exists_dual_of_le (par := par₂) (Gᵀ *ᵥ x₀) v ∅
    ⟨y₀, hy₀, by simp⟩ fun y hy _ => by rw [dotProduct_transpose]; exact hx₀v y hy
  have hl₀0 : ∀ t, l₀ t = 0 := fun t => hl₀Z t (notMem_empty t)
  -- the program: maximize `x s` over the optimal plans `x`, with their certificates `w`
  let M : Matrix ((H₁ ⊕ H₁) ⊕ ((Σ h, A₂ h) ⊕ Unit)) ((Σ h, A₁ h) ⊕ (H₂ ⊕ H₂)) ℝ :=
    Matrix.of fun r c => match r, c with
    | .inl (.inl h), .inl s' => flowMat par₁ h s'
    | .inl (.inr h), .inl s' => -flowMat par₁ h s'
    | .inl _, .inr _ => 0
    | .inr (.inl t), .inl s' => -G s' t
    | .inr (.inl t), .inr (.inl h') => flowMat par₂ h' t
    | .inr (.inl t), .inr (.inr h') => -flowMat par₂ h' t
    | .inr (.inr _), .inl _ => 0
    | .inr (.inr _), .inr (.inl h') => -flowRhs par₂ h'
    | .inr (.inr _), .inr (.inr h') => flowRhs par₂ h'
  let rhs : (H₁ ⊕ H₁) ⊕ ((Σ h, A₂ h) ⊕ Unit) → ℝ := fun r => match r with
    | .inl (.inl h) => flowRhs par₁ h
    | .inl (.inr h) => -flowRhs par₁ h
    | .inr (.inl _) => 0
    | .inr (.inr _) => -v
  let obj : (Σ h, A₁ h) ⊕ (H₂ ⊕ H₂) → ℝ := fun c => match c with
    | .inl s' => if s' = s then 1 else 0
    | .inr _ => 0
  have hM1 : ∀ z h, (M *ᵥ z) (.inl (.inl h)) = (flowMat par₁ *ᵥ (z ∘ .inl)) h := fun z h => by
    simp [M, mulVec, dotProduct, Fintype.sum_sum_type]
  have hM2 : ∀ z h, (M *ᵥ z) (.inl (.inr h)) = -(flowMat par₁ *ᵥ (z ∘ .inl)) h := fun z h => by
    simp [M, mulVec, dotProduct, Fintype.sum_sum_type]
  have hM3 : ∀ z t, (M *ᵥ z) (.inr (.inl t)) = -(Gᵀ *ᵥ (z ∘ .inl)) t +
      ((flowMat par₂)ᵀ *ᵥ (fun h => z (.inr (.inl h)) - z (.inr (.inr h)))) t := fun z t => by
    simp [M, mulVec, dotProduct, Fintype.sum_sum_type, mul_sub, sum_sub_distrib]
    ring
  have hM4 : ∀ z u, (M *ᵥ z) (.inr (.inr u)) =
      -(flowRhs par₂ ⬝ᵥ (fun h => z (.inr (.inl h)) - z (.inr (.inr h)))) := fun z u => by
    simp [M, mulVec, dotProduct, Fintype.sum_sum_type, mul_sub, sum_sub_distrib]
    ring
  have hT1 : ∀ d s', (Mᵀ *ᵥ d) (.inl s') = ((flowMat par₁)ᵀ *ᵥ
      (fun h => d (.inl (.inl h)) - d (.inl (.inr h)))) s' - (G *ᵥ (d ∘ .inr ∘ .inl)) s' :=
    fun d s' => by
      simp [M, mulVec, dotProduct, Fintype.sum_sum_type, mul_sub, sum_sub_distrib]
      ring
  have hT2 : ∀ d h, (Mᵀ *ᵥ d) (.inr (.inl h)) =
      (flowMat par₂ *ᵥ (d ∘ .inr ∘ .inl)) h - d (.inr (.inr ())) * flowRhs par₂ h :=
    fun d h => by
      simp [M, mulVec, dotProduct, Fintype.sum_sum_type]
      ring
  have hT3 : ∀ d h, (Mᵀ *ᵥ d) (.inr (.inr h)) =
      -(flowMat par₂ *ᵥ (d ∘ .inr ∘ .inl)) h + d (.inr (.inr ())) * flowRhs par₂ h :=
    fun d h => by
      simp [M, mulVec, dotProduct, Fintype.sum_sum_type]
      ring
  have hobjz : ∀ z, obj ⬝ᵥ z = z (.inl s) := fun z => by
    simp [obj, dotProduct, Fintype.sum_sum_type]
  have hrhsd : ∀ d, rhs ⬝ᵥ d = flowRhs par₁ ⬝ᵥ (fun h => d (.inl (.inl h)) - d (.inl (.inr h))) -
      d (.inr (.inr ())) * v := fun d => by
    simp [rhs, dotProduct, Fintype.sum_sum_type, mul_sub, sum_sub_distrib]
    ring
  -- a feasible point is an optimal plan with its certificate
  have hfeasM : ∀ z, (∀ k, 0 ≤ z k) → (∀ r, (M *ᵥ z) r ≤ rhs r) →
      IsPlan par₁ (z ∘ .inl) ∧ ∀ y, IsPlan par₂ y → v ≤ (z ∘ .inl) ⬝ᵥ (G *ᵥ y) := by
    intro z hz0 hz
    have hp : IsPlan par₁ (z ∘ .inl) := (isPlan_iff _).2 ⟨fun s' => hz0 _, fun h => by
      have h1 := hz (.inl (.inl h))
      have h2 := hz (.inl (.inr h))
      rw [hM1] at h1
      rw [hM2] at h2
      simp only [rhs] at h1 h2
      linarith⟩
    refine ⟨hp, fun y hy => ?_⟩
    have hl : ∀ t, ((flowMat par₂)ᵀ *ᵥ (fun h => z (.inr (.inl h)) - z (.inr (.inr h)))) t ≤
        (Gᵀ *ᵥ (z ∘ .inl)) t + (0 : (Σ h, A₂ h) → ℝ) t := fun t => by
      have h3 := hz (.inr (.inl t))
      rw [hM3] at h3
      simp only [rhs] at h3
      simp only [Pi.zero_apply, add_zero]
      linarith
    have hm : v ≤ flowRhs par₂ ⬝ᵥ (fun h => z (.inr (.inl h)) - z (.inr (.inr h))) := by
      have h4 := hz (.inr (.inr ()))
      rw [hM4] at h4
      simp only [rhs] at h4
      linarith
    have := le_of_dual hl hm hy
    rw [zero_dotProduct, sub_zero, dotProduct_transpose] at this
    exact this
  -- the feasible point given by `x₀`
  set z₀ : (Σ h, A₁ h) ⊕ (H₂ ⊕ H₂) → ℝ :=
    Sum.elim x₀ (Sum.elim (fun h => max (w₀ h) 0) (fun h => max (-w₀ h) 0)) with hz₀
  have hw₀ : (fun h => z₀ (.inr (.inl h)) - z₀ (.inr (.inr h))) = w₀ := by
    funext h
    simp only [hz₀, Sum.elim_inr, Sum.elim_inl]
    rcases le_total (w₀ h) 0 with hw | hw
    · rw [max_eq_right hw, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left hw, max_eq_right (by linarith)]
      ring
  have hz₀0 : ∀ k, 0 ≤ z₀ k := fun k => by
    rcases k with s' | h | h
    · exact hx₀.1 s'
    · exact le_max_right _ _
    · exact le_max_right _ _
  have hz₀M : ∀ r, (M *ᵥ z₀) r ≤ rhs r := by
    intro r
    rcases r with (h | h) | (t | u)
    · rw [hM1]
      exact (((isPlan_iff x₀).1 hx₀).2 h).le
    · rw [hM2]
      simp only [rhs]
      exact (neg_le_neg_iff.2 (((isPlan_iff x₀).1 hx₀).2 h).ge)
    · rw [hM3, hw₀]
      simp only [rhs]
      have := hl₀ t
      rw [hl₀0, add_zero] at this
      change -(Gᵀ *ᵥ x₀) t + _ ≤ 0
      linarith
    · rw [hM4, hw₀]
      simp only [rhs]
      linarith
  obtain ⟨zo, d, hzo0, hzo, hd0, hdual, hobj⟩ :=
    MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype M rhs obj
      ⟨z₀, hz₀0, hz₀M⟩ ⟨1, fun z hz0 hz => by
        rw [hobjz]
        exact le_one hrank₁ (hfeasM z hz0 hz).1 s⟩
  obtain ⟨hpo, hoo⟩ := hfeasM zo hzo0 hzo
  rw [hobjz, hrhsd] at hobj
  set μ : H₁ → ℝ := fun h => d (.inl (.inl h)) - d (.inl (.inr h)) with hμ
  set y : (Σ h, A₂ h) → ℝ := d ∘ .inr ∘ .inl with hy
  set lam := d (.inr (.inr ())) with hlam
  have hlam0 : 0 ≤ lam := hd0 _
  have hy0 : ∀ t, 0 ≤ y t := fun t => hd0 _
  have hFy : ∀ h, (flowMat par₂ *ᵥ y) h = lam * flowRhs par₂ h := fun h => by
    have h1 := hdual (.inr (.inl h))
    have h2 := hdual (.inr (.inr h))
    rw [hT2] at h1
    rw [hT3] at h2
    simp only [obj] at h1 h2
    linarith
  rcases (hpo.1 s).lt_or_eq with hpos | hzero
  · exact Or.inl ⟨zo ∘ .inl, hpo, hoo, hpos⟩
  · right
    have hval : flowRhs par₁ ⬝ᵥ μ = lam * v := by
      have : zo (.inl s) = 0 := hzero.symm
      linarith
    set yt : (Σ h, A₂ h) → ℝ := (1 / (lam + 1)) • (y + y₀) with hyt
    have hl1 : 0 < lam + 1 := by linarith
    have hytp : IsPlan par₂ yt := (isPlan_iff _).2 ⟨fun t => by
      simp only [hyt, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (add_nonneg (hy0 t) (hy₀.1 t)), fun h => by
      rw [hyt, mulVec_smul, mulVec_add, Pi.smul_apply, Pi.add_apply, hFy,
        ((isPlan_iff y₀).1 hy₀).2 h, smul_eq_mul]
      field_simp⟩
    refine ⟨yt, hytp, 1 / (lam + 1), by positivity, fun x hx => ?_⟩
    -- the first player's payoff against `y`
    have hxy : x s ≤ lam * v - x ⬝ᵥ (G *ᵥ y) := by
      have hcol : ∀ s', (if s' = s then (1 : ℝ) else 0) ≤
          ((flowMat par₁)ᵀ *ᵥ μ) s' - (G *ᵥ y) s' := fun s' => by
        have := hdual (.inl s')
        rw [hT1] at this
        exact this
      have h1 : x s ≤ x ⬝ᵥ ((flowMat par₁)ᵀ *ᵥ μ) - x ⬝ᵥ (G *ᵥ y) := by
        rw [← dotProduct_sub]
        calc x s = ∑ s', x s' * (if s' = s then (1 : ℝ) else 0) := by simp
          _ ≤ ∑ s', x s' * (((flowMat par₁)ᵀ *ᵥ μ) s' - (G *ᵥ y) s') :=
            sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hcol s') (hx.1 s')
      rw [dotProduct_flow hx, hval] at h1
      exact h1
    have hxy₀ := hy₀v x hx
    have e : x ⬝ᵥ (G *ᵥ yt) = (x ⬝ᵥ (G *ᵥ y) + x ⬝ᵥ (G *ᵥ y₀)) / (lam + 1) := by
      rw [hyt, mulVec_smul, mulVec_add, dotProduct_smul, dotProduct_add, smul_eq_mul]
      ring
    rw [e, div_le_iff₀ hl1]
    have : (v - 1 / (lam + 1) * x s) * (lam + 1) = v * (lam + 1) - x s := by
      field_simp
    rw [this]
    linarith

-- The sequence form has an equilibrium, by Sion's minimax theorem.
private theorem exists_saddle {rank₁ : H₁ → ℕ}
    (hrank₁ : ∀ h h' a, par₁ h = some ⟨h', a⟩ → rank₁ h' < rank₁ h) {rank₂ : H₂ → ℕ}
    (hrank₂ : ∀ h h' a, par₂ h = some ⟨h', a⟩ → rank₂ h' < rank₂ h)
    (G : Matrix (Σ h, A₁ h) (Σ h, A₂ h) ℝ) {x₀ : (Σ h, A₁ h) → ℝ} (hx₀ : IsPlan par₁ x₀)
    {y₀ : (Σ h, A₂ h) → ℝ} (hy₀ : IsPlan par₂ y₀) :
    ∃ x y, IsPlan par₁ x ∧ IsPlan par₂ y ∧ (∀ x', IsPlan par₁ x' →
      x' ⬝ᵥ (G *ᵥ y) ≤ x ⬝ᵥ (G *ᵥ y)) ∧ ∀ y', IsPlan par₂ y' →
        x ⬝ᵥ (G *ᵥ y) ≤ x ⬝ᵥ (G *ᵥ y') := by
  let Lq : ((Σ h, A₁ h) → ℝ) → ((Σ h, A₂ h) → ℝ) →ₗ[ℝ] ℝ := fun p =>
    { toFun := fun q => p ⬝ᵥ (G *ᵥ q)
      map_add' := fun a b => by simp [mulVec_add, dotProduct_add]
      map_smul' := fun c a => by simp [mulVec_smul, dotProduct_smul] }
  let Lp : ((Σ h, A₂ h) → ℝ) → ((Σ h, A₁ h) → ℝ) →ₗ[ℝ] ℝ := fun q =>
    { toFun := fun p => p ⬝ᵥ (G *ᵥ q)
      map_add' := fun a b => by simp [add_dotProduct]
      map_smul' := fun c a => by simp [smul_dotProduct] }
  obtain ⟨q, hq, p, hp, h⟩ := Sion.exists_isSaddlePointOn (f := fun q p => p ⬝ᵥ (G *ᵥ q))
    ⟨y₀, hy₀⟩ convex_plans (isCompact_plans hrank₂)
    (fun p _ => (Lq p).continuous_of_finiteDimensional.continuousOn.lowerSemicontinuousOn)
    (fun p _ => ((Lq p).convexOn convex_plans).quasiconvexOn)
    convex_plans ⟨x₀, hx₀⟩ (isCompact_plans hrank₁)
    (fun q _ => (Lp q).continuous_of_finiteDimensional.continuousOn.upperSemicontinuousOn)
    (fun q _ => ((Lp q).concaveOn convex_plans).quasiconcaveOn)
  exact ⟨p, q, hp, hq, fun x' hx' => h q hq x' hx', fun y' hy' => h y' hy' p hp⟩

-- Averages commute with linear functions.
private theorem avg_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ] (X : ι → κ → ℝ)
    (g : κ → ℝ) (N : ℝ) :
    (fun s => (∑ i, X i s) / N) ⬝ᵥ g = (∑ i, X i ⬝ᵥ g) / N := by
  simp only [dotProduct, sum_div, sum_mul, div_mul_eq_mul_div]
  exact sum_comm

private theorem neg_transpose_dotProduct (G : Matrix (Σ h, A₁ h) (Σ h, A₂ h) ℝ)
    (x : (Σ h, A₁ h) → ℝ) (y : (Σ h, A₂ h) → ℝ) :
    y ⬝ᵥ ((-Gᵀ) *ᵥ x) = -(x ⬝ᵥ (G *ᵥ y)) := by
  rw [neg_mulVec, dotProduct_neg, dotProduct_transpose]

open Classical in
-- A strictly complementary equilibrium: its supports contain those of all optimal plans, and
-- the payoffs against it fall short of the value by a multiple of the mass off its supports.
private theorem exists_strict {rank₁ : H₁ → ℕ}
    (hrank₁ : ∀ h h' a, par₁ h = some ⟨h', a⟩ → rank₁ h' < rank₁ h) {rank₂ : H₂ → ℕ}
    (hrank₂ : ∀ h h' a, par₂ h = some ⟨h', a⟩ → rank₂ h' < rank₂ h)
    (G : Matrix (Σ h, A₁ h) (Σ h, A₂ h) ℝ) {x₀ : (Σ h, A₁ h) → ℝ} (hx₀ : IsPlan par₁ x₀)
    {y₀ : (Σ h, A₂ h) → ℝ} (hy₀ : IsPlan par₂ y₀) :
    ∃ xs ys v, IsPlan par₁ xs ∧ IsPlan par₂ ys ∧
      (∀ x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ ys) ≤ v) ∧ (∀ y, IsPlan par₂ y → v ≤ xs ⬝ᵥ (G *ᵥ y)) ∧
      (∀ x, IsPlan par₁ x → (∀ y, IsPlan par₂ y → v ≤ x ⬝ᵥ (G *ᵥ y)) →
        ∀ s, 0 < x s → 0 < xs s) ∧
      (∀ y, IsPlan par₂ y → (∀ x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ y) ≤ v) →
        ∀ t, 0 < y t → 0 < ys t) ∧
      ∃ δ, 0 < δ ∧
        (∀ x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ ys) + δ * ∑ s ∈ univ.filter (xs · = 0), x s ≤ v) ∧
        ∀ y, IsPlan par₂ y → v + δ * ∑ t ∈ univ.filter (ys · = 0), y t ≤ xs ⬝ᵥ (G *ᵥ y) := by
  obtain ⟨p₀, q₀, hp₀, hq₀, hq₀v, hp₀v⟩ := exists_saddle hrank₁ hrank₂ G hx₀ hy₀
  set v := p₀ ⬝ᵥ (G *ᵥ q₀)
  -- the alternatives for the first player
  have h₁ : ∀ s, ∃ (X : (Σ h, A₁ h) → ℝ) (Y : (Σ h, A₂ h) → ℝ) (δ : ℝ), IsPlan par₁ X ∧
      (∀ y, IsPlan par₂ y → v ≤ X ⬝ᵥ (G *ᵥ y)) ∧ IsPlan par₂ Y ∧
      (∀ x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ Y) ≤ v) ∧ 0 < δ ∧
      ((∃ x, IsPlan par₁ x ∧ (∀ y, IsPlan par₂ y → v ≤ x ⬝ᵥ (G *ᵥ y)) ∧ 0 < x s) → 0 < X s) ∧
      ((¬ ∃ x, IsPlan par₁ x ∧ (∀ y, IsPlan par₂ y → v ≤ x ⬝ᵥ (G *ᵥ y)) ∧ 0 < x s) →
        ∀ x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ Y) + δ * x s ≤ v) := by
    intro s
    by_cases hc : ∃ x, IsPlan par₁ x ∧ (∀ y, IsPlan par₂ y → v ≤ x ⬝ᵥ (G *ᵥ y)) ∧ 0 < x s
    · obtain ⟨x, hx, hxo, hxs⟩ := hc
      exact ⟨x, q₀, 1, hx, hxo, hq₀, hq₀v, one_pos, fun _ => hxs,
        fun hn => (hn ⟨x, hx, hxo, hxs⟩).elim⟩
    · rcases exists_pos_or_lt hrank₁ G v hp₀ hp₀v hq₀ hq₀v s with h | ⟨y, hy, δ, hδ, hyδ⟩
      · exact (hc h).elim
      · exact ⟨p₀, y, δ, hp₀, hp₀v, hy, fun x hx => by nlinarith [hyδ x hx, hx.1 s], hδ,
          fun h => (hc h).elim, fun _ x hx => by linarith [hyδ x hx]⟩
  -- the alternatives for the second player
  have h₂ : ∀ t, ∃ (X : (Σ h, A₁ h) → ℝ) (Y : (Σ h, A₂ h) → ℝ) (δ : ℝ), IsPlan par₁ X ∧
      (∀ y, IsPlan par₂ y → v ≤ X ⬝ᵥ (G *ᵥ y)) ∧ IsPlan par₂ Y ∧
      (∀ x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ Y) ≤ v) ∧ 0 < δ ∧
      ((∃ y, IsPlan par₂ y ∧ (∀ x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ y) ≤ v) ∧ 0 < y t) → 0 < Y t) ∧
      ((¬ ∃ y, IsPlan par₂ y ∧ (∀ x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ y) ≤ v) ∧ 0 < y t) →
        ∀ y, IsPlan par₂ y → v + δ * y t ≤ X ⬝ᵥ (G *ᵥ y)) := by
    intro t
    by_cases hc : ∃ y, IsPlan par₂ y ∧ (∀ x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ y) ≤ v) ∧ 0 < y t
    · obtain ⟨y, hy, hyo, hyt⟩ := hc
      exact ⟨p₀, y, 1, hp₀, hp₀v, hy, hyo, one_pos, fun _ => hyt,
        fun hn => (hn ⟨y, hy, hyo, hyt⟩).elim⟩
    · rcases exists_pos_or_lt hrank₂ (-Gᵀ) (-v) hq₀
        (fun x hx => by rw [neg_transpose_dotProduct]; linarith [hq₀v x hx]) hp₀
        (fun y hy => by rw [neg_transpose_dotProduct]; linarith [hp₀v y hy]) t with
        ⟨y, hy, hyo, hyt⟩ | ⟨x, hx, δ, hδ, hxδ⟩
      · exact (hc ⟨y, hy, fun x hx => by
          have := hyo x hx
          rw [neg_transpose_dotProduct] at this
          linarith, hyt⟩).elim
      · have hxδ' : ∀ y, IsPlan par₂ y → v + δ * y t ≤ x ⬝ᵥ (G *ᵥ y) := fun y hy => by
          have := hxδ y hy
          rw [neg_transpose_dotProduct] at this
          linarith
        exact ⟨x, q₀, δ, hx, fun y hy => by nlinarith [hxδ' y hy, hy.1 t], hq₀, hq₀v, hδ,
          fun h => (hc h).elim, fun _ => hxδ'⟩
  choose X₁ Y₁ δ₁ hX₁ hX₁o hY₁ hY₁o hδ₁ hpos₁ hlt₁ using h₁
  choose X₂ Y₂ δ₂ hX₂ hX₂o hY₂ hY₂o hδ₂ hpos₂ hlt₂ using h₂
  -- average the choices
  let ι := Option ((Σ h, A₁ h) ⊕ (Σ h, A₂ h))
  let XF : ι → (Σ h, A₁ h) → ℝ := fun r => r.elim p₀ (Sum.elim X₁ X₂)
  let YF : ι → (Σ h, A₂ h) → ℝ := fun r => r.elim q₀ (Sum.elim Y₁ Y₂)
  set N : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hNdef
  have hN : 0 < N := by
    rw [hNdef]
    exact_mod_cast Fintype.card_pos (α := ι)
  have hXF : ∀ r, IsPlan par₁ (XF r) := by rintro (_ | s | t) <;> simp [XF, hp₀, hX₁, hX₂]
  have hYF : ∀ r, IsPlan par₂ (YF r) := by rintro (_ | s | t) <;> simp [YF, hq₀, hY₁, hY₂]
  have hXFo : ∀ r y, IsPlan par₂ y → v ≤ XF r ⬝ᵥ (G *ᵥ y) := by
    rintro (_ | s | t) y hy
    · exact hp₀v y hy
    · exact hX₁o s y hy
    · exact hX₂o t y hy
  have hYFo : ∀ r x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ YF r) ≤ v := by
    rintro (_ | s | t) x hx
    · exact hq₀v x hx
    · exact hY₁o s x hx
    · exact hY₂o t x hx
  set xs : (Σ h, A₁ h) → ℝ := fun s => (∑ r, XF r s) / N with hxs
  set ys : (Σ h, A₂ h) → ℝ := fun t => (∑ r, YF r t) / N with hys
  have hxsp : IsPlan par₁ xs := isPlan_avg hXF
  have hysp : IsPlan par₂ ys := isPlan_avg hYF
  have hxsG : ∀ y, xs ⬝ᵥ (G *ᵥ y) = (∑ r, XF r ⬝ᵥ (G *ᵥ y)) / N := fun y =>
    avg_dotProduct XF _ N
  have hysG : ∀ x, x ⬝ᵥ (G *ᵥ ys) = (∑ r, x ⬝ᵥ (G *ᵥ YF r)) / N := fun x => by
    rw [← dotProduct_transpose, hys, avg_dotProduct]
    simp only [dotProduct_transpose]
  have hcard : N = 1 + Fintype.card (Σ h, A₁ h) + Fintype.card (Σ h, A₂ h) := by
    rw [hNdef, Fintype.card_option, Fintype.card_sum]
    push_cast
    ring
  have hxs_pos : ∀ s, (∃ x, IsPlan par₁ x ∧ (∀ y, IsPlan par₂ y → v ≤ x ⬝ᵥ (G *ᵥ y)) ∧
      0 < x s) → 0 < xs s := fun s hs => by
    have h1 := hpos₁ s hs
    have h2 : X₁ s s ≤ ∑ r, XF r s :=
      single_le_sum (f := fun r => XF r s) (fun r _ => (hXF r).1 s)
        (mem_univ (some (Sum.inl s : (Σ h, A₁ h) ⊕ (Σ h, A₂ h))))
    exact div_pos (h1.trans_le h2) hN
  have hys_pos : ∀ t, (∃ y, IsPlan par₂ y ∧ (∀ x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ y) ≤ v) ∧
      0 < y t) → 0 < ys t := fun t ht => by
    have h1 := hpos₂ t ht
    have h2 : Y₂ t t ≤ ∑ r, YF r t :=
      single_le_sum (f := fun r => YF r t) (fun r _ => (hYF r).1 t)
        (mem_univ (some (Sum.inr t : (Σ h, A₁ h) ⊕ (Σ h, A₂ h))))
    exact div_pos (h1.trans_le h2) hN
  -- the margin
  set Sδ := 1 + ∑ s, 1 / δ₁ s + ∑ t, 1 / δ₂ t
  have hSd : 0 < Sδ := by
    have := sum_nonneg fun s (_ : s ∈ univ) => (one_div_pos.2 (hδ₁ s)).le
    have := sum_nonneg fun t (_ : t ∈ univ) => (one_div_pos.2 (hδ₂ t)).le
    linarith
  have hδ₁le : ∀ s, 1 / Sδ ≤ δ₁ s := fun s => by
    have h : 1 / δ₁ s ≤ Sδ := by
      have := single_le_sum (fun s (_ : s ∈ univ) => (one_div_pos.2 (hδ₁ s)).le) (mem_univ s)
      have := sum_nonneg fun t (_ : t ∈ univ) => (one_div_pos.2 (hδ₂ t)).le
      linarith
    simpa using one_div_le_one_div_of_le (one_div_pos.2 (hδ₁ s)) h
  have hδ₂le : ∀ t, 1 / Sδ ≤ δ₂ t := fun t => by
    have h : 1 / δ₂ t ≤ Sδ := by
      have := single_le_sum (fun t (_ : t ∈ univ) => (one_div_pos.2 (hδ₂ t)).le) (mem_univ t)
      have := sum_nonneg fun s (_ : s ∈ univ) => (one_div_pos.2 (hδ₁ s)).le
      linarith
    simpa using one_div_le_one_div_of_le (one_div_pos.2 (hδ₂ t)) h
  refine ⟨xs, ys, v, hxsp, hysp, fun x hx => ?_, fun y hy => ?_, fun x hx hxo s hs =>
    hxs_pos s ⟨x, hx, hxo, hs⟩, fun y hy hyo t ht => hys_pos t ⟨y, hy, hyo, ht⟩,
    1 / (Sδ * N), by positivity, fun x hx => ?_, fun y hy => ?_⟩
  · rw [hysG, div_le_iff₀ hN]
    calc ∑ r, x ⬝ᵥ (G *ᵥ YF r) ≤ ∑ r : ι, v := sum_le_sum fun r _ => hYFo r x hx
      _ = v * N := by rw [sum_const, card_univ, nsmul_eq_mul, hNdef, mul_comm]
  · rw [hxsG, le_div_iff₀ hN]
    calc v * N = ∑ r : ι, v := by rw [sum_const, card_univ, nsmul_eq_mul, hNdef, mul_comm]
      _ ≤ ∑ r, XF r ⬝ᵥ (G *ᵥ y) := sum_le_sum fun r _ => hXFo r y hy
  · -- the first player's payoffs against `ys`
    have hterm : ∀ s, x ⬝ᵥ (G *ᵥ Y₁ s) + (if xs s = 0 then 1 / Sδ * x s else 0) ≤ v := by
      intro s
      split_ifs with h0
      · have hn : ¬ ∃ x, IsPlan par₁ x ∧ (∀ y, IsPlan par₂ y → v ≤ x ⬝ᵥ (G *ᵥ y)) ∧
            0 < x s := fun hc => (hxs_pos s hc).ne' h0
        have := hlt₁ s hn x hx
        nlinarith [mul_le_mul_of_nonneg_right (hδ₁le s) (hx.1 s)]
      · linarith [hY₁o s x hx]
    have hsum : ∑ r, x ⬝ᵥ (G *ᵥ YF r) + 1 / Sδ * ∑ s ∈ univ.filter (xs · = 0), x s ≤ N * v := by
      rw [mul_sum, sum_filter, Fintype.sum_option, Fintype.sum_sum_type, hcard]
      have h1 := sum_le_sum fun s (_ : s ∈ univ) => hterm s
      have h2 := sum_le_sum fun t (_ : t ∈ univ) => hY₂o t x hx
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1 h2
      have h3 := hq₀v x hx
      simp only [YF, Option.elim, Sum.elim_inl, Sum.elim_inr]
      nlinarith
    rw [hysG]
    have e : 1 / (Sδ * N) * ∑ s ∈ univ.filter (xs · = 0), x s =
        (1 / Sδ * ∑ s ∈ univ.filter (xs · = 0), x s) / N := by
      field_simp
    rw [e, ← add_div, div_le_iff₀ hN]
    linarith
  · -- the second player's payoffs against `xs`
    have hterm : ∀ t, v + (if ys t = 0 then 1 / Sδ * y t else 0) ≤ X₂ t ⬝ᵥ (G *ᵥ y) := by
      intro t
      split_ifs with h0
      · have hn : ¬ ∃ y, IsPlan par₂ y ∧ (∀ x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ y) ≤ v) ∧
            0 < y t := fun hc => (hys_pos t hc).ne' h0
        have := hlt₂ t hn y hy
        nlinarith [mul_le_mul_of_nonneg_right (hδ₂le t) (hy.1 t)]
      · linarith [hX₂o t y hy]
    have hsum : N * v + 1 / Sδ * ∑ t ∈ univ.filter (ys · = 0), y t ≤ ∑ r, XF r ⬝ᵥ (G *ᵥ y) := by
      rw [mul_sum, sum_filter, Fintype.sum_option, Fintype.sum_sum_type, hcard]
      have h1 := sum_le_sum fun t (_ : t ∈ univ) => hterm t
      have h2 := sum_le_sum fun s (_ : s ∈ univ) => hX₁o s y hy
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1 h2
      have h3 := hp₀v y hy
      simp only [XF, Option.elim, Sum.elim_inl, Sum.elim_inr]
      nlinarith
    rw [hxsG]
    have e : 1 / (Sδ * N) * ∑ t ∈ univ.filter (ys · = 0), y t =
        (1 / Sδ * ∑ t ∈ univ.filter (ys · = 0), y t) / N := by
      field_simp
    have e2 : v + (1 / Sδ * ∑ t ∈ univ.filter (ys · = 0), y t) / N =
        (N * v + 1 / Sδ * ∑ t ∈ univ.filter (ys · = 0), y t) / N := by
      field_simp
    rw [e, e2, div_le_div_iff_of_pos_right hN]
    exact hsum

end Game

/-! ### The run -/

section Run

variable {H₁ : Type*} {A₁ : H₁ → Type*} [Fintype H₁] [∀ h, Fintype (A₁ h)]
  {par₁ : H₁ → Option (Σ h, A₁ h)} {rank₁ : H₁ → ℕ} {H₂ : Type*} {A₂ : H₂ → Type*}
  [Fintype H₂] [∀ h, Fintype (A₂ h)] {par₂ : H₂ → Option (Σ h, A₂ h)} {rank₂ : H₂ → ℕ}
  {G : Matrix (Σ h, A₁ h) (Σ h, A₂ h) ℝ} {b₁ : H₁ → ℝ} {b₂ : H₂ → ℝ} {η : ℝ}
  {x : ℕ → (Σ h, A₁ h) → ℝ} {y : ℕ → (Σ h, A₂ h) → ℝ}

/-- **For $\eta > 0$, positive weights and a start with positive entries, every plan of the run
regularized toward the previous plans has positive entries, each step satisfies a three-point
inequality, and the divergence from every equilibrium does not increase.** For $i = 1, 2$ let player
$i$ have a finite set $H_i$ of information sets, a finite set $A_i(h)$ of actions at each $h \in
H_i$, and for each $h$ either nothing, when $h$ is initial, or one pair $(h', a')$ of an information
set and an action that leads to $h$, with ranks $r_i(h') < r_i(h)$ whenever $(h', a')$ leads to $h$.
A plan of player $i$ is a real function $x$ on the pairs $s = (h, a)$ with $x(s) \ge 0$ and $\sum_a
x(h, a) = x_p(h)$ for every $h$, where $x_p(h) = 1$ if $h$ is initial and $x_p(h) = x(h', a')$ if
$(h', a')$ leads to $h$. With weights $b_i(h) > 0$ let $$D_i(x \,\|\, x') = \sum_h b_i(h) \sum_a
x(h, a) \log \frac{x(h, a) / x_p(h)}{x'(h, a) / x'_p(h)},$$ the terms with $x(h, a) = 0$ being $0$;
$D_i(x \,\|\, x')$ is used below only for $x'$ with positive entries. The first player maximizes and
the second minimizes $x^{\top} G y = \sum_{s, t} x(s) G(s, t) y(t)$ for a real matrix $G$. Let
$\eta > 0$ and let $x_k$, $y_k$ be plans of players $1$ and $2$ such that $x_0$ and $y_0$ have
positive entries and, for every $k$, $x_{k+1}$ maximizes $u^{\top} G y_{k+1} - \eta D_1(u \,\|\,
x_k)$ over the plans $u$ of player $1$ and $y_{k+1}$ minimizes $x_{k+1}^{\top} G w + \eta D_2(w
\,\|\, y_k)$ over the plans $w$ of player $2$. Then for every $k$:

1. $x_k$ and $y_k$ have positive entries;
2. for every plan $u$ of player $1$,
   $$u^{\top} G y_{k+1} - x_{k+1}^{\top} G y_{k+1} \le \eta \bigl(D_1(u \,\|\, x_k) -
     D_1(u \,\|\, x_{k+1}) - D_1(x_{k+1} \,\|\, x_k)\bigr),$$
   and for every plan $w$ of player $2$,
   $$x_{k+1}^{\top} G y_{k+1} - x_{k+1}^{\top} G w \le \eta \bigl(D_2(w \,\|\, y_k) -
     D_2(w \,\|\, y_{k+1}) - D_2(y_{k+1} \,\|\, y_k)\bigr);$$
3. for every equilibrium $(x^*, y^*)$, that is, plans with
   $u^{\top} G y^* \le x^{*\top} G y^* \le x^{*\top} G w$ for all plans $u$ and $w$,
   $$D_1(x^* \,\|\, x_{k+1}) + D_2(y^* \,\|\, y_{k+1}) \le D_1(x^* \,\|\, x_k) +
     D_2(y^* \,\|\, y_k) - D_1(x_{k+1} \,\|\, x_k) - D_2(y_{k+1} \,\|\, y_k).$$

Source: item 3 is the two-player zero-sum case of Lemma 6.1 of J. Perolat, R. Munos, J.-B. Lespiau,
S. Omidshafiei, M. Rowland, P. Ortega, N. Burch, T. Anthony, D. Balduzzi, B. De Vylder, G.
Piliouras, M. Lanctot and K. Tuyls, *From Poincaré Recurrence to Convergence in Imperfect
Information Games: Finding Equilibrium via Regularization*, arXiv:2002.08456v1, 2020, Section 6.
Derived here: items 1 and 2, with their proofs, and a proof of item 3 in sequence form. -/
theorem proximal_step_bounds
    (hrank₁ : ∀ h h' a, par₁ h = some ⟨h', a⟩ → rank₁ h' < rank₁ h)
    (hrank₂ : ∀ h h' a, par₂ h = some ⟨h', a⟩ → rank₂ h' < rank₂ h)
    (hb₁ : ∀ h, 0 < b₁ h) (hb₂ : ∀ h, 0 < b₂ h) (hη : 0 < η)
    (hx₀ : IsPlan par₁ (x 0)) (hx₀0 : ∀ s, 0 < x 0 s) (hy₀ : IsPlan par₂ (y 0))
    (hy₀0 : ∀ t, 0 < y 0 t)
    (hx : ∀ k, IsPlan par₁ (x (k + 1)) ∧ IsMaxOn (fun u => u ⬝ᵥ (G *ᵥ y (k + 1)) -
      η * seqKL par₁ b₁ u (x k)) {u | IsPlan par₁ u} (x (k + 1)))
    (hy : ∀ k, IsPlan par₂ (y (k + 1)) ∧ IsMinOn (fun w => x (k + 1) ⬝ᵥ (G *ᵥ w) +
      η * seqKL par₂ b₂ w (y k)) {w | IsPlan par₂ w} (y (k + 1))) (k : ℕ) :
    ((∀ s, 0 < x k s) ∧ ∀ t, 0 < y k t) ∧
    (∀ u, IsPlan par₁ u → u ⬝ᵥ (G *ᵥ y (k + 1)) - x (k + 1) ⬝ᵥ (G *ᵥ y (k + 1)) ≤
      η * (seqKL par₁ b₁ u (x k) - seqKL par₁ b₁ u (x (k + 1)) -
        seqKL par₁ b₁ (x (k + 1)) (x k))) ∧
    (∀ w, IsPlan par₂ w → x (k + 1) ⬝ᵥ (G *ᵥ y (k + 1)) - x (k + 1) ⬝ᵥ (G *ᵥ w) ≤
      η * (seqKL par₂ b₂ w (y k) - seqKL par₂ b₂ w (y (k + 1)) -
        seqKL par₂ b₂ (y (k + 1)) (y k))) ∧
    ∀ xs ys, IsPlan par₁ xs → IsPlan par₂ ys →
      (∀ u, IsPlan par₁ u → u ⬝ᵥ (G *ᵥ ys) ≤ xs ⬝ᵥ (G *ᵥ ys)) →
      (∀ w, IsPlan par₂ w → xs ⬝ᵥ (G *ᵥ ys) ≤ xs ⬝ᵥ (G *ᵥ w)) →
      seqKL par₁ b₁ xs (x (k + 1)) + seqKL par₂ b₂ ys (y (k + 1)) ≤
        seqKL par₁ b₁ xs (x k) + seqKL par₂ b₂ ys (y k) -
          (seqKL par₁ b₁ (x (k + 1)) (x k) + seqKL par₂ b₂ (y (k + 1)) (y k)) := by
  have hpx : ∀ k, IsPlan par₁ (x k) := fun k => by
    cases k with
    | zero => exact hx₀
    | succ k => exact (hx k).1
  have hpy : ∀ k, IsPlan par₂ (y k) := fun k => by
    cases k with
    | zero => exact hy₀
    | succ k => exact (hy k).1
  -- the two optimality conditions as maximizations
  have hmx : ∀ k, ∀ z, IsPlan par₁ z → z ⬝ᵥ (G *ᵥ y (k + 1)) - η * seqKL par₁ b₁ z (x k) ≤
      x (k + 1) ⬝ᵥ (G *ᵥ y (k + 1)) - η * seqKL par₁ b₁ (x (k + 1)) (x k) := fun k z hz =>
    isMaxOn_iff.1 (hx k).2 z hz
  have hmy : ∀ k, ∀ z, IsPlan par₂ z → z ⬝ᵥ (-(Gᵀ *ᵥ x (k + 1))) - η * seqKL par₂ b₂ z (y k) ≤
      y (k + 1) ⬝ᵥ (-(Gᵀ *ᵥ x (k + 1))) - η * seqKL par₂ b₂ (y (k + 1)) (y k) := by
    intro k z hz
    have := isMinOn_iff.1 (hy k).2 z hz
    simp only [dotProduct_neg, dotProduct_transpose] at this ⊢
    linarith
  have hpos : ∀ k, (∀ s, 0 < x k s) ∧ ∀ t, 0 < y k t := by
    intro k
    induction k with
    | zero => exact ⟨hx₀0, hy₀0⟩
    | succ k ih =>
      exact ⟨pos_of_max hrank₁ hb₁ hη (hpx k) ih.1 (hx k).1 (hmx k),
        pos_of_max hrank₂ hb₂ hη (hpy k) ih.2 (hy k).1 (hmy k)⟩
  have h1 : ∀ u, IsPlan par₁ u → u ⬝ᵥ (G *ᵥ y (k + 1)) - x (k + 1) ⬝ᵥ (G *ᵥ y (k + 1)) ≤
      η * (seqKL par₁ b₁ u (x k) - seqKL par₁ b₁ u (x (k + 1)) -
        seqKL par₁ b₁ (x (k + 1)) (x k)) := fun u hu =>
    step_le_of_pos hb₁ hη (hpos k).1 (hx k).1 (hpos (k + 1)).1 (hmx k) hu
  have h2 : ∀ w, IsPlan par₂ w → x (k + 1) ⬝ᵥ (G *ᵥ y (k + 1)) - x (k + 1) ⬝ᵥ (G *ᵥ w) ≤
      η * (seqKL par₂ b₂ w (y k) - seqKL par₂ b₂ w (y (k + 1)) -
        seqKL par₂ b₂ (y (k + 1)) (y k)) := fun w hw => by
    have := step_le_of_pos hb₂ hη (hpos k).2 (hy k).1 (hpos (k + 1)).2 (hmy k) hw
    simp only [dotProduct_neg, dotProduct_transpose] at this
    linarith
  refine ⟨hpos k, h1, h2, fun xs ys hxs hys hu hw => ?_⟩
  have e1 := h1 xs hxs
  have e2 := h2 ys hys
  have e3 := hu (x (k + 1)) (hx k).1
  have e4 := hw (y (k + 1)) (hy k).1
  have : 0 ≤ η * (seqKL par₁ b₁ xs (x k) + seqKL par₂ b₂ ys (y k) -
      (seqKL par₁ b₁ (x (k + 1)) (x k) + seqKL par₂ b₂ (y (k + 1)) (y k)) -
      (seqKL par₁ b₁ xs (x (k + 1)) + seqKL par₂ b₂ ys (y (k + 1)))) := by
    linarith
  have := (mul_nonneg_iff_of_pos_left hη).1 this
  linarith

open Classical in
/-- **In every two-player zero-sum game in sequence form, for $\eta > 0$, positive weights and a
start with positive entries, the run regularized toward the previous plans converges to an
equilibrium whose supports contain those of every equilibrium.** For $i = 1, 2$ let player $i$ have
a finite set $H_i$ of information sets, a finite set $A_i(h)$ of actions at each $h \in H_i$, and
for each $h$ either nothing, when $h$ is initial, or one pair $(h', a')$ of an information set and
an action that leads to $h$, with ranks $r_i(h') < r_i(h)$ whenever $(h', a')$ leads to $h$. A plan
of player $i$ is a real function $x$ on the pairs $s = (h, a)$ with $x(s) \ge 0$ and $\sum_a x(h,
a) = x_p(h)$ for every $h$, where $x_p(h) = 1$ if $h$ is initial and $x_p(h) = x(h', a')$ if $(h',
a')$ leads to $h$. With weights $b_i(h) > 0$ let $$D_i(x \,\|\, x') = \sum_h b_i(h) \sum_a x(h, a)
\log \frac{x(h, a) / x_p(h)}{x'(h, a) / x'_p(h)},$$ the terms with $x(h, a) = 0$ being $0$; $D_i(x
\,\|\, x')$ is used below only for $x'$ with positive entries. The first player maximizes and the
second minimizes $x^{\top} G y = \sum_{s, t} x(s) G(s, t) y(t)$ for a real matrix $G$; an
equilibrium is a pair of plans $(x^*, y^*)$ with $u^{\top} G y^* \le x^{*\top} G y^* \le x^{*\top} G
w$ for all plans $u$ and $w$. Let $\eta > 0$ and let $x_k$, $y_k$ be plans of players $1$ and $2$
such that $x_0$ and $y_0$ have positive entries and, for every $k$, $x_{k+1}$ maximizes $u^{\top} G
y_{k+1} - \eta D_1(u \,\|\, x_k)$ over the plans $u$ of player $1$ and $y_{k+1}$ minimizes
$x_{k+1}^{\top} G w + \eta D_2(w \,\|\, y_k)$ over the plans $w$ of player $2$. Then there is an
equilibrium $(\bar x, \bar y)$ such that $x_k \to \bar x$ and $y_k \to \bar y$ as $k \to \infty$,
and every equilibrium $(x, y)$ has $\bar x(s) > 0$ whenever $x(s) > 0$ and $\bar y(t) > 0$ whenever
$y(t) > 0$. No equilibrium needs to have positive entries.

Source: the conjecture stated after Theorem 6.1 of J. Perolat, R. Munos, J.-B. Lespiau, S.
Omidshafiei, M. Rowland, P. Ortega, N. Burch, T. Anthony, D. Balduzzi, B. De Vylder, G. Piliouras,
M. Lanctot and K. Tuyls, *From Poincaré Recurrence to Convergence in Imperfect Information Games:
Finding Equilibrium via Regularization*, arXiv:2002.08456v1, 2020, Section 6, Theorem 6.1 and the
remark after it, that the convergence proved there in monotone games with imperfect information all
of whose equilibria are interior holds without this assumption, for two-player zero-sum games.
Derived here: this statement, with the largest supports, and its proof. -/
theorem proximal_tendsto
    (hrank₁ : ∀ h h' a, par₁ h = some ⟨h', a⟩ → rank₁ h' < rank₁ h)
    (hrank₂ : ∀ h h' a, par₂ h = some ⟨h', a⟩ → rank₂ h' < rank₂ h)
    (hb₁ : ∀ h, 0 < b₁ h) (hb₂ : ∀ h, 0 < b₂ h) (hη : 0 < η)
    (hx₀ : IsPlan par₁ (x 0)) (hx₀0 : ∀ s, 0 < x 0 s) (hy₀ : IsPlan par₂ (y 0))
    (hy₀0 : ∀ t, 0 < y 0 t)
    (hx : ∀ k, IsPlan par₁ (x (k + 1)) ∧ IsMaxOn (fun u => u ⬝ᵥ (G *ᵥ y (k + 1)) -
      η * seqKL par₁ b₁ u (x k)) {u | IsPlan par₁ u} (x (k + 1)))
    (hy : ∀ k, IsPlan par₂ (y (k + 1)) ∧ IsMinOn (fun w => x (k + 1) ⬝ᵥ (G *ᵥ w) +
      η * seqKL par₂ b₂ w (y k)) {w | IsPlan par₂ w} (y (k + 1))) :
    ∃ xb yb, IsPlan par₁ xb ∧ IsPlan par₂ yb ∧
      (∀ u, IsPlan par₁ u → u ⬝ᵥ (G *ᵥ yb) ≤ xb ⬝ᵥ (G *ᵥ yb)) ∧
      (∀ w, IsPlan par₂ w → xb ⬝ᵥ (G *ᵥ yb) ≤ xb ⬝ᵥ (G *ᵥ w)) ∧
      (∀ x' y', IsPlan par₁ x' → IsPlan par₂ y' →
        (∀ u, IsPlan par₁ u → u ⬝ᵥ (G *ᵥ y') ≤ x' ⬝ᵥ (G *ᵥ y')) →
        (∀ w, IsPlan par₂ w → x' ⬝ᵥ (G *ᵥ y') ≤ x' ⬝ᵥ (G *ᵥ w)) →
        (∀ s, 0 < x' s → 0 < xb s) ∧ ∀ t, 0 < y' t → 0 < yb t) ∧
      Tendsto x atTop (𝓝 xb) ∧ Tendsto y atTop (𝓝 yb) := by
  have hstep := proximal_step_bounds hrank₁ hrank₂ hb₁ hb₂ hη hx₀ hx₀0 hy₀ hy₀0 hx hy
  have hpx : ∀ k, IsPlan par₁ (x k) := fun k => by
    cases k with
    | zero => exact hx₀
    | succ k => exact (hx k).1
  have hpy : ∀ k, IsPlan par₂ (y k) := fun k => by
    cases k with
    | zero => exact hy₀
    | succ k => exact (hy k).1
  have hpos := fun k => (hstep k).1
  obtain ⟨xs, ys, v, hxs, hys, hxsv, hysv, hsupx, hsupy, δ, hδ, hδx, hδy⟩ :=
    exists_strict hrank₁ hrank₂ G hx₀ hy₀
  set Z₁ := univ.filter (xs · = 0) with hZ₁
  set Z₂ := univ.filter (ys · = 0) with hZ₂
  -- the divergence from `(xs, ys)` and the steps
  set D : ℕ → ℝ := fun k => seqKL par₁ b₁ xs (x k) + seqKL par₂ b₂ ys (y k) with hD
  set E : ℕ → ℝ := fun k => seqKL par₁ b₁ (x (k + 1)) (x k) + seqKL par₂ b₂ (y (k + 1)) (y k)
    with hE
  set o : ℕ → ℝ := fun k => ∑ s ∈ Z₁, x k s + ∑ t ∈ Z₂, y k t with ho
  have hKL₁ : ∀ u k, IsPlan par₁ u → 0 ≤ seqKL par₁ b₁ u (x k) := fun u k hu =>
    seqKL_nonneg hb₁ hu (hpx k) (hpos k).1
  have hKL₂ : ∀ w k, IsPlan par₂ w → 0 ≤ seqKL par₂ b₂ w (y k) := fun w k hw =>
    seqKL_nonneg hb₂ hw (hpy k) (hpos k).2
  have hD0 : ∀ k, 0 ≤ D k := fun k => add_nonneg (hKL₁ _ _ hxs) (hKL₂ _ _ hys)
  have hE0 : ∀ k, 0 ≤ E k := fun k => add_nonneg (hKL₁ _ _ (hpx _)) (hKL₂ _ _ (hpy _))
  have ho0 : ∀ k, 0 ≤ o k := fun k => add_nonneg (sum_nonneg fun s _ => (hpx k).1 s)
    (sum_nonneg fun t _ => (hpy k).1 t)
  -- the decrease, with the gap to the value
  have hdec : ∀ k, D (k + 1) + E k + δ / η * o (k + 1) ≤ D k := by
    intro k
    have e1 := (hstep k).2.1 xs hxs
    have e2 := (hstep k).2.2.1 ys hys
    have e3 := hδx (x (k + 1)) (hpx _)
    have e4 := hδy (y (k + 1)) (hpy _)
    have : δ * o (k + 1) ≤ η * (D k - D (k + 1) - E k) := by
      simp only [ho, hD, hE]
      nlinarith
    have h2 : δ * o (k + 1) / η ≤ D k - D (k + 1) - E k := by
      rw [div_le_iff₀ hη]
      linarith
    rw [div_mul_eq_mul_div]
    linarith
  have hDle : ∀ k, D k ≤ D 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := hdec k
      have := hE0 k
      have := mul_nonneg (div_pos hδ hη).le (ho0 (k + 1))
      linarith
  have hsums : ∀ K, ∑ k ∈ range K, (E k + δ / η * o (k + 1)) ≤ D 0 := by
    intro K
    have : ∀ K, ∑ k ∈ range K, (E k + δ / η * o (k + 1)) ≤ D 0 - D K := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [sum_range_succ]
        linarith [hdec K]
    linarith [this K, hD0 K]
  have hEsum : Summable E := summable_of_sum_range_le hE0 fun K =>
    (sum_le_sum fun k _ => le_add_of_nonneg_right
      (mul_nonneg (div_pos hδ hη).le (ho0 (k + 1)))).trans (hsums K)
  have hosum : Summable fun k => o (k + 1) := by
    refine summable_of_sum_range_le (c := D 0 / (δ / η)) (fun k => ho0 (k + 1)) fun K => ?_
    have h1 : ∑ k ∈ range K, δ / η * o (k + 1) ≤ D 0 :=
      (sum_le_sum fun k _ => le_add_of_nonneg_left (hE0 k)).trans (hsums K)
    rw [← mul_sum] at h1
    exact (le_div_iff₀' (div_pos hδ hη)).2 h1
  have hE1 : Tendsto (fun k => seqKL par₁ b₁ (x (k + 1)) (x k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => hKL₁ _ _ (hpx _)) (fun k => le_add_of_nonneg_right (hKL₂ _ _ (hpy _)))
      hEsum.tendsto_atTop_zero
  have hE2 : Tendsto (fun k => seqKL par₂ b₂ (y (k + 1)) (y k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => hKL₂ _ _ (hpy _)) (fun k => le_add_of_nonneg_left (hKL₁ _ _ (hpx _)))
      hEsum.tendsto_atTop_zero
  have hC₁ : ∀ k, seqKL par₁ b₁ xs (x k) ≤ D 0 := fun k =>
    (le_add_of_nonneg_right (hKL₂ _ _ hys)).trans (hDle k)
  have hC₂ : ∀ k, seqKL par₂ b₂ ys (y k) ≤ D 0 := fun k =>
    (le_add_of_nonneg_left (hKL₁ _ _ hxs)).trans (hDle k)
  obtain ⟨ε₁, hε₁, hlow₁⟩ := exists_lower hrank₁ hb₁ hxs (D 0)
  obtain ⟨ε₂, hε₂, hlow₂⟩ := exists_lower hrank₂ hb₂ hys (D 0)
  -- a limit point of the run
  obtain ⟨⟨xb, yb⟩, ⟨hxb, hyb⟩, φ, hφ, hlim⟩ :=
    ((isCompact_plans hrank₁).prod (isCompact_plans hrank₂)).tendsto_subseq
      (x := fun k => (x (k + 1), y (k + 1))) fun k => ⟨hpx _, hpy _⟩
  have hlimx : Tendsto (fun n => x (φ n + 1)) atTop (𝓝 xb) := hlim.fst_nhds
  have hlimy : Tendsto (fun n => y (φ n + 1)) atTop (𝓝 yb) := hlim.snd_nhds
  have hcont : Continuous fun p : ((Σ h, A₁ h) → ℝ) × ((Σ h, A₂ h) → ℝ) =>
      p.1 ⬝ᵥ (G *ᵥ p.2) := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hU : ∀ u, Tendsto (fun n => u ⬝ᵥ (G *ᵥ y (φ n + 1))) atTop (𝓝 (u ⬝ᵥ (G *ᵥ yb))) :=
    fun u => (hcont.tendsto (u, yb)).comp (tendsto_const_nhds.prodMk_nhds hlimy)
  have hW : ∀ w, Tendsto (fun n => x (φ n + 1) ⬝ᵥ (G *ᵥ w)) atTop (𝓝 (xb ⬝ᵥ (G *ᵥ w))) :=
    fun w => (hcont.tendsto (xb, w)).comp (hlimx.prodMk_nhds tendsto_const_nhds)
  have hpayb : Tendsto (fun n => x (φ n + 1) ⬝ᵥ (G *ᵥ y (φ n + 1))) atTop
      (𝓝 (xb ⬝ᵥ (G *ᵥ yb))) := (hcont.tendsto (xb, yb)).comp (hlimx.prodMk_nhds hlimy)
  -- optimality of the limit against plans supported in the supports of `(xs, ys)`
  have hro₁ : ∀ u, IsPlan par₁ u → (∀ s, 0 < u s → 0 < xs s) →
      u ⬝ᵥ (G *ᵥ yb) ≤ xb ⬝ᵥ (G *ᵥ yb) := by
    intro u hu hsu
    have hT := tendsto_seqKL_sub hrank₁ hb₁ hxs hpx (fun k => (hpos k).1) hC₁ hE1 hu hsu
    have hle : ∀ n, u ⬝ᵥ (G *ᵥ y (φ n + 1)) - x (φ n + 1) ⬝ᵥ (G *ᵥ y (φ n + 1)) ≤
        η * (seqKL par₁ b₁ u (x (φ n)) - seqKL par₁ b₁ u (x (φ n + 1))) := fun n => by
      have := (hstep (φ n)).2.1 u hu
      have := hKL₁ (x (φ n + 1)) (φ n) (hpx _)
      nlinarith
    have hR := (hT.comp hφ.tendsto_atTop).const_mul η
    rw [mul_zero] at hR
    have := le_of_tendsto_of_tendsto' ((hU u).sub hpayb) hR hle
    linarith
  have hro₂ : ∀ w, IsPlan par₂ w → (∀ t, 0 < w t → 0 < ys t) →
      xb ⬝ᵥ (G *ᵥ yb) ≤ xb ⬝ᵥ (G *ᵥ w) := by
    intro w hw hsw
    have hT := tendsto_seqKL_sub hrank₂ hb₂ hys hpy (fun k => (hpos k).2) hC₂ hE2 hw hsw
    have hle : ∀ n, x (φ n + 1) ⬝ᵥ (G *ᵥ y (φ n + 1)) - x (φ n + 1) ⬝ᵥ (G *ᵥ w) ≤
        η * (seqKL par₂ b₂ w (y (φ n)) - seqKL par₂ b₂ w (y (φ n + 1))) := fun n => by
      have := (hstep (φ n)).2.2.1 w hw
      have := hKL₂ (y (φ n + 1)) (φ n) (hpy _)
      nlinarith
    have hR := (hT.comp hφ.tendsto_atTop).const_mul η
    rw [mul_zero] at hR
    have := le_of_tendsto_of_tendsto' (hpayb.sub (hW w)) hR hle
    linarith
  -- the value of the limit
  have hval : xb ⬝ᵥ (G *ᵥ yb) = v := le_antisymm ((hro₂ ys hys fun t h => h).trans (hxsv xb hxb))
    ((hysv yb hyb).trans (hro₁ xs hxs fun s h => h))
  -- the supports of the limit
  have hmemZ₁ : ∀ s, s ∈ Z₁ ↔ xs s = 0 := fun s => by simp [hZ₁]
  have hmemZ₂ : ∀ t, t ∈ Z₂ ↔ ys t = 0 := fun t => by simp [hZ₂]
  have hxo : ∀ k, ∀ s ∈ Z₁, x k s ≤ o k := fun k s hs =>
    (single_le_sum (fun s _ => (hpx k).1 s) hs).trans
      (le_add_of_nonneg_right (sum_nonneg fun t _ => (hpy k).1 t))
  have hyo : ∀ k, ∀ t ∈ Z₂, y k t ≤ o k := fun k t ht =>
    (single_le_sum (fun t _ => (hpy k).1 t) ht).trans
      (le_add_of_nonneg_left (sum_nonneg fun s _ => (hpx k).1 s))
  have hoφ : Tendsto (fun n => o (φ n + 1)) atTop (𝓝 0) :=
    hosum.tendsto_atTop_zero.comp hφ.tendsto_atTop
  have hxbpos : ∀ s, 0 < xs s → ε₁ ≤ xb s := fun s hs =>
    ge_of_tendsto (tendsto_pi_nhds.1 hlimx s) (Eventually.of_forall fun n =>
      (hlow₁ _ (hpx _) (hpos _).1 (hC₁ _) s hs).2)
  have hybpos : ∀ t, 0 < ys t → ε₂ ≤ yb t := fun t ht =>
    ge_of_tendsto (tendsto_pi_nhds.1 hlimy t) (Eventually.of_forall fun n =>
      (hlow₂ _ (hpy _) (hpos _).2 (hC₂ _) t ht).2)
  have hsupp₁ : ∀ u, IsPlan par₁ u → (∀ s ∈ Z₁, u s = 0) → ∀ s, 0 < u s → 0 < xs s :=
    fun u hu huZ s hs => (hxs.1 s).lt_of_ne fun h => hs.ne' (huZ s ((hmemZ₁ s).2 h.symm))
  have hsupp₂ : ∀ w, IsPlan par₂ w → (∀ t ∈ Z₂, w t = 0) → ∀ t, 0 < w t → 0 < ys t :=
    fun w hw hwZ t ht => (hys.1 t).lt_of_ne fun h => ht.ne' (hwZ t ((hmemZ₂ t).2 h.symm))
  -- penalties off the supports
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_penalty (par := par₂) (Gᵀ *ᵥ xb) v Z₂
    ⟨ys, hys, fun t ht => (hmemZ₂ t).1 ht⟩ fun w hw hwZ => by
      rw [dotProduct_transpose, ← hval]
      exact hro₂ w hw (hsupp₂ w hw hwZ)
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_penalty (par := par₁) (-(G *ᵥ yb)) (-v) Z₁
    ⟨xs, hxs, fun s hs => (hmemZ₁ s).1 hs⟩ fun u hu huZ => by
      rw [dotProduct_neg, ← hval]
      exact neg_le_neg (hro₁ u hu (hsupp₁ u hu huZ))
  -- the divergence from the limit grows at most by a summable sequence
  set Db : ℕ → ℝ := fun k => seqKL par₁ b₁ xb (x k) + seqKL par₂ b₂ yb (y k) with hDb
  have hDb0 : ∀ k, 0 ≤ Db k := fun k => add_nonneg (hKL₁ _ _ hxb) (hKL₂ _ _ hyb)
  have hDbstep : ∀ k, Db (k + 1) ≤ Db k + (K₁ + K₂) / η * o (k + 1) := by
    intro k
    have e1 := (hstep k).2.1 xb hxb
    have e2 := (hstep k).2.2.1 yb hyb
    have e3 := hK₂ (y (k + 1)) (hpy _)
    have e4 := hK₁ (x (k + 1)) (hpx _)
    rw [dotProduct_transpose] at e3
    rw [dotProduct_neg] at e4
    have e5 : K₁ * ∑ s ∈ Z₁, x (k + 1) s + K₂ * ∑ t ∈ Z₂, y (k + 1) t ≤ (K₁ + K₂) * o (k + 1) := by
      have h1 : ∑ s ∈ Z₁, x (k + 1) s ≤ o (k + 1) :=
        le_add_of_nonneg_right (sum_nonneg fun t _ => (hpy _).1 t)
      have h2 : ∑ t ∈ Z₂, y (k + 1) t ≤ o (k + 1) :=
        le_add_of_nonneg_left (sum_nonneg fun s _ => (hpx _).1 s)
      nlinarith
    have e6 := hE0 k
    have : η * (Db (k + 1) - Db k) ≤ (K₁ + K₂) * o (k + 1) := by
      simp only [hDb, hE] at e6 ⊢
      nlinarith
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hη]
    linarith
  have hlimDb : Tendsto (Db ∘ fun n => φ n + 1) atTop (𝓝 0) := by
    have := (tendsto_seqKL_of_tendsto (b := b₁) hxb fun s => tendsto_pi_nhds.1 hlimx s).add
      (tendsto_seqKL_of_tendsto (b := b₂) hyb fun t => tendsto_pi_nhds.1 hlimy t)
    rw [add_zero] at this
    exact this
  have hDb_lim : Tendsto Db atTop (𝓝 0) := tendsto_zero_of_le_add hDb0
    (fun k => mul_nonneg (div_nonneg (add_nonneg hK₁0 hK₂0) hη.le) (ho0 _))
    (hosum.mul_left _) hDbstep (fun a b h => Nat.add_lt_add_right (hφ h) 1) hlimDb
  have hxlim : Tendsto x atTop (𝓝 xb) := tendsto_pi_nhds.2 fun s =>
    tendsto_of_seqKL hrank₁ hb₁ hxb hpx (fun k => (hpos k).1) (squeeze_zero
      (fun k => hKL₁ _ _ hxb) (fun k => le_add_of_nonneg_right (hKL₂ _ _ hyb)) hDb_lim) s
  have hylim : Tendsto y atTop (𝓝 yb) := tendsto_pi_nhds.2 fun t =>
    tendsto_of_seqKL hrank₂ hb₂ hyb hpy (fun k => (hpos k).2) (squeeze_zero
      (fun k => hKL₂ _ _ hyb) (fun k => le_add_of_nonneg_left (hKL₁ _ _ hxb)) hDb_lim) t
  -- the limit is an equilibrium, by bounded regret
  have hx1 : Tendsto (fun k => x (k + 1)) atTop (𝓝 xb) := hxlim.comp (tendsto_add_atTop_nat 1)
  have hy1 : Tendsto (fun k => y (k + 1)) atTop (𝓝 yb) := hylim.comp (tendsto_add_atTop_nat 1)
  have hopt₁ : ∀ u, IsPlan par₁ u → u ⬝ᵥ (G *ᵥ yb) ≤ xb ⬝ᵥ (G *ᵥ yb) := by
    intro u hu
    have hT : Tendsto (fun k => u ⬝ᵥ (G *ᵥ y (k + 1)) - x (k + 1) ⬝ᵥ (G *ᵥ y (k + 1))) atTop
        (𝓝 (u ⬝ᵥ (G *ᵥ yb) - xb ⬝ᵥ (G *ᵥ yb))) :=
      ((hcont.tendsto (u, yb)).comp (tendsto_const_nhds.prodMk_nhds hy1)).sub
        ((hcont.tendsto (xb, yb)).comp (hx1.prodMk_nhds hy1))
    have hsum : ∀ K, ∑ k ∈ range K, (u ⬝ᵥ (G *ᵥ y (k + 1)) - x (k + 1) ⬝ᵥ (G *ᵥ y (k + 1))) ≤
        η * seqKL par₁ b₁ u (x 0) := by
      intro K
      have h1 : ∀ k, u ⬝ᵥ (G *ᵥ y (k + 1)) - x (k + 1) ⬝ᵥ (G *ᵥ y (k + 1)) ≤
          η * seqKL par₁ b₁ u (x k) - η * seqKL par₁ b₁ u (x (k + 1)) := fun k => by
        have := (hstep k).2.1 u hu
        have := hKL₁ (x (k + 1)) k (hpx _)
        nlinarith
      refine (sum_le_sum fun k _ => h1 k).trans ?_
      rw [sum_range_sub' (fun k => η * seqKL par₁ b₁ u (x k))]
      nlinarith [hKL₁ u K hu]
    linarith [le_zero_of_sum_le hT hsum]
  have hopt₂ : ∀ w, IsPlan par₂ w → xb ⬝ᵥ (G *ᵥ yb) ≤ xb ⬝ᵥ (G *ᵥ w) := by
    intro w hw
    have hT : Tendsto (fun k => x (k + 1) ⬝ᵥ (G *ᵥ y (k + 1)) - x (k + 1) ⬝ᵥ (G *ᵥ w)) atTop
        (𝓝 (xb ⬝ᵥ (G *ᵥ yb) - xb ⬝ᵥ (G *ᵥ w))) :=
      ((hcont.tendsto (xb, yb)).comp (hx1.prodMk_nhds hy1)).sub
        ((hcont.tendsto (xb, w)).comp (hx1.prodMk_nhds tendsto_const_nhds))
    have hsum : ∀ K, ∑ k ∈ range K, (x (k + 1) ⬝ᵥ (G *ᵥ y (k + 1)) - x (k + 1) ⬝ᵥ (G *ᵥ w)) ≤
        η * seqKL par₂ b₂ w (y 0) := by
      intro K
      have h1 : ∀ k, x (k + 1) ⬝ᵥ (G *ᵥ y (k + 1)) - x (k + 1) ⬝ᵥ (G *ᵥ w) ≤
          η * seqKL par₂ b₂ w (y k) - η * seqKL par₂ b₂ w (y (k + 1)) := fun k => by
        have := (hstep k).2.2.1 w hw
        have := hKL₂ (y (k + 1)) k (hpy _)
        nlinarith
      refine (sum_le_sum fun k _ => h1 k).trans ?_
      rw [sum_range_sub' (fun k => η * seqKL par₂ b₂ w (y k))]
      nlinarith [hKL₂ w K hw]
    linarith [le_zero_of_sum_le hT hsum]
  refine ⟨xb, yb, hxb, hyb, hopt₁, hopt₂, fun x' y' hx' hy' hu hw => ⟨fun s hs => ?_,
    fun t ht => ?_⟩, hxlim, hylim⟩
  · have hopt : ∀ y, IsPlan par₂ y → v ≤ x' ⬝ᵥ (G *ᵥ y) := fun y hy =>
      ((hysv y' hy').trans (hu xs hxs)).trans (hw y hy)
    exact hε₁.trans_le (hxbpos s (hsupx x' hx' hopt s hs))
  · have hopt : ∀ x, IsPlan par₁ x → x ⬝ᵥ (G *ᵥ y') ≤ v := fun x hx =>
      ((hu x hx).trans (hw ys hys)).trans (hxsv x' hx')
    exact hε₂.trans_le (hybpos t (hsupy y' hy' hopt t ht))

end Run

end MathlibExt.GameTheory.ProximalLastIterate
