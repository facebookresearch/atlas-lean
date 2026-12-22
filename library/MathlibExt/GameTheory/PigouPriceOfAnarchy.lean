/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PigouBound
public import MathlibExt.GameTheory.SelfishRouting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Pigou bound bounds the price of anarchy of nonatomic routing

This module proves that the Pigou bound `α(C)` of a class `C` of latency functions bounds the price
of anarchy of every nonatomic routing instance whose latencies lie in `C`, and computes the Pigou
bound of the polynomials of degree at most `d` with nonnegative coefficients.

## Main definitions

* `Pigou.polynomials`: the latency functions that are polynomials of degree at most `d` with
  nonnegative coefficients.

## Main statements

* `SelfishRouting.RoutingInstance.IsWardrop.ofReal_cost_le_bound_mul`: if every latency of the
  instance lies in `C`, then `C(f) ≤ α(C) C(f*)` in `[0, ∞]` for every Wardrop flow `f` and every
  flow `f*` feasible for the same demand.
* `Pigou.bound_polynomials`: the Pigou bound of the polynomials of degree at most `d ≥ 1` with
  nonnegative coefficients is `(1 - d (d + 1)^{-(d + 1)/d})⁻¹`;
  `Pigou.bound_polynomials_one`: it is `4/3` for `d = 1`;
  `Pigou.isTheta_bound_polynomials`: it grows as `d / ln d`.

## Implementation notes

The general bound follows Roughgarden's proof. The variational inequality of the Wardrop flow
(`IsWardrop.cost_le_sum_latency_mul_edgeFlow`) gives `C(f) ≤ ∑ₑ ℓₑ(fₑ) f*ₑ`, and on each edge the
Pigou ratio with `r = fₑ` and `x = f*ₑ` (`Pigou.ratio_le_bound`) gives
`fₑ ℓₑ(fₑ) ≤ α (f*ₑ ℓₑ(f*ₑ) + (fₑ - f*ₑ) ℓₑ(fₑ))`; summing over the edges gives
`C(f) ≤ α C(f*)`. When `α = ∞` and `C(f*) = 0`, the flow `f*` uses only edges of zero latency, so
it is a Wardrop flow, and `C(f) = C(f*) = 0` as all Wardrop flows have the same cost
(`IsWardrop.cost_eq`).

For the polynomials, let `s = (d + 1)^{-1/d}`, so that `(d + 1) s^d = 1`. Bernoulli's inequality
at `s` gives `t - t^{d+1} ≤ s - s^{d+1} = d (d + 1)^{-(d+1)/d} = β_d` for `t ≥ 0`, hence
`x r^i - x^{i+1} ≤ β_d r^{i+1}` for every `i ≤ d`. Summing over the coefficients,
`x c(r) - x c(x) ≤ β_d r c(r)`, so the split cost is at least `(1 - β_d) r c(r)`. The monomial
`x^d` with `r = 1` and `x = s` attains the bound. The growth `Θ(d / ln d)` follows from
`1 - u ≤ e^{-u} ≤ 1 - u + u²` for `u = ln(d + 1) / d`, which give
`(d + 1) / (1 + ln(d + 1)) ≤ α ≤ 2 (d + 1) / ln(d + 1)` for `d ≥ 4`.

## References

* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013, Lecture 11:
  Table 1 (p. 5), the Pigou bound (2) and Theorem 3.3 (p. 6), and the proof of Theorem 3.3
  (Section 5, pp. 8–9). <https://theory.stanford.edu/~tim/f13/l/l11.pdf>
* T. Roughgarden, *The price of anarchy is independent of the network topology*, Journal of
  Computer and System Sciences 67(2) (2003), 341–364, Proposition 5.1, with the numbering and
  pages of the author's version of 23 December 2002 (the version read), pp. 18–19.
  <https://theory.stanford.edu/~tim/papers/indep.pdf>
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Finset
open scoped NNReal ENNReal

namespace SelfishRouting.RoutingInstance

open Pigou

variable {E ι P : Type*} [Fintype E] [Fintype P] [DecidableEq E] [DecidableEq ι]
  {N : RoutingInstance E ι P}

-- A flow of zero cost is a Wardrop flow when the latencies are nonnegative on `[0, ∞)`.
private theorem isWardrop_of_cost_eq_zero {g : P → ℝ} {r : ι → ℝ}
    (hnn : ∀ e x, 0 ≤ x → 0 ≤ N.latency e x) (hg : N.IsFeasible r g) (h0 : N.cost g = 0) :
    N.IsWardrop g := by
  have hge : ∀ e, 0 ≤ N.edgeFlow g e := edgeFlow_nonneg hg.1
  have hterm : ∀ e, N.latency e (N.edgeFlow g e) * N.edgeFlow g e = 0 := by
    have h := (sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg (hnn e _ (hge e)) (hge e)).1 h0
    exact fun e ↦ h e (mem_univ e)
  intro p q _ hp
  have hzero : N.pathLatency g p = 0 := by
    refine sum_eq_zero fun e he ↦ ?_
    have hpos : 0 < N.edgeFlow g e := by
      refine hp.trans_le ?_
      exact single_le_sum (f := g) (fun p _ ↦ hg.1 p) (by simp [he])
    rcases mul_eq_zero.1 (hterm e) with h | h
    · exact h
    · exact absurd h hpos.ne'
  rw [hzero]
  exact sum_nonneg fun e _ ↦ hnn e _ (hge e)

/-- **The Pigou bound bounds the price of anarchy of nonatomic routing.** Let $\mathcal C$ be a
class of nonnegative, continuous and nondecreasing latency functions on $[0, \infty)$, with Pigou
bound $\alpha(\mathcal C) \in [0, \infty]$. Consider a nonatomic routing instance, with finitely
many edges, paths and commodities, in which the latency function of every edge agrees on
$[0, \infty)$ with a member of $\mathcal C$. Then every Wardrop flow $f$ and every flow $f^*$
feasible for the same demand satisfy

$$C(f) \le \alpha(\mathcal C)\, C(f^*)$$

in $[0, \infty]$, where $C$ is the cost $\sum_e \ell_e(f_e)\, f_e$ and $\infty \cdot 0 = 0$.

Source's version: Roughgarden states the bound for networks with one source and one sink, as
$C(f)/C(f^*) \le \alpha(\mathcal C)$ for an equilibrium flow $f$ and an optimal flow $f^*$.

Source: T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013,
Lecture 11, Theorem 3.3 (p. 6) and its proof (Section 5, pp. 8–9).
<https://theory.stanford.edu/~tim/f13/l/l11.pdf> -/
theorem IsWardrop.ofReal_cost_le_bound_mul [Finite ι] {C : Set Latency}
    (hC : ∀ e, ∃ c ∈ C, ∀ x : ℝ≥0, N.latency e x = c x) {r : ι → ℝ} {f g : P → ℝ}
    (hW : N.IsWardrop f) (hf : N.IsFeasible r f) (hg : N.IsFeasible r g) :
    ENNReal.ofReal (N.cost f) ≤ bound C * ENNReal.ofReal (N.cost g) := by
  choose c hcC hc using hC
  have hlat : ∀ e (x : ℝ) (hx : 0 ≤ x), N.latency e x = c e ⟨x, hx⟩ := fun e x hx ↦ hc e ⟨x, hx⟩
  have hnn : ∀ e x, 0 ≤ x → 0 ≤ N.latency e x := fun e x hx ↦ by
    rw [hlat e x hx]
    exact (c e ⟨x, hx⟩).2
  have hmono : ∀ e, MonotoneOn (N.latency e) (Set.Ici 0) := fun e x hx y hy hxy ↦ by
    rw [hlat e x hx, hlat e y hy]
    exact NNReal.coe_le_coe.2 ((c e).monotone hxy)
  have hfe : ∀ e, 0 ≤ N.edgeFlow f e := edgeFlow_nonneg hf.1
  have hge : ∀ e, 0 ≤ N.edgeFlow g e := edgeFlow_nonneg hg.1
  have hcostg : 0 ≤ N.cost g := sum_nonneg fun e _ ↦ mul_nonneg (hnn e _ (hge e)) (hge e)
  by_cases htop : bound C = ⊤
  · rcases hcostg.eq_or_lt with h0 | hpos
    · -- A flow of zero cost is a Wardrop flow, and all Wardrop flows have the same cost.
      have hWg := isWardrop_of_cost_eq_zero hnn hg h0.symm
      rw [hW.cost_eq hmono hf hWg hg, ← h0, ENNReal.ofReal_zero]
      exact zero_le
    · rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.2 hpos).ne']
      exact le_top
  · set a := (bound C).toReal with ha_def
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hbound : bound C = ENNReal.ofReal a := (ENNReal.ofReal_toReal htop).symm
    -- On each edge, the Pigou ratio of `fₑ` against `gₑ` is at most the bound.
    have hedge : ∀ e, N.latency e (N.edgeFlow f e) * N.edgeFlow f e ≤
        a * (N.latency e (N.edgeFlow g e) * N.edgeFlow g e +
          (N.edgeFlow f e - N.edgeFlow g e) * N.latency e (N.edgeFlow f e)) := by
      intro e
      set x : ℝ≥0 := ⟨N.edgeFlow f e, hfe e⟩
      set y : ℝ≥0 := ⟨N.edgeFlow g e, hge e⟩
      have hratio : ratio (c e) x y ≤ bound C := ratio_le_bound ⟨c e, hcC e⟩ x y
      have hxv : (x : ℝ) = N.edgeFlow f e := rfl
      have hyv : (y : ℝ) = N.edgeFlow g e := rfl
      have hcx : ((c e x : ℝ≥0) : ℝ) = N.latency e (N.edgeFlow f e) := (hlat e _ (hfe e)).symm
      have hcy : ((c e y : ℝ≥0) : ℝ) = N.latency e (N.edgeFlow g e) := (hlat e _ (hge e)).symm
      have heq : equilibriumCost (c e) x = N.latency e (N.edgeFlow f e) * N.edgeFlow f e := by
        rw [equilibriumCost, hxv, hcx, mul_comm]
      have hsplit : splitCost (c e) x y = N.latency e (N.edgeFlow g e) * N.edgeFlow g e +
          (N.edgeFlow f e - N.edgeFlow g e) * N.latency e (N.edgeFlow f e) := by
        rw [splitCost, hxv, hyv, hcx, hcy]
        ring
      rw [← heq, ← hsplit]
      by_cases hz : splitCost (c e) x y = 0
      · rw [equilibriumCost_eq_zero_of_splitCost_eq_zero (c e) hz, hz, mul_zero]
      · have hp : 0 < splitCost (c e) x y := lt_of_le_of_ne (splitCost_nonneg _ _ _) (Ne.symm hz)
        rw [ratio, ite_eq_right hz, hbound, ENNReal.ofReal_le_ofReal_iff ha,
          div_le_iff₀ hp] at hratio
        linarith
    have hsum := sum_le_sum fun e (_ : e ∈ univ) ↦ hedge e
    rw [← mul_sum] at hsum
    have hvi := hW.cost_le_sum_latency_mul_edgeFlow hf hg
    have hexp : ∑ e, (N.latency e (N.edgeFlow g e) * N.edgeFlow g e +
        (N.edgeFlow f e - N.edgeFlow g e) * N.latency e (N.edgeFlow f e)) =
        N.cost g + N.cost f - ∑ e, N.latency e (N.edgeFlow f e) * N.edgeFlow g e := by
      simp only [cost, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun e _ ↦ ?_
      ring
    rw [hexp] at hsum
    have hreal : N.cost f ≤ a * N.cost g := by
      calc N.cost f ≤ a * (N.cost g + N.cost f -
            ∑ e, N.latency e (N.edgeFlow f e) * N.edgeFlow g e) := hsum
        _ ≤ a * N.cost g := by
          refine mul_le_mul_of_nonneg_left ?_ ha
          linarith
    rw [hbound, ← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal hreal

end SelfishRouting.RoutingInstance

namespace Pigou

/- The latency functions that are polynomials of degree at most `d` with nonnegative
coefficients. -/
def polynomials (d : ℕ) : Set Latency :=
  {c | ∃ a : ℕ → ℝ≥0, ∀ x, c x = ∑ i ∈ Finset.range (d + 1), a i * x ^ i}

-- The monomial `x ↦ x ^ d` as a latency function.
private def monomial (d : ℕ) : Latency where
  toFun x := x ^ d
  monotone' _ _ h := pow_le_pow_left₀ zero_le h d
  continuous_toFun := continuous_pow d

private theorem monomial_mem_polynomials (d : ℕ) : monomial d ∈ polynomials d := by
  classical
  refine ⟨fun i ↦ if i = d then 1 else 0, fun x ↦ ?_⟩
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range,
    Nat.lt_succ_self, ite_true]
  rfl

-- The maximizer `s = (d + 1)^{-1/d}` of `t - t^{d+1}` on `[0, ∞)`.
private noncomputable def maximizer (d : ℕ) : ℝ := ((d : ℝ) + 1) ^ (-(1 / (d : ℝ)))

private theorem maximizer_pos (d : ℕ) : 0 < maximizer d :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem maximizer_pow {d : ℕ} (hd : 1 ≤ d) : maximizer d ^ d = ((d : ℝ) + 1)⁻¹ := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [maximizer, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), neg_mul, one_div,
    inv_mul_cancel₀ hd0, Real.rpow_neg_one]

-- The tangent line at the maximizer: `t - t^{d+1} ≤ s - s^{d+1}` for `t ≥ 0`.
private theorem sub_pow_le {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ (d + 1) ≤ maximizer d - maximizer d ^ (d + 1) := by
  set s := maximizer d with hs_def
  have hs := maximizer_pos d
  have hsd := maximizer_pow hd
  rw [← hs_def] at hsd
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ t / s - 1 by
    have : 0 ≤ t / s := div_nonneg ht hs.le
    linarith) (d + 1)
  rw [add_sub_cancel, div_pow] at hb
  have hsd1 : 0 < s ^ (d + 1) := pow_pos hs _
  rw [le_div_iff₀ hsd1] at hb
  -- `(d + 1) s^d = 1`
  have hkey : ((d : ℝ) + 1) * s ^ d = 1 := by
    rw [hsd, mul_inv_cancel₀ (by positivity)]
  have hs0 : s ≠ 0 := hs.ne'
  have h1 : (t / s - 1) * s ^ (d + 1) = (t - s) * s ^ d := by
    have : t / s * s = t := div_mul_cancel₀ t hs0
    calc (t / s - 1) * s ^ (d + 1) = (t / s * s - s) * s ^ d := by rw [pow_succ]; ring
      _ = (t - s) * s ^ d := by rw [this]
  have : (1 + ((d + 1 : ℕ) : ℝ) * (t / s - 1)) * s ^ (d + 1) = s ^ (d + 1) + (t - s) := by
    calc (1 + ((d + 1 : ℕ) : ℝ) * (t / s - 1)) * s ^ (d + 1)
        = s ^ (d + 1) + ((d + 1 : ℕ) : ℝ) * ((t / s - 1) * s ^ (d + 1)) := by ring
      _ = s ^ (d + 1) + (t - s) * (((d : ℝ) + 1) * s ^ d) := by rw [h1]; push_cast; ring
      _ = s ^ (d + 1) + (t - s) := by rw [hkey, mul_one]
  linarith

private theorem beta_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ maximizer d - maximizer d ^ (d + 1) := by
  have h := sub_pow_le hd (le_refl (0 : ℝ))
  simpa using h

-- The bound `β_d = s - s^{d+1}` on `x r^i - x^{i+1}` relative to `r^{i+1}`, for `i ≤ d`.
private theorem mul_pow_sub_pow_le {d i : ℕ} (hd : 1 ≤ d) (hi : i ≤ d) {x r : ℝ} (hx : 0 ≤ x)
    (hr : 0 ≤ r) :
    x * r ^ i - x ^ (i + 1) ≤ (maximizer d - maximizer d ^ (d + 1)) * r ^ (i + 1) := by
  have hβ : 0 ≤ maximizer d - maximizer d ^ (d + 1) := beta_nonneg hd
  rcases hr.eq_or_lt with hr0 | hrpos
  · subst hr0
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · rw [zero_pow hi0.ne', zero_pow (by omega), mul_zero, mul_zero, zero_sub, neg_nonpos]
      positivity
  · set t := x / r with ht_def
    have ht : 0 ≤ t := div_nonneg hx hrpos.le
    have hxr : x = t * r := by rw [ht_def, div_mul_cancel₀ _ hrpos.ne']
    have hlhs : x * r ^ i - x ^ (i + 1) = (t - t ^ (i + 1)) * r ^ (i + 1) := by
      rw [hxr, mul_pow, pow_succ r i]
      ring
    rw [hlhs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rcases le_or_gt t 1 with ht1 | ht1
    · have := pow_le_pow_of_le_one ht ht1 (show i + 1 ≤ d + 1 by omega)
      linarith [sub_pow_le hd ht]
    · have : t ≤ t ^ (i + 1) := by
        calc t = t ^ 1 := (pow_one t).symm
          _ ≤ t ^ (i + 1) := pow_le_pow_right₀ ht1.le (by omega)
      linarith

-- The value `α_d = (1 - β_d)⁻¹`, where `β_d = s - s^{d+1} = d (d+1)^{-(d+1)/d}`.
private theorem beta_eq {d : ℕ} (hd : 1 ≤ d) :
    maximizer d - maximizer d ^ (d + 1) = d * ((d : ℝ) + 1) ^ (-((d : ℝ) + 1) / d) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hexp : -((d : ℝ) + 1) / d = -1 + -(1 / (d : ℝ)) := by
    field_simp
    ring
  rw [hexp, Real.rpow_add (by positivity), Real.rpow_neg_one, ← maximizer, pow_succ,
    maximizer_pow hd]
  field_simp
  ring

private theorem beta_lt_one {d : ℕ} (hd : 1 ≤ d) : maximizer d - maximizer d ^ (d + 1) < 1 := by
  have hs := maximizer_pos d
  have hs1 : maximizer d ≤ 1 := by
    rw [maximizer]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
      (by have : (0 : ℝ) ≤ 1 / d := by positivity
          linarith)
  have : 0 < maximizer d ^ (d + 1) := pow_pos hs _
  linarith

/-- **The Pigou bound of polynomial latency functions.** For an integer $d \ge 1$, the class of
latency functions $c(x) = \sum_{i=0}^{d} a_i x^i$ on $[0, \infty)$ with nonnegative coefficients
$a_0, \dots, a_d$ has Pigou bound

$$\Bigl(1 - d\,(d + 1)^{-(d + 1)/d}\Bigr)^{-1}.$$

Source's version: Roughgarden's article computes this value as the largest price of anarchy of the
instances with latencies in the class, with the anarchy value it defines, and his lecture notes
state that it is the Pigou bound.

Source: T. Roughgarden, *The price of anarchy is independent of the network topology*, Journal of
Computer and System Sciences 67(2) (2003), 341–364, Proposition 5.1 (pp. 18–19 of the author's
version of 23 December 2002, the version read), <https://theory.stanford.edu/~tim/papers/indep.pdf>;
T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013, Lecture 11,
Table 1 (p. 5) and p. 6. <https://theory.stanford.edu/~tim/f13/l/l11.pdf> -/
theorem bound_polynomials {d : ℕ} (hd : 1 ≤ d) :
    bound (polynomials d) =
      ENNReal.ofReal (1 - d * ((d : ℝ) + 1) ^ (-((d : ℝ) + 1) / d))⁻¹ := by
  rw [← beta_eq hd]
  set β := maximizer d - maximizer d ^ (d + 1) with hβ_def
  have hβ1 : β < 1 := beta_lt_one hd
  have hβ0 : 0 ≤ β := beta_nonneg hd
  have hα1 : 1 ≤ (1 - β)⁻¹ := by
    rw [le_inv_comm₀ one_pos (by linarith), inv_one]
    linarith
  apply le_antisymm
  · refine iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun x ↦ ?_
    obtain ⟨a, ha⟩ := c.2
    -- `x c(r) - x c(x) ≤ β r c(r)`, summed over the monomials.
    have hsum : (x : ℝ) * (c.1 r : ℝ) - (x : ℝ) * (c.1 x : ℝ) ≤ β * ((r : ℝ) * (c.1 r : ℝ)) := by
      rw [ha r, ha x]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have h := mul_pow_sub_pow_le hd hi' x.2 r.2
      have ha0 : (0 : ℝ) ≤ a i := (a i).2
      have := mul_le_mul_of_nonneg_left h ha0
      calc (x : ℝ) * ((a i : ℝ) * (r : ℝ) ^ i) - (x : ℝ) * ((a i : ℝ) * (x : ℝ) ^ i)
          = (a i : ℝ) * ((x : ℝ) * (r : ℝ) ^ i - (x : ℝ) ^ (i + 1)) := by ring
        _ ≤ (a i : ℝ) * (β * (r : ℝ) ^ (i + 1)) := this
        _ = β * ((r : ℝ) * ((a i : ℝ) * (r : ℝ) ^ i)) := by ring
    have hsplit : (1 - β) * equilibriumCost c.1 r ≤ splitCost c.1 r x := by
      unfold equilibriumCost splitCost
      linarith
    by_cases hz : splitCost c.1 r x = 0
    · rw [ratio, ite_eq_left hz, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hα1
    · have hp : 0 < splitCost c.1 r x := lt_of_le_of_ne (splitCost_nonneg _ _ _) (Ne.symm hz)
      rw [ratio, ite_eq_right hz]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hp, inv_mul_eq_div, le_div_iff₀ (by linarith), mul_comm]
      exact hsplit
  · -- The monomial `x^d` at the demand `1` and the split `s`.
    set s : ℝ≥0 := ⟨maximizer d, (maximizer_pos d).le⟩
    have hsv : (s : ℝ) = maximizer d := rfl
    have h : ratio (monomial d) 1 s ≤ bound (polynomials d) :=
      ratio_le_bound ⟨monomial d, monomial_mem_polynomials d⟩ 1 s
    have hm : ∀ x : ℝ≥0, ((monomial d x : ℝ≥0) : ℝ) = (x : ℝ) ^ d := fun x ↦ by
      change ((x ^ d : ℝ≥0) : ℝ) = _
      push_cast
      rfl
    have heq : equilibriumCost (monomial d) 1 = 1 := by
      rw [equilibriumCost, hm]
      simp
    have hsplit : splitCost (monomial d) 1 s = 1 - β := by
      rw [splitCost, hm, hm, hsv, hβ_def]
      push_cast
      ring
    have hne : splitCost (monomial d) 1 s ≠ 0 := by rw [hsplit]; linarith
    calc ENNReal.ofReal (1 - β)⁻¹ = ratio (monomial d) 1 s := by
          rw [ratio, ite_eq_right hne, heq, hsplit, one_div]
      _ ≤ bound (polynomials d) := h

/-- **The Pigou bound of affine latency functions is 4/3.** The class of latency functions
$c(x) = a x + b$ on $[0, \infty)$ with $a, b \ge 0$ has Pigou bound $4/3$.

Source: T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013,
Lecture 11, Table 1 (p. 5) and p. 6. <https://theory.stanford.edu/~tim/f13/l/l11.pdf> -/
theorem bound_polynomials_one : bound (polynomials 1) = 4 / 3 := by
  rw [bound_polynomials le_rfl, show (1 - ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) ^
    (-(((1 : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ)))⁻¹ = 4 / 3 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

-- `β_d = (d / (d + 1)) e^{-L / d}` with `L = log(d + 1)`.
private theorem beta_eq_exp {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * ((d : ℝ) + 1) ^ (-((d : ℝ) + 1) / d) =
      d / (d + 1) * Real.exp (-(Real.log ((d : ℝ) + 1) / d)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hpos : (0 : ℝ) < d + 1 := by positivity
  rw [Real.rpow_def_of_pos hpos]
  have h : Real.log ((d : ℝ) + 1) * (-((d : ℝ) + 1) / d) =
      -Real.log ((d : ℝ) + 1) + -(Real.log ((d : ℝ) + 1) / d) := by
    field_simp
    ring
  rw [h, Real.exp_add, Real.exp_neg, Real.exp_log hpos]
  field_simp

-- `1 - β_d ≤ (1 + L) / (d + 1)`, from `e^{-u} ≥ 1 - u`.
private theorem one_sub_beta_le {d : ℕ} (hd : 1 ≤ d) :
    1 - (d : ℝ) * ((d : ℝ) + 1) ^ (-((d : ℝ) + 1) / d) ≤
      (1 + Real.log ((d : ℝ) + 1)) / (d + 1) := by
  rw [beta_eq_exp hd]
  have hd0 : (0 : ℝ) < d := by positivity
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  set L := Real.log ((d : ℝ) + 1)
  have hexp : 1 - L / d ≤ Real.exp (-(L / d)) := by linarith [Real.add_one_le_exp (-(L / d))]
  have h1 : d / (d + 1) * (1 - L / d) ≤ d / (d + 1) * Real.exp (-(L / d)) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  have h2 : (d : ℝ) / (d + 1) * (1 - L / d) = 1 - (1 + L) / (d + 1) := by
    field_simp
    ring
  linarith

-- `2 log(d + 1) ≤ d` for `d ≥ 4`, from `e^y ≥ 1 + y + y²/2`.
private theorem two_mul_log_le {d : ℕ} (hd : 4 ≤ d) : 2 * Real.log ((d : ℝ) + 1) ≤ d := by
  have h4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ d / 2 by positivity)
  have h : (d : ℝ) + 1 ≤ Real.exp (d / 2) := by nlinarith
  have := Real.log_le_log (by positivity) h
  rw [Real.log_exp] at this
  linarith

-- `L / (2 (d + 1)) ≤ 1 - β_d` for `d ≥ 4`, from `e^{-u} ≤ 1 - u + u²` for `0 ≤ u ≤ 1`.
private theorem le_one_sub_beta {d : ℕ} (hd : 4 ≤ d) :
    Real.log ((d : ℝ) + 1) / (2 * (d + 1)) ≤
      1 - (d : ℝ) * ((d : ℝ) + 1) ^ (-((d : ℝ) + 1) / d) := by
  rw [beta_eq_exp (by omega)]
  have hd0 : (0 : ℝ) < d := by positivity
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hL := two_mul_log_le hd
  set L := Real.log ((d : ℝ) + 1)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  set u := L / d with hu_def
  have hu0 : 0 ≤ u := div_nonneg hL0 hd0.le
  have hu2 : u ≤ 1 / 2 := by
    rw [hu_def, div_le_iff₀ hd0]
    linarith
  have hexp : Real.exp (-u) ≤ 1 - u + u ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := -u)
      (by rw [abs_neg, abs_of_nonneg hu0]; linarith)
    have := (abs_le.1 h).2
    nlinarith
  have h1 : d / (d + 1) * Real.exp (-u) ≤ d / (d + 1) * (1 - u + u ^ 2) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  have h2 : (d : ℝ) / (d + 1) * (1 - u + u ^ 2) = (d - L + L * u) / (d + 1) := by
    rw [hu_def]
    field_simp
  have hLu : L * u ≤ L / 2 := by nlinarith
  have h3 : 1 - (d - L + L * u) / (d + 1) ≥ L / (2 * (d + 1)) := by
    rw [ge_iff_le, div_le_iff₀ (by positivity)]
    have : (1 - (d - L + L * u) / (d + 1)) * (2 * (d + 1)) = 2 * (1 + L - L * u) := by
      field_simp
      ring
    rw [this]
    linarith
  linarith

private theorem log_pos_of_two_le {d : ℕ} (hd : 2 ≤ d) : 0 < Real.log (d : ℝ) :=
  Real.log_pos (by exact_mod_cast hd)

private theorem isTheta_formula :
    (fun d : ℕ ↦ (1 - d * ((d : ℝ) + 1) ^ (-((d : ℝ) + 1) / d))⁻¹) =Θ[Filter.atTop]
      fun d : ℕ ↦ (d : ℝ) / Real.log d := by
  refine ⟨Asymptotics.IsBigO.of_bound 4 ?_, Asymptotics.IsBigO.of_bound 3 ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 4] with d hd
    have hd0 : (0 : ℝ) < d := by positivity
    have hlogd := log_pos_of_two_le (show 2 ≤ d by omega)
    have hlow := le_one_sub_beta hd
    set L := Real.log ((d : ℝ) + 1)
    have hLd : Real.log d ≤ L := Real.log_le_log hd0 (by linarith)
    have hL0 : 0 < L := Real.log_pos (by linarith)
    set γ := 1 - (d : ℝ) * ((d : ℝ) + 1) ^ (-((d : ℝ) + 1) / d)
    have hγ : 0 < γ := lt_of_lt_of_le (div_pos hL0 (by positivity)) hlow
    rw [Real.norm_of_nonneg (inv_nonneg.2 hγ.le), Real.norm_of_nonneg (div_nonneg hd0.le hlogd.le)]
    -- `γ⁻¹ ≤ 2 (d + 1) / L ≤ 4 d / log d`
    rw [inv_le_iff_one_le_mul₀ hγ]
    have h4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
    calc (1 : ℝ) ≤ L / (2 * (d + 1)) * (4 * (d / Real.log d)) := by
          rw [show L / (2 * ((d : ℝ) + 1)) * (4 * ((d : ℝ) / Real.log d)) =
            (L / Real.log d) * (2 * (d : ℝ) / ((d : ℝ) + 1)) by field_simp; ring]
          have h5 : 1 ≤ L / Real.log d := by rw [le_div_iff₀ hlogd]; linarith
          have h6 : 1 ≤ 2 * (d : ℝ) / ((d : ℝ) + 1) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          nlinarith
      _ ≤ γ * (4 * (d / Real.log d)) :=
          mul_le_mul_of_nonneg_right hlow (mul_nonneg (by norm_num) (div_nonneg hd0.le hlogd.le))
      _ = 4 * (d / Real.log d) * γ := mul_comm _ _
  · filter_upwards [Filter.eventually_ge_atTop 4] with d hd
    have hd0 : (0 : ℝ) < d := by positivity
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    have hlogd := log_pos_of_two_le (show 2 ≤ d by omega)
    have hup := one_sub_beta_le (show 1 ≤ d by omega)
    set L := Real.log ((d : ℝ) + 1)
    -- `1 + L ≤ 3 log d`
    have hL2 : L ≤ 2 * Real.log d := by
      rw [← Real.log_rpow hd0, show ((d : ℝ) ^ (2 : ℝ)) = (d : ℝ) ^ 2 by norm_cast]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have h1 : 1 ≤ Real.log d := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1)
        (le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hd3)
    have hL0 : 0 < L := Real.log_pos (by linarith)
    set γ := 1 - (d : ℝ) * ((d : ℝ) + 1) ^ (-((d : ℝ) + 1) / d)
    have hγ : 0 < γ := lt_of_lt_of_le (div_pos hL0 (by positivity)) (le_one_sub_beta hd)
    rw [Real.norm_of_nonneg (div_nonneg hd0.le hlogd.le), Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
    -- `d / log d ≤ 3 / γ`, as `γ ≤ (1 + L) / (d + 1) ≤ 3 log d / d`
    have hγle : γ ≤ 3 * Real.log d / d := by
      calc γ ≤ (1 + L) / (d + 1) := hup
        _ ≤ 3 * Real.log d / (d + 1) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 3 * Real.log d / d := div_le_div_of_nonneg_left (by positivity) hd0 (by linarith)
    calc (d : ℝ) / Real.log d = 3 * (3 * Real.log d / d)⁻¹ := by
          field_simp
      _ ≤ 3 * γ⁻¹ := by gcongr

/-- **The Pigou bound of polynomials grows as d / ln d.** For $d \ge 1$, let $\alpha_d$ be the Pigou
bound of the class of latency functions $c(x) = \sum_{i=0}^{d} a_i x^i$ on $[0, \infty)$ with
nonnegative coefficients. Then $\alpha_d = \Theta(d / \ln d)$ as $d \to \infty$: there are
constants $c, C > 0$ with $c\, d / \ln d \le \alpha_d \le C\, d / \ln d$ for all large $d$.

Source: T. Roughgarden, *The price of anarchy is independent of the network topology*, Journal of
Computer and System Sciences 67(2) (2003), 341–364, Proposition 5.1 (pp. 18–19 of the author's
version of 23 December 2002, the version read).
<https://theory.stanford.edu/~tim/papers/indep.pdf> -/
theorem isTheta_bound_polynomials :
    (fun d : ℕ ↦ (bound (polynomials d)).toReal) =Θ[Filter.atTop]
      fun d : ℕ ↦ (d : ℝ) / Real.log d := by
  refine Filter.EventuallyEq.trans_isTheta ?_ isTheta_formula
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  have hnn : 0 ≤ (1 - (d : ℝ) * ((d : ℝ) + 1) ^ (-((d : ℝ) + 1) / d))⁻¹ := by
    rw [← beta_eq hd]
    exact inv_nonneg.2 (by linarith [beta_lt_one hd])
  rw [bound_polynomials hd, ENNReal.toReal_ofReal hnn]

end Pigou

end MathlibExt.GameTheory
