/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Optimal stopping with a projected value function

A Markov chain on a finite set `S` moves from `s` to `y` with probability `P s y` (rows summing to
at most `1`; the missing mass kills the chain). Continuing in state `s` earns `r s`, stopping earns
`g s`, and rewards are discounted by `0 ≤ γ < 1`. The operator
`H Q s = r s + γ * ∑ y, P s y * max (g y) (Q y)` acts on continuation values; its fixed point `Q*`
is the value of continuing, and `V* = max g Q*` is the optimal value of stopping, the solution of
the Bellman equation `V* = max g (r + γ P V*)`.

Weighted by `d ≥ 0` with `∑ s, d s * P s y ≤ d y` (for a stochastic matrix, an invariant measure),
and with `N u = ∑ s, d s * u s ^ 2`, `projected_stopping_fixedPoint` proves:

1. `N (H Q - H Q') ≤ γ ^ 2 * N (Q - Q')`;
2. for the `d`-orthogonal projection `proj` onto a subspace `Φ` and `d > 0`, the composition
   `proj ∘ H` has exactly one fixed point `Q̂`, and its iterates converge to `Q̂` from every start;
3. `N (Q* - Q̂) ≤ N (Q* - proj Q*) / (1 - γ ^ 2)`.

`stopping_rule_value_le`: for any `Q̂`, the rule that stops at the first state with `g ≥ Q̂` has
a value `V̂` with `V̂ ≤ V*` and `N (V* - V̂) ≤ N (Q* - Q̂) / (1 - γ) ^ 2`.

For an ergodic chain and its stationary distribution `d`, items 1 and 3 of
`projected_stopping_fixedPoint`, and the existence and uniqueness in its item 2, are Lemmas 4 and 5
of Tsitsiklis and Van Roy; their Lemma 7 bounds the expected loss of the rule built from the
projected fixed point by `2 / ((1 - γ) * √(1 - γ ^ 2))` times `√(N (Q* - proj Q*))`.

## Implementation notes

Values are defined by their Bellman equations. `H` and the equation of the rule are contractions
for the supremum distance, which gives their fixed points. For item 2, `N` controls each
coordinate when `d > 0`, so an iterate of `proj ∘ H` contracts the supremum distance. The bound on
`V* - V̂` comes from `0 ≤ V* - V̂ ≤ |Q* - Q̂| + γ 1_C P (V* - V̂)`, where `C = {g < Q̂}`, and from
`N (P f) ≤ N f`.

## References

* J. N. Tsitsiklis and B. Van Roy, *Optimal stopping of Markov processes: Hilbert space theory,
  approximation algorithms, and an application to pricing high-dimensional financial
  derivatives*, IEEE Transactions on Automatic Control 44(10), 1840–1851, 1999.
-/

@[expose] public section

namespace ProbabilityTheory.ProjectedStopping

open Filter Topology

variable {S : Type*} [Fintype S]

-- Weighted Cauchy–Schwarz inequality.
private theorem sq_sum_mul_mul_le {d : S → ℝ} (hd0 : ∀ s, 0 ≤ d s) (a b : S → ℝ) :
    (∑ s, d s * a s * b s) ^ 2 ≤ (∑ s, d s * a s ^ 2) * ∑ s, d s * b s ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => √(d s) * a s)
    (fun s => √(d s) * b s)
  have e1 : ∀ s, √(d s) * a s * (√(d s) * b s) = d s * a s * b s := fun s => by
    rw [show √(d s) * a s * (√(d s) * b s) = (√(d s) * √(d s)) * a s * b s by ring,
      Real.mul_self_sqrt (hd0 s)]
  have e2 : ∀ (s : S) (x : ℝ), (√(d s) * x) ^ 2 = d s * x ^ 2 := fun s x => by
    rw [mul_pow, Real.sq_sqrt (hd0 s)]
  simpa only [e1, e2] using h

-- A substochastic matrix does not increase the weighted norm of a sub-invariant weight.
private theorem sum_mul_sq_sum_le {P : S → S → ℝ} (hP0 : ∀ s y, 0 ≤ P s y)
    (hP1 : ∀ s, ∑ y, P s y ≤ 1) {d : S → ℝ} (hd0 : ∀ s, 0 ≤ d s)
    (hdP : ∀ y, ∑ s, d s * P s y ≤ d y) (f : S → ℝ) :
    ∑ s, d s * (∑ y, P s y * f y) ^ 2 ≤ ∑ s, d s * f s ^ 2 := by
  have hJ : ∀ s, (∑ y, P s y * f y) ^ 2 ≤ ∑ y, P s y * f y ^ 2 := fun s => by
    have h := sq_sum_mul_mul_le (hP0 s) (fun _ => 1) f
    simp only [mul_one, one_pow] at h
    have h0 : 0 ≤ ∑ y, P s y * f y ^ 2 :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hP0 s y) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right (hP1 s) h0]
  calc ∑ s, d s * (∑ y, P s y * f y) ^ 2 ≤ ∑ s, d s * ∑ y, P s y * f y ^ 2 :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hJ s) (hd0 s)
    _ = ∑ y, (∑ s, d s * P s y) * f y ^ 2 := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ y, d y * f y ^ 2 :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hdP y) (sq_nonneg _)

-- The orthogonal projection does not increase the weighted norm of differences.
private theorem sum_mul_proj_sub_sq_le {d : S → ℝ} (hd0 : ∀ s, 0 ≤ d s)
    {Φ : Submodule ℝ (S → ℝ)} {proj : (S → ℝ) → S → ℝ} (hproj : ∀ x, proj x ∈ Φ)
    (horth_proj : ∀ x, ∀ φ ∈ Φ, ∑ s, d s * (x s - proj x s) * φ s = 0) (x y : S → ℝ) :
    ∑ s, d s * (proj x s - proj y s) ^ 2 ≤ ∑ s, d s * (x s - y s) ^ 2 := by
  have hp : proj x - proj y ∈ Φ := Φ.sub_mem (hproj x) (hproj y)
  have h1 := horth_proj x _ hp
  have h2 := horth_proj y _ hp
  have e : ∀ s, d s * (x s - y s) ^ 2 = d s * (proj x s - proj y s) ^ 2 +
      d s * ((x s - proj x s) - (y s - proj y s)) ^ 2 +
      2 * (d s * (x s - proj x s) * (proj x - proj y) s -
        d s * (y s - proj y s) * (proj x - proj y) s) := fun s => by
    simp only [Pi.sub_apply]
    ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, h1, h2]
  have : 0 ≤ ∑ s, d s * ((x s - proj x s) - (y s - proj y s)) ^ 2 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hd0 s) (sq_nonneg _)
  linarith

-- A substochastic average of functions bounded by `c` is bounded by `c`.
private theorem abs_sum_mul_le {P : S → S → ℝ} (hP0 : ∀ s y, 0 ≤ P s y)
    (hP1 : ∀ s, ∑ y, P s y ≤ 1) {f : S → ℝ} {c : ℝ} (hf : ∀ y, |f y| ≤ c) (hc : 0 ≤ c)
    (s : S) : |∑ y, P s y * f y| ≤ c :=
  calc |∑ y, P s y * f y| ≤ ∑ y, |P s y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, P s y * c := Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (hP0 s y)]
        exact mul_le_mul_of_nonneg_left (hf y) (hP0 s y)
    _ = (∑ y, P s y) * c := by rw [Finset.sum_mul]
    _ ≤ c := by nlinarith [hP1 s]

omit [Fintype S] in
-- A map that contracts every coordinate by `γ` has exactly one fixed point.
private theorem existsUnique_fixedPoint [Finite S] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {T : (S → ℝ) → S → ℝ}
    (hT : ∀ V W : S → ℝ, ∀ c : ℝ, (∀ s, |V s - W s| ≤ c) → ∀ s, |T V s - T W s| ≤ γ * c) :
    ∃! V, T V = V := by
  have : Fintype S := Fintype.ofFinite S
  have hc : ContractingWith γ.toNNReal T := by
    refine ⟨Real.toNNReal_lt_one.2 hγ1, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
    rw [Real.coe_toNNReal γ hγ0, dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg)]
    intro s
    rw [Real.dist_eq]
    exact hT V W _ (fun s' => by rw [← Real.dist_eq]; exact dist_le_pi_dist V W s') s
  exact ⟨_, hc.fixedPoint_isFixedPt, fun V hV => hc.fixedPoint_unique hV⟩

/-- **Projected values for optimal stopping.** Let $S$ be a finite set, let $P(s, y) \ge 0$
satisfy $\sum_y P(s, y) \le 1$ for every $s \in S$, and let $r, g : S \to \mathbb{R}$ and
$0 \le \gamma < 1$. Let $d : S \to \mathbb{R}$ satisfy $d(s) \ge 0$ and
$\sum_s d(s) P(s, y) \le d(y)$ for every $y$, and write
$\|u\|^2 = \sum_s d(s) u(s)^2$ and $\langle u, v \rangle = \sum_s d(s) u(s) v(s)$. For
$Q : S \to \mathbb{R}$ let
$$(HQ)(s) = r(s) + \gamma \sum_y P(s, y) \max\big(g(y), Q(y)\big).$$
Let $\Phi$ be a linear subspace of the functions $S \to \mathbb{R}$, and let $\Pi$ map every
function $x$ to a function $\Pi x \in \Phi$ with $\langle x - \Pi x, \varphi \rangle = 0$ for every
$\varphi \in \Phi$. Then:

1. $\|HQ - HQ'\|^2 \le \gamma^2 \|Q - Q'\|^2$ for all $Q, Q'$;
2. if $d(s) > 0$ for every $s$, the map $Q \mapsto \Pi(HQ)$ has exactly one fixed point
   $\widehat Q$, and its iterates from every starting function converge to $\widehat Q$;
3. if $HQ^* = Q^*$ and $\Pi(H \widehat Q) = \widehat Q$, then
   $\|Q^* - \widehat Q\|^2 \le \|Q^* - \Pi Q^*\|^2 / (1 - \gamma^2)$.

Source: J. N. Tsitsiklis and B. Van Roy, *Optimal stopping of Markov processes: Hilbert space
theory, approximation algorithms, and an application to pricing high-dimensional financial
derivatives*, IEEE Transactions on Automatic Control 44(10), 1840–1851, 1999, Lemmas 4 and 5, for
an ergodic Markov chain whose stationary distribution is $d$. Here the rows of $P$ may sum to less
than $1$, $d$ need only satisfy $\sum_s d(s) P(s, y) \le d(y)$, and the convergence of the iterates
is added. -/
theorem projected_stopping_fixedPoint (P : S → S → ℝ) (hP0 : ∀ s y, 0 ≤ P s y)
    (hP1 : ∀ s, ∑ y, P s y ≤ 1) (d : S → ℝ) (hd0 : ∀ s, 0 ≤ d s)
    (hdP : ∀ y, ∑ s, d s * P s y ≤ d y) (r g : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (Φ : Submodule ℝ (S → ℝ)) (proj : (S → ℝ) → S → ℝ) (hproj : ∀ x, proj x ∈ Φ)
    (horth_proj : ∀ x, ∀ φ ∈ Φ, ∑ s, d s * (x s - proj x s) * φ s = 0) :
    let H : (S → ℝ) → S → ℝ := fun Q s => r s + γ * ∑ y, P s y * max (g y) (Q y)
    let N : (S → ℝ) → ℝ := fun u => ∑ s, d s * u s ^ 2
    (∀ Q Q', N (H Q - H Q') ≤ γ ^ 2 * N (Q - Q')) ∧
    ((∀ s, 0 < d s) → ∃ Qh, proj (H Qh) = Qh ∧ (∀ Q, proj (H Q) = Q → Q = Qh) ∧
      ∀ Q₀, Tendsto (fun n => (fun Q => proj (H Q))^[n] Q₀) atTop (𝓝 Qh)) ∧
    ∀ Qs Qh, H Qs = Qs → proj (H Qh) = Qh →
      N (Qs - Qh) ≤ N (Qs - proj Qs) / (1 - γ ^ 2) := by
  intro H N
  have hN : ∀ u, 0 ≤ N u := fun u => Finset.sum_nonneg fun s _ => mul_nonneg (hd0 s) (sq_nonneg _)
  have hγ2 : γ ^ 2 < 1 := by nlinarith
  -- item 1
  have h1 : ∀ Q Q', N (H Q - H Q') ≤ γ ^ 2 * N (Q - Q') := fun Q Q' => by
    have hf : ∀ y, (max (g y) (Q y) - max (g y) (Q' y)) ^ 2 ≤ (Q y - Q' y) ^ 2 := fun y => by
      refine sq_le_sq.2 ?_
      rw [max_comm (g y) (Q y), max_comm (g y) (Q' y)]
      exact abs_max_sub_max_le_abs _ _ _
    calc N (H Q - H Q') =
          γ ^ 2 * ∑ s, d s * (∑ y, P s y * (max (g y) (Q y) - max (g y) (Q' y))) ^ 2 := by
          simp only [N, H, Pi.sub_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
          ring
      _ ≤ γ ^ 2 * ∑ s, d s * (max (g s) (Q s) - max (g s) (Q' s)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_mul_sq_sum_le hP0 hP1 hd0 hdP _) (sq_nonneg γ)
      _ ≤ γ ^ 2 * N (Q - Q') := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hf s) (hd0 s)) (sq_nonneg γ)
  set T : (S → ℝ) → S → ℝ := fun Q => proj (H Q) with hTdef
  have hT : ∀ Q Q', N (T Q - T Q') ≤ γ ^ 2 * N (Q - Q') := fun Q Q' =>
    (sum_mul_proj_sub_sq_le hd0 hproj horth_proj (H Q) (H Q')).trans (h1 Q Q')
  have hiter : ∀ n Q Q', N (T^[n] Q - T^[n] Q') ≤ (γ ^ 2) ^ n * N (Q - Q') := by
    intro n
    induction n with
    | zero => intro Q Q'; simp
    | succ n ih =>
        intro Q Q'
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
        calc N (T (T^[n] Q) - T (T^[n] Q')) ≤ γ ^ 2 * N (T^[n] Q - T^[n] Q') := hT _ _
          _ ≤ γ ^ 2 * ((γ ^ 2) ^ n * N (Q - Q')) :=
              mul_le_mul_of_nonneg_left (ih Q Q') (sq_nonneg γ)
          _ = (γ ^ 2) ^ n * γ ^ 2 * N (Q - Q') := by ring
  refine ⟨h1, fun hd => ?_, fun Qs Qh hs hh => ?_⟩
  · -- item 2: each coordinate is controlled by `N`
    have hcoord : ∀ u s, u s ^ 2 ≤ N u / d s := fun u s => by
      rw [le_div_iff₀ (hd s)]
      have := Finset.single_le_sum (f := fun t => d t * u t ^ 2)
        (fun t _ => mul_nonneg (hd0 t) (sq_nonneg (u t))) (Finset.mem_univ s)
      linarith
    have hsup : ∀ x y : S → ℝ, N (x - y) ≤ (∑ s, d s) * dist x y ^ 2 := fun x y => by
      simp only [N, Finset.sum_mul, Pi.sub_apply]
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hd0 s)
      have h := dist_le_pi_dist x y s
      rw [Real.dist_eq] at h
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    set c := ∑ s, (∑ t, d t) / d s
    have hcs : ∀ s, (∑ t, d t) / d s ≤ c := fun s =>
      Finset.single_le_sum (f := fun s => (∑ t, d t) / d s)
        (fun s _ => div_nonneg (Finset.sum_nonneg fun t _ => hd0 t) (hd s).le) (Finset.mem_univ s)
    have hc0 : 0 ≤ c := Finset.sum_nonneg fun s _ =>
      div_nonneg (Finset.sum_nonneg fun t _ => hd0 t) (hd s).le
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (4 * (c + 1)) by positivity) hγ2
    have hq : (γ ^ 2) ^ n * c ≤ 1 / 4 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (c + 1))).1 hn
      nlinarith [pow_nonneg (sq_nonneg γ) n]
    have hK : ContractingWith (1 / 2 : NNReal) (T^[n]) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have hh : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by simp
      rw [hh, dist_pi_le_iff (by positivity)]
      intro s
      rw [Real.dist_eq]
      have hA : (T^[n] x s - T^[n] y s) ^ 2 ≤ (1 / 2 * dist x y) ^ 2 := by
        have h1 := hcoord (T^[n] x - T^[n] y) s
        have h2 := hiter n x y
        have h3 := hsup x y
        have hD : 0 ≤ dist x y ^ 2 := sq_nonneg _
        have hγn : 0 ≤ (γ ^ 2) ^ n := pow_nonneg (sq_nonneg γ) n
        calc (T^[n] x s - T^[n] y s) ^ 2 ≤ N (T^[n] x - T^[n] y) / d s := h1
          _ ≤ (γ ^ 2) ^ n * ((∑ t, d t) * dist x y ^ 2) / d s :=
              div_le_div_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 hγn)) (hd s).le
          _ = (γ ^ 2) ^ n * ((∑ t, d t) / d s) * dist x y ^ 2 := by
              field_simp [(hd s).ne']
          _ ≤ (γ ^ 2) ^ n * c * dist x y ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcs s) hγn) hD
          _ ≤ 1 / 4 * dist x y ^ 2 := mul_le_mul_of_nonneg_right hq hD
          _ = (1 / 2 * dist x y) ^ 2 := by ring
      exact abs_le_of_sq_le_sq hA (by positivity)
    set Qh := ContractingWith.fixedPoint (T^[n]) hK
    have hfix : T Qh = Qh := hK.isFixedPt_fixedPoint_iterate
    have huniq : ∀ Q, T Q = Q → Q = Qh := fun Q hQ => by
      have h := hT Q Qh
      rw [hQ, hfix] at h
      have h0 : N (Q - Qh) = 0 := le_antisymm (by nlinarith [hN (Q - Qh)]) (hN _)
      funext s
      have h' := hcoord (Q - Qh) s
      rw [h0, zero_div] at h'
      have : (Q - Qh) s = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
        (le_antisymm h' (sq_nonneg _))
      simpa [sub_eq_zero] using this
    refine ⟨Qh, hfix, huniq, fun Q₀ => tendsto_pi_nhds.2 fun s => ?_⟩
    have hb : ∀ k, (T^[k] Q₀ s - Qh s) ^ 2 ≤ (γ ^ 2) ^ k * (N (Q₀ - Qh) / d s) := fun k => by
      have h1 := hcoord (T^[k] Q₀ - T^[k] Qh) s
      have h2 := hiter k Q₀ Qh
      rw [Function.iterate_fixed hfix] at h1 h2
      calc (T^[k] Q₀ s - Qh s) ^ 2 ≤ N (T^[k] Q₀ - Qh) / d s := h1
        _ ≤ (γ ^ 2) ^ k * N (Q₀ - Qh) / d s := div_le_div_of_nonneg_right h2 (hd s).le
        _ = (γ ^ 2) ^ k * (N (Q₀ - Qh) / d s) := by ring
    have hlim : Tendsto (fun k => (γ ^ 2) ^ k * (N (Q₀ - Qh) / d s)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg γ) hγ2).mul_const
        (N (Q₀ - Qh) / d s)
    have hsq : Tendsto (fun k => (T^[k] Q₀ s - Qh s) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun k => sq_nonneg _) hb hlim
    have habs : Tendsto (fun k => |T^[k] Q₀ s - Qh s|) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt
    have h0 : Tendsto (fun k => T^[k] Q₀ s - Qh s) atTop (𝓝 0) :=
      (tendsto_zero_iff_abs_tendsto_zero _).2 habs
    simpa using h0.add_const (Qh s)
  · -- item 3
    have hγ2' : 0 < 1 - γ ^ 2 := by linarith
    have hp : proj Qs - Qh ∈ Φ := Φ.sub_mem (hproj Qs) (hh ▸ hproj (H Qh))
    have horth := horth_proj Qs _ hp
    have hpy : N (Qs - Qh) = N (Qs - proj Qs) + N (proj Qs - Qh) := by
      have e : ∀ s, d s * (Qs s - Qh s) ^ 2 = d s * (Qs s - proj Qs s) ^ 2 +
          d s * (proj Qs s - Qh s) ^ 2 + 2 * (d s * (Qs s - proj Qs s) * (proj Qs - Qh) s) :=
        fun s => by simp only [Pi.sub_apply]; ring
      simp only [N, Pi.sub_apply]
      rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, horth, mul_zero, add_zero]
    have hc : N (proj Qs - Qh) ≤ γ ^ 2 * N (Qs - Qh) := by
      have h := hT Qs Qh
      simp only [hTdef] at h
      rwa [hs, hh] at h
    rw [le_div_iff₀ hγ2']
    nlinarith

/-- **The value of a stopping rule built from approximate continuation values.** Let $S$ be a
finite set, let $P(s, y) \ge 0$ satisfy $\sum_y P(s, y) \le 1$ for every $s \in S$, and let
$r, g : S \to \mathbb{R}$ and $0 \le \gamma < 1$. A chain moves from $s$ to $y$ with probability
$P(s, y)$; continuing in $s$ earns $r(s)$, stopping in $s$ earns $g(s)$, and rewards are
discounted by $\gamma$. Let $(HQ)(s) = r(s) + \gamma \sum_y P(s, y) \max(g(y), Q(y))$ for
$Q : S \to \mathbb{R}$, and for a function $\widehat Q : S \to \mathbb{R}$ let
$(G V)(s) = g(s)$ if $\widehat Q(s) \le g(s)$ and
$(G V)(s) = r(s) + \gamma \sum_y P(s, y) V(y)$ otherwise. Then $H$ has exactly one fixed point
$Q^*$, the value of continuing, so that $V^* = \max(g, Q^*)$ is the optimal value of stopping;
and $G$ has exactly one fixed point $\widehat V$, the value of the rule that stops at the first
state where $g \ge \widehat Q$. Moreover $\widehat V(s) \le V^*(s)$ for every $s$, and if
$d : S \to \mathbb{R}$ satisfies $d(s) \ge 0$ and $\sum_s d(s) P(s, y) \le d(y)$ for every $y$,
then
$$\sum_s d(s) \big(V^*(s) - \widehat V(s)\big)^2 \le
  \frac{1}{(1 - \gamma)^2} \sum_s d(s) \big(Q^*(s) - \widehat Q(s)\big)^2.$$

Source: derived here. Background: J. N. Tsitsiklis and B. Van Roy, *Optimal stopping of Markov
processes: Hilbert space theory, approximation algorithms, and an application to pricing
high-dimensional financial derivatives*, IEEE Transactions on Automatic Control 44(10),
1840–1851, 1999, whose Lemma 7 bounds the expected loss
$\sum_s d(s) (V^*(s) - \widehat V(s))$ for an ergodic chain with stationary distribution $d$,
when $\widehat Q$ is the fixed point of $H$ followed by a $d$-orthogonal projection onto a
subspace. -/
theorem stopping_rule_value_le (P : S → S → ℝ) (hP0 : ∀ s y, 0 ≤ P s y)
    (hP1 : ∀ s, ∑ y, P s y ≤ 1) (r g : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (Qh : S → ℝ) :
    let H : (S → ℝ) → S → ℝ := fun Q s => r s + γ * ∑ y, P s y * max (g y) (Q y)
    let G : (S → ℝ) → S → ℝ := fun V s =>
      if Qh s ≤ g s then g s else r s + γ * ∑ y, P s y * V y
    (∃! Qs, H Qs = Qs) ∧ (∃! Vh, G Vh = Vh) ∧
    ∀ Qs Vh, H Qs = Qs → G Vh = Vh → (∀ s, Vh s ≤ max (g s) (Qs s)) ∧
      ∀ d : S → ℝ, (∀ s, 0 ≤ d s) → (∀ y, ∑ s, d s * P s y ≤ d y) →
        ∑ s, d s * (max (g s) (Qs s) - Vh s) ^ 2 ≤
          (∑ s, d s * (Qs s - Qh s) ^ 2) / (1 - γ) ^ 2 := by
  intro H G
  have h1γ : 0 < 1 - γ := by linarith
  refine ⟨existsUnique_fixedPoint hγ0 hγ1 fun V W c h s => ?_,
    existsUnique_fixedPoint hγ0 hγ1 fun V W c h s => ?_, fun Qs Vh hs hv => ?_⟩
  · have hc : 0 ≤ c := (abs_nonneg _).trans (h s)
    have e : H V s - H W s = γ * ∑ y, P s y * (max (g y) (V y) - max (g y) (W y)) := by
      simp only [H, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e, abs_mul, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left (abs_sum_mul_le hP0 hP1 (fun y => ?_) hc s) hγ0
    rw [max_comm (g y) (V y), max_comm (g y) (W y)]
    exact (abs_max_sub_max_le_abs _ _ _).trans (h y)
  · have hc : 0 ≤ c := (abs_nonneg _).trans (h s)
    by_cases hq : Qh s ≤ g s
    · simp only [G, hq, ↓reduceIte, sub_self, abs_zero]
      exact mul_nonneg hγ0 hc
    · have e : G V s - G W s = γ * ∑ y, P s y * (V y - W y) := by
        simp only [G, hq, ↓reduceIte, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [e, abs_mul, abs_of_nonneg hγ0]
      exact mul_le_mul_of_nonneg_left (abs_sum_mul_le hP0 hP1 h hc s) hγ0
  -- the comparison
  set Vs : S → ℝ := fun s => max (g s) (Qs s)
  set δ : S → ℝ := fun s => Vs s - Vh s
  have hQs : ∀ s, Qs s = r s + γ * ∑ y, P s y * Vs y := fun s => (congrFun hs s).symm
  have hVh : ∀ s, Vh s = if Qh s ≤ g s then g s else r s + γ * ∑ y, P s y * Vh y :=
    fun s => (congrFun hv s).symm
  have hsum : ∀ s, ∑ y, P s y * δ y = ∑ y, P s y * Vs y - ∑ y, P s y * Vh y := fun s => by
    simp only [δ, mul_sub, Finset.sum_sub_distrib]
  have hD : ∀ s, Qh s ≤ g s → δ s = Vs s - g s := fun s h => by
    simp only [δ]
    rw [hVh s]
    simp only [h, ↓reduceIte]
  have hC : ∀ s, ¬ Qh s ≤ g s → δ s = (Vs s - Qs s) + γ * ∑ y, P s y * δ y := fun s h => by
    have e : δ s = Vs s - (r s + γ * ∑ y, P s y * Vh y) := by
      simp only [δ]
      rw [hVh s]
      simp only [h, ↓reduceIte]
    rw [e, hsum s]
    linear_combination (hQs s)
  have hδ0 : ∀ s, 0 ≤ δ s := by
    rcases isEmpty_or_nonempty S with hS | hS
    · exact fun s => isEmptyElim s
    obtain ⟨s₀, -, hmin⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
    suffices hm : 0 ≤ δ s₀ from fun s => hm.trans (hmin s (Finset.mem_univ s))
    by_contra hneg
    rw [not_le] at hneg
    by_cases h : Qh s₀ ≤ g s₀
    · rw [hD s₀ h] at hneg
      linarith [le_max_left (g s₀) (Qs s₀)]
    · have e := hC s₀ h
      have hP := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hmin y (Finset.mem_univ y)) (hP0 s₀ y)
      rw [← Finset.sum_mul] at hP
      have hmx : 0 ≤ Vs s₀ - Qs s₀ := sub_nonneg.2 (le_max_right _ _)
      have hPs : δ s₀ ≤ (∑ y, P s₀ y) * δ s₀ := by nlinarith [hP1 s₀]
      have := mul_le_mul_of_nonneg_left (hPs.trans hP) hγ0
      nlinarith
  set ℓ : S → ℝ := fun s => |Qs s - Qh s|
  set u : S → ℝ := fun s => if Qh s ≤ g s then 0 else ∑ y, P s y * δ y
  have hP0δ : ∀ s, 0 ≤ ∑ y, P s y * δ y := fun s =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hP0 s y) (hδ0 y)
  have hu0 : ∀ s, 0 ≤ u s := fun s => by
    by_cases h : Qh s ≤ g s
    · simp [u, h]
    · simpa [u, h] using hP0δ s
  have hδle : ∀ s, δ s ≤ ℓ s + γ * u s := fun s => by
    by_cases h : Qh s ≤ g s
    · rw [hD s h]
      simp only [u, h, ↓reduceIte, mul_zero, add_zero, ℓ, Vs]
      rcases le_total (g s) (Qs s) with h' | h'
      · rw [max_eq_right h']
        linarith [le_abs_self (Qs s - Qh s)]
      · rw [max_eq_left h', sub_self]
        exact abs_nonneg _
    · rw [hC s h]
      simp only [u, h, ↓reduceIte, ℓ, Vs]
      rw [not_le] at h
      rcases le_total (g s) (Qs s) with h' | h'
      · rw [max_eq_right h', sub_self]
        linarith [abs_nonneg (Qs s - Qh s)]
      · rw [max_eq_left h']
        linarith [neg_abs_le (Qs s - Qh s)]
  refine ⟨fun s => sub_nonneg.1 (hδ0 s), fun d hd0 hdP => ?_⟩
  set N : (S → ℝ) → ℝ := fun f => ∑ s, d s * f s ^ 2
  have hN : ∀ f, 0 ≤ N f := fun f => Finset.sum_nonneg fun s _ => mul_nonneg (hd0 s) (sq_nonneg _)
  have hNu : N u ≤ N δ := by
    calc N u ≤ ∑ s, d s * (∑ y, P s y * δ y) ^ 2 :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by
            by_cases h : Qh s ≤ g s
            · simp [u, h, sq_nonneg]
            · simp [u, h]) (hd0 s)
      _ ≤ N δ := sum_mul_sq_sum_le hP0 hP1 hd0 hdP δ
  set I := ∑ s, d s * ℓ s * u s
  have hI0 : 0 ≤ I := Finset.sum_nonneg fun s _ =>
    mul_nonneg (mul_nonneg (hd0 s) (abs_nonneg _)) (hu0 s)
  have hexp : N δ ≤ N ℓ + 2 * γ * I + γ ^ 2 * N u := by
    have e : ∀ s, d s * (ℓ s + γ * u s) ^ 2 =
        d s * ℓ s ^ 2 + 2 * γ * (d s * ℓ s * u s) + γ ^ 2 * (d s * u s ^ 2) := fun s => by ring
    calc N δ ≤ ∑ s, d s * (ℓ s + γ * u s) ^ 2 := Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hδ0 s) (hδle s) 2) (hd0 s)
      _ = N ℓ + 2 * γ * I + γ ^ 2 * N u := by
          rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hCS : I ^ 2 ≤ N ℓ * N u := sq_sum_mul_mul_le hd0 ℓ u
  set a := √(N ℓ)
  set b := √(N δ)
  set c := √(N u)
  have ha : a ^ 2 = N ℓ := Real.sq_sqrt (hN ℓ)
  have hb : b ^ 2 = N δ := Real.sq_sqrt (hN δ)
  have hc : c ^ 2 = N u := Real.sq_sqrt (hN u)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcb : c ≤ b := Real.sqrt_le_sqrt hNu
  have hIac : I ≤ a * c := by
    refine (le_abs_self I).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg ha0 hc0))
    rw [mul_pow, ha, hc]
    exact hCS
  have key : b ^ 2 ≤ (a + γ * b) ^ 2 := by
    rw [hb]
    have h2 : 2 * γ * I ≤ 2 * γ * (a * b) := by
      have := mul_le_mul_of_nonneg_left (hIac.trans (mul_le_mul_of_nonneg_left hcb ha0)) hγ0
      linarith
    have h3 : γ ^ 2 * N u ≤ γ ^ 2 * b ^ 2 := by
      rw [← hc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hcb 2) (sq_nonneg γ)
    nlinarith
  have hb' : b ≤ a + γ * b := abs_le_of_sq_le_sq key (by positivity) |>.trans' (le_abs_self b)
  have hfin : ((1 - γ) * b) ^ 2 ≤ a ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h1γ.le hb0) (by linarith) 2
  have hℓ : N ℓ = ∑ s, d s * (Qs s - Qh s) ^ 2 := by simp only [N, ℓ, sq_abs]
  change N δ ≤ _
  rw [← hℓ, le_div_iff₀ (by positivity), ← hb, ← ha]
  nlinarith

end ProbabilityTheory.ProjectedStopping
