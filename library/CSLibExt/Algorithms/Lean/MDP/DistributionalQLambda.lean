/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Off-policy distributional Q(λ)

In a finite Markov decision process with discount `γ`, the return laws of a target policy `π` are
evaluated from data of a behaviour policy `μ`, with traces `λ^t` and no importance weights. A law
on `ℝ`, or a signed measure of mass `1`, is represented by its distribution function, and
families `F(x, a)` with `F(x, a) - H ∈ L^p(ℝ)` are compared in the largest `L^p` distance `d_p`,
where `H` is the distribution function of the point mass at `0`. The operator `A_λ` maps `F` to
the solution `U` of `U = T_π F + λ T_μ (U - F)`, where
`(T_w F)(x, a)(z) = ∑ y, P(x, a, y) ∑ b, w(y, b) F(y, b)((z - r(x, a))/γ)`.

* `heaviside`, `bellmanCDF`, `MemFamily`, `QLambda`: `H`, `T_w`, the families, and the relation
  `U = A_λ F` (helpers).
* `distributional_q_lambda_spec`: `A_λ F` exists and is unique up to null sets; `A_λ` is Lipschitz
  for `d_p` with constant `γ^{1/p} κ/(1 - λ γ^{1/p})`, where `κ = max_y ∑ b, |π(b | y) - λ μ(b |
  y)|`, which is at most `1 - λ + λ ε` when `∑ b, |π(b | y) - μ(b | y)| ≤ ε` at every state; a
  family with `F = T_π F` almost everywhere is its only fixed point up to null sets, and the limit
  of the iterates when the constant is below `1`; and, for `λ < 1`, this constant is never larger
  than the constant of the source.
* `distributional_q_lambda_optimal`: for `p = 1`, the constant is attained in a process with one
  state.

## References

* [Y. Tang, M. Rowland, R. Munos, B. Ávila Pires and W. Dabney, *Off-Policy Distributional
  Q(λ): Distributional RL without Importance Sampling*, arXiv:2402.05766, version of 8 February 2024
  (read: Sections 2 to 4 and their proofs in the appendix)][tang2024offpolicy].
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.DistributionalQLambda

open MeasureTheory Finset
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (StochasticPolicy)
open scoped ENNReal

variable {S A : Type*} [Fintype S] [Fintype A]

/-- **Distribution function of the point mass at zero.** For a real number $z$, $H(z) = 1$ if $z \ge
0$ and $H(z) = 0$ if $z < 0$.

Source: introduced here as notation. -/
noncomputable def heaviside (z : ℝ) : ℝ := if 0 ≤ z then 1 else 0

/-- **Distributional Bellman operator on distribution functions, with given weights.** Let $X$ and
$A$ be finite sets of states and actions, with real rewards $r(x, a)$ and transition weights $P(x,
a, y)$, and let $\gamma$ be a real number. For real weights $w(y, b)$ and a family $F$ of real
functions $F(x, a)$ on $\mathbb{R}$, $$(T_w F)(x, a)(z) = \sum_y P(x, a, y) \sum_b w(y, b)\, F(y,
b)\Bigl(\frac{z - r(x, a)}{\gamma}\Bigr),$$ where the quotient is read as $0$ when $\gamma = 0$. For
a policy $w = \pi$ and $\gamma > 0$, this is the distributional Bellman operator of $\pi$ written on
distribution functions.

Source: the distributional Bellman operator on distribution functions, as in [Y. Tang, M. Rowland,
R. Munos, B. Ávila Pires and W. Dabney, *Off-Policy Distributional Q(λ): Distributional RL without
Importance Sampling*, arXiv:2402.05766, version of 8 February 2024 (read: Sections 2 to 4 and their
proofs in the appendix)][tang2024offpolicy]; here with any weights $w$. -/
noncomputable def bellmanCDF (M : MDP S A ℝ) (γ : ℝ) (w : S → A → ℝ) (F : S → A → ℝ → ℝ) :
    S → A → ℝ → ℝ :=
  fun x a z => ∑ y, M.prob x a y * ∑ b, w y b * F y b ((z - M.reward x a) / γ)

/-- **Families of functions at finite $L^p$ distance from the point mass at zero.** Let $X$ and $A$
be finite sets and $p \in [0, \infty]$. A family $F$ of real functions $F(x, a)$ on $\mathbb{R}$ is
in the class when $F(x, a) - H \in L^p(\mathbb{R})$, for the Lebesgue measure, for every pair $(x,
a)$, where $H$ is the distribution function of the point mass at $0$.

Source: introduced here. -/
def MemFamily (p : ℝ≥0∞) (F : S → A → ℝ → ℝ) : Prop :=
  ∀ x a, MemLp (fun z => F x a z - heaviside z) p volume

/-- **Off-policy distributional Q($\lambda$) as a linear equation.** Let $X$ and $A$ be finite sets
of states and actions, with real rewards $r(x, a)$ and transition weights $P(x, a, y)$, and let
$\gamma$ be a real number. Let $\lambda$ be a real number, $\pi$ and $\mu$ stationary stochastic
policies, and $T_w$ the distributional Bellman operator on distribution functions with the weights
$w$. A family $U$ of real functions on $\mathbb{R}$ is a value of the operator $A_\lambda$ at the
family $F$ when $U(x, a) = T_\pi F(x, a) + \lambda\, T_\mu(U - F)(x, a)$ almost everywhere on
$\mathbb{R}$, for every pair $(x, a)$.

Source: adapted from the off-policy distributional Q($\lambda$) operator of [Y. Tang, M. Rowland, R.
Munos, B. Ávila Pires and W. Dabney, *Off-Policy Distributional Q(λ): Distributional RL without
Importance Sampling*, arXiv:2402.05766, version of 8 February 2024 (read: Sections 2 to 4 and their
proofs in the appendix)][tang2024offpolicy], given there as the series $F + \sum_{t \ge 0} (\lambda
T_\mu)^t (T_\pi F - F)$; here as the solution of the linear equation, which also makes sense for
$\lambda = 1$. -/
def QLambda (M : MDP S A ℝ) (γ lam : ℝ) (π μ : StochasticPolicy S A) (F U : S → A → ℝ → ℝ) :
    Prop :=
  ∀ x a, U x a =ᵐ[volume] fun z =>
    bellmanCDF M γ π.prob F x a z + lam * bellmanCDF M γ μ.prob (U - F) x a z

/-! ### Affine changes of variable -/

omit [Fintype S] [Fintype A] in
-- `z ↦ (z - r)/γ` maps Lebesgue measure to `γ` times Lebesgue measure.
private lemma map_affine (r : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Measure.map (fun z : ℝ => (z - r) / γ) volume = ENNReal.ofReal γ • volume := by
  have h : (fun z : ℝ => (z - r) / γ) = (fun z => γ⁻¹ * z) ∘ (fun z => z + -r) := by
    funext z
    simp [sub_eq_add_neg, div_eq_inv_mul]
  rw [h, ← Measure.map_map (measurable_const_mul _) (measurable_add_const _),
    map_add_right_eq_self, Real.map_volume_mul_left (inv_ne_zero hγ.ne'), inv_inv,
    abs_of_pos hγ]

omit [Fintype S] [Fintype A] in
private lemma qmp_affine (r : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    QuasiMeasurePreserving (fun z : ℝ => (z - r) / γ) volume volume :=
  ⟨by fun_prop, by rw [map_affine r hγ]; exact Measure.smul_absolutelyContinuous⟩

omit [Fintype S] [Fintype A] in
-- `‖f((· - r)/γ)‖_p = γ^{1/p} ‖f‖_p`.
private lemma eLpNorm_comp_affine {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) (p : ℝ≥0∞)
    (r : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    eLpNorm (fun z => f ((z - r) / γ)) p volume =
      ENNReal.ofReal γ ^ (1 / p).toReal * eLpNorm f p volume := by
  have hm : AEMeasurable (fun z : ℝ => (z - r) / γ) volume := by fun_prop
  have hg : AEStronglyMeasurable f (Measure.map (fun z : ℝ => (z - r) / γ) volume) := by
    rw [map_affine r hγ]
    exact hf.smul_measure _
  have h := eLpNorm_map_measure (p := p) hg hm
  rw [map_affine r hγ, eLpNorm_smul_measure_of_ne_zero (by simp [hγ])] at h
  rw [← smul_eq_mul, h]
  rfl

omit [Fintype S] [Fintype A] in
private lemma memLp_comp_affine {f : ℝ → ℝ} {p : ℝ≥0∞} (hf : MemLp f p volume) (r : ℝ) {γ : ℝ}
    (hγ : 0 < γ) : MemLp (fun z => f ((z - r) / γ)) p volume := by
  rw [memLp_iff, eLpNorm_comp_affine hf.aestronglyMeasurable p r hγ]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
    ENNReal.ofReal_ne_top) hf

/-! ### The operators `T_w` -/

variable {M : MDP S A ℝ}

-- `T_w` maps families in `L^p` to families in `L^p`.
private lemma memLp_bellmanCDF {γ : ℝ} (hγ : 0 < γ) {p : ℝ≥0∞} (w : S → A → ℝ)
    {D : S → A → ℝ → ℝ} (hD : ∀ y b, MemLp (D y b) p volume) (x : S) (a : A) :
    MemLp (bellmanCDF M γ w D x a) p volume :=
  memLp_finsetSum _ fun y _ => (memLp_finsetSum _ fun b _ =>
    (memLp_comp_affine (hD y b) _ hγ).const_mul (w y b)).const_mul (M.prob x a y)

-- `‖T_w D(x, a)‖_p ≤ γ^{1/p} k m` when `∑ b, |w(y, b)| ≤ k` and `‖D(y, b)‖_p ≤ m` everywhere.
private lemma eLpNorm_bellmanCDF_le (hM : M.Stochastic) {γ : ℝ} (hγ : 0 < γ) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (w : S → A → ℝ) {k : ℝ} (hk : ∀ y, ∑ b, |w y b| ≤ k) {D : S → A → ℝ → ℝ}
    (hD : ∀ y b, AEStronglyMeasurable (D y b) volume) {m : ℝ≥0∞}
    (hm : ∀ y b, eLpNorm (D y b) p volume ≤ m) (x : S) (a : A) :
    eLpNorm (bellmanCDF M γ w D x a) p volume ≤
      ENNReal.ofReal γ ^ (1 / p).toReal * ENNReal.ofReal k * m := by
  set c := ENNReal.ofReal γ ^ (1 / p).toReal with hc
  have hfun : bellmanCDF M γ w D x a =
      ∑ y, ∑ b, (M.prob x a y * w y b) • fun z => D y b ((z - M.reward x a) / γ) := by
    funext z
    simp only [bellmanCDF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => by ring
  have hw : ∑ y, ∑ b, ‖M.prob x a y * w y b‖ₑ ≤ ENNReal.ofReal k := by
    have h1 : ∀ y b, ‖M.prob x a y * w y b‖ₑ = ENNReal.ofReal (M.prob x a y * |w y b|) :=
      fun y b => by rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hM.1 x a y)]
    simp only [h1]
    rw [Finset.sum_congr rfl fun y _ => (ENNReal.ofReal_sum_of_nonneg fun b _ =>
      mul_nonneg (hM.1 x a y) (abs_nonneg _)).symm, ← ENNReal.ofReal_sum_of_nonneg fun y _ =>
        Finset.sum_nonneg fun b _ => mul_nonneg (hM.1 x a y) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ y, ∑ b, M.prob x a y * |w y b| = ∑ y, M.prob x a y * ∑ b, |w y b| := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ y, M.prob x a y * k :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hk y) (hM.1 x a y)
      _ = k := by rw [← Finset.sum_mul, hM.2, one_mul]
  rw [hfun]
  calc eLpNorm (∑ y, ∑ b, (M.prob x a y * w y b) • fun z => D y b ((z - M.reward x a) / γ))
          p volume
      ≤ ∑ y, eLpNorm (∑ b, (M.prob x a y * w y b) • fun z => D y b ((z - M.reward x a) / γ))
          p volume := eLpNorm_sum_le hp1
    _ ≤ ∑ y, ∑ b, eLpNorm ((M.prob x a y * w y b) • fun z => D y b ((z - M.reward x a) / γ))
          p volume := Finset.sum_le_sum fun y _ => eLpNorm_sum_le hp1
    _ = ∑ y, ∑ b, ‖M.prob x a y * w y b‖ₑ * (c * eLpNorm (D y b) p volume) := by
        simp only [eLpNorm_const_smul, eLpNorm_comp_affine (hD _ _) p _ hγ, hc]
    _ ≤ ∑ y, ∑ b, ‖M.prob x a y * w y b‖ₑ * (c * m) := by
        gcongr with y _ b _
        exact hm y b
    _ = (∑ y, ∑ b, ‖M.prob x a y * w y b‖ₑ) * (c * m) := by simp only [Finset.sum_mul]
    _ ≤ ENNReal.ofReal k * (c * m) := by gcongr
    _ = c * ENNReal.ofReal k * m := by ring

-- The difference of two solutions solves `D = T_{π - λ μ}(F - G) + λ T_μ D`.
private lemma qLambda_sub {γ lam : ℝ} {π μ : StochasticPolicy S A} {F G U V : S → A → ℝ → ℝ}
    (hU : QLambda M γ lam π μ F U) (hV : QLambda M γ lam π μ G V) (x : S) (a : A) :
    (fun z => U x a z - V x a z) =ᵐ[volume] fun z =>
      bellmanCDF M γ (fun y b => π.prob y b - lam * μ.prob y b) (F - G) x a z +
        lam * bellmanCDF M γ μ.prob (U - V) x a z := by
  filter_upwards [hU x a, hV x a] with z h1 h2
  rw [h1, h2]
  simp only [bellmanCDF, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => by ring

omit [Fintype S] [Fintype A] in
-- `γ^{1/p}` as a real number lies in `(0, 1)`.
private lemma rpow_mem {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) :
    ENNReal.ofReal γ ^ (1 / p).toReal = ENNReal.ofReal (γ ^ (1 / p.toReal)) ∧
      0 < γ ^ (1 / p.toReal) ∧ γ ^ (1 / p.toReal) < 1 := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  refine ⟨?_, Real.rpow_pos_of_pos hγ0 _, Real.rpow_lt_one hγ0.le hγ1 (by positivity)⟩
  rw [ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.ofReal_rpow_of_nonneg hγ0.le (by positivity)]

omit [Fintype S] [Fintype A] in
-- The difference of two members of a family space is in `L^p`.
private lemma memLp_sub {p : ℝ≥0∞} {X Y : S → A → ℝ → ℝ} (hX : MemFamily p X)
    (hY : MemFamily p Y) (y : S) (b : A) : MemLp (fun z => X y b z - Y y b z) p volume := by
  have e : (fun z => X y b z - Y y b z) =
      (fun z => X y b z - heaviside z) - fun z => Y y b z - heaviside z := by
    funext z
    simp only [Pi.sub_apply]
    ring
  rw [e]
  exact (hX y b).sub (hY y b)

-- The Lipschitz bound: `d_p(U, V) ≤ γ^{1/p} k/(1 - λ γ^{1/p}) d_p(F, G)`.
private lemma qLambda_lipschitz (hM : M.Stochastic) {γ lam : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {π μ : StochasticPolicy S A} {F G U V : S → A → ℝ → ℝ} (hF : MemFamily p F)
    (hG : MemFamily p G) (hUm : MemFamily p U) (hVm : MemFamily p V)
    (hU : QLambda M γ lam π μ F U) (hV : QLambda M γ lam π μ G V) {k d : ℝ}
    (hk : ∀ y, ∑ b, |π.prob y b - lam * μ.prob y b| ≤ k)
    (hd : ∀ x a, eLpNorm (fun z => F x a z - G x a z) p volume ≤ ENNReal.ofReal d)
    (x : S) (a : A) :
    eLpNorm (fun z => U x a z - V x a z) p volume ≤
      ENNReal.ofReal (γ ^ (1 / p.toReal) * k / (1 - lam * γ ^ (1 / p.toReal)) * d) := by
  obtain ⟨hcE, hc0, hc1⟩ := rpow_mem hγ0 hγ1 hp1 hp
  set c := γ ^ (1 / p.toReal) with hc
  have hUV := memLp_sub hUm hVm
  have hFG := memLp_sub hF hG
  have hk0 : 0 ≤ k := (Finset.sum_nonneg fun b _ => abs_nonneg _).trans (hk x)
  have hlc : lam * c < 1 := by nlinarith
  set d' := max d 0 with hd'def
  have hd' : ∀ y b, eLpNorm (fun z => F y b z - G y b z) p volume ≤ ENNReal.ofReal d' :=
    fun y b => (hd y b).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have : Nonempty (S × A) := ⟨(x, a)⟩
  obtain ⟨⟨x0, a0⟩, hmax⟩ := Finite.exists_max fun q : S × A =>
    (eLpNorm (fun z => U q.1 q.2 z - V q.1 q.2 z) p volume).toReal
  set N := (eLpNorm (fun z => U x0 a0 z - V x0 a0 z) p volume).toReal with hNdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hfin : ∀ y b, eLpNorm (fun z => U y b z - V y b z) p volume =
      ENNReal.ofReal (eLpNorm (fun z => U y b z - V y b z) p volume).toReal :=
    fun y b => (ENNReal.ofReal_toReal (hUV y b).ne).symm
  have hN : ∀ y b, eLpNorm (fun z => U y b z - V y b z) p volume ≤ ENNReal.ofReal N :=
    fun y b => by
      rw [hfin]
      exact ENNReal.ofReal_le_ofReal (hmax (y, b))
  have hμ1 : ∀ y, ∑ b, |μ.prob y b| ≤ 1 := fun y => by
    simp only [abs_of_nonneg (μ.prob_nonneg y _), μ.sum_prob, le_refl]
  have hbound : ∀ y b, eLpNorm (fun z => U y b z - V y b z) p volume ≤
      ENNReal.ofReal (c * k * d' + lam * (c * 1 * N)) := fun y b => by
    rw [eLpNorm_congr_ae (qLambda_sub hU hV y b)]
    have h1 := eLpNorm_bellmanCDF_le hM hγ0 hp1 (fun y b => π.prob y b - lam * μ.prob y b) hk
      (D := F - G) (fun y b => (hFG y b).aestronglyMeasurable) hd' y b
    have h2 := eLpNorm_bellmanCDF_le hM hγ0 hp1 μ.prob hμ1
      (D := U - V) (fun y b => (hUV y b).aestronglyMeasurable) hN y b
    have h3 : eLpNorm (fun z => lam * bellmanCDF M γ μ.prob (U - V) y b z) p volume =
        ENNReal.ofReal lam * eLpNorm (bellmanCDF M γ μ.prob (U - V) y b) p volume := by
      rw [show (fun z => lam * bellmanCDF M γ μ.prob (U - V) y b z) =
        lam • bellmanCDF M γ μ.prob (U - V) y b from rfl, eLpNorm_const_smul,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg hl0]
    calc _ ≤ eLpNorm (bellmanCDF M γ (fun y b => π.prob y b - lam * μ.prob y b) (F - G) y b)
            p volume + eLpNorm (fun z => lam * bellmanCDF M γ μ.prob (U - V) y b z) p volume :=
          eLpNorm_add_le
            (f := bellmanCDF M γ (fun y b => π.prob y b - lam * μ.prob y b) (F - G) y b)
            (g := fun z => lam * bellmanCDF M γ μ.prob (U - V) y b z) hp1
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal k * ENNReal.ofReal d' +
            ENNReal.ofReal lam * (ENNReal.ofReal c * ENNReal.ofReal 1 * ENNReal.ofReal N) := by
          rw [h3, ← hcE]
          gcongr
      _ = ENNReal.ofReal (c * k * d' + lam * (c * 1 * N)) := by
          rw [← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul (mul_nonneg hc0.le hk0),
            ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hl0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hNle : N ≤ c * k * d' / (1 - lam * c) := by
    have h := hbound x0 a0
    rw [hfin, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  refine (hN x a).trans ?_
  rcases le_or_gt 0 d with hd0 | hd0
  · refine ENNReal.ofReal_le_ofReal (hNle.trans_eq ?_)
    rw [hd'def, max_eq_left hd0]
    ring
  · have : N ≤ 0 := by
      rw [hd'def, max_eq_right hd0.le, mul_zero, zero_div] at hNle
      exact hNle
    rw [ENNReal.ofReal_of_nonpos this]
    exact zero_le

omit [Fintype S] [Fintype A] in
-- `H((· - r)/γ) - H` is `∓` the indicator of an interval, so it is in `L^p`.
private lemma memLp_heaviside_shift (r : ℝ) {γ : ℝ} (hγ : 0 < γ) (p : ℝ≥0∞) :
    MemLp (fun z => heaviside ((z - r) / γ) - heaviside z) p volume := by
  have hiff : ∀ z, 0 ≤ (z - r) / γ ↔ r ≤ z := fun z => by
    rw [le_div_iff₀ hγ, zero_mul, sub_nonneg]
  rcases le_or_gt 0 r with hr | hr
  · have e : (fun z => heaviside ((z - r) / γ) - heaviside z) =
        -(Set.Ico 0 r).indicator fun _ => (1 : ℝ) := by
      funext z
      simp only [heaviside, hiff, Pi.neg_apply, Set.indicator_apply, Set.mem_Ico]
      by_cases h0 : 0 ≤ z
      · by_cases h1 : r ≤ z
        · simp [h0, h1, not_lt.2 h1]
        · simp [h0, h1, not_le.1 h1]
      · have h1 : ¬ r ≤ z := fun h => h0 (hr.trans h)
        simp [h0, h1]
    rw [e]
    exact (memLp_indicator_const p measurableSet_Ico.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_Ico_lt_top.ne)).neg
  · have e : (fun z => heaviside ((z - r) / γ) - heaviside z) =
        (Set.Ico r 0).indicator fun _ => (1 : ℝ) := by
      funext z
      simp only [heaviside, hiff, Set.indicator_apply, Set.mem_Ico]
      by_cases h1 : r ≤ z
      · by_cases h0 : 0 ≤ z
        · simp [h0, h1]
        · simp [h0, h1, not_le.1 h0]
      · have h0 : ¬ 0 ≤ z := fun h => h1 (hr.le.trans h)
        simp [h0, h1]
    rw [e]
    exact memLp_indicator_const p measurableSet_Ico.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_Ico_lt_top.ne)

-- `T_π F - F` is in `L^p` at every pair.
private lemma memLp_bellmanCDF_sub (hM : M.Stochastic) {γ : ℝ} (hγ : 0 < γ) {p : ℝ≥0∞}
    (π : StochasticPolicy S A) {F : S → A → ℝ → ℝ} (hF : MemFamily p F) (x : S) (a : A) :
    MemLp (fun z => bellmanCDF M γ π.prob F x a z - F x a z) p volume := by
  have e : (fun z => bellmanCDF M γ π.prob F x a z - F x a z) = fun z =>
      (bellmanCDF M γ π.prob (fun y b z => F y b z - heaviside z) x a z +
        (heaviside ((z - M.reward x a) / γ) - heaviside z)) - (F x a z - heaviside z) := by
    funext z
    simp only [bellmanCDF, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, π.sum_prob,
      one_mul, hM.2]
    ring
  rw [e]
  exact ((memLp_bellmanCDF hγ _ hF x a).add (memLp_heaviside_shift _ hγ p)).sub (hF x a)

-- Existence of `A_λ F`, by Banach's fixed point theorem on families of classes in `L^p`.
private lemma exists_qLambda (hM : M.Stochastic) {γ lam : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (π μ : StochasticPolicy S A) {F : S → A → ℝ → ℝ} (hF : MemFamily p F) :
    ∃ U, MemFamily p U ∧ QLambda M γ lam π μ F U := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  obtain ⟨hcE, hc0, hc1⟩ := rpow_mem hγ0 hγ1 hp1 hp
  set c := γ ^ (1 / p.toReal) with hc
  have hg := memLp_bellmanCDF_sub hM hγ0 π hF
  have hΦm : ∀ (D : S → A → Lp ℝ p (volume : Measure ℝ)) (x : S) (a : A),
      MemLp (fun z => (bellmanCDF M γ π.prob F x a z - F x a z) +
        lam * bellmanCDF M γ μ.prob (fun y b => ⇑(D y b)) x a z) p volume :=
    fun D x a => (hg x a).add
      ((memLp_bellmanCDF hγ0 _ (fun y b => Lp.memLp (D y b)) x a).const_mul lam)
  let Φ : (S → A → Lp ℝ p (volume : Measure ℝ)) → S → A → Lp ℝ p (volume : Measure ℝ) :=
    fun D x a => (hΦm D x a).toLp _
  have hμ1 : ∀ y, ∑ b, |μ.prob y b| ≤ 1 := fun y => by
    simp only [abs_of_nonneg (μ.prob_nonneg y _), μ.sum_prob, le_refl]
  have hlc : lam * c < 1 := by nlinarith
  have hK : ContractingWith (lam * c).toNNReal Φ := by
    refine ⟨Real.toNNReal_lt_one.2 hlc, LipschitzWith.of_dist_le_mul fun D D' => ?_⟩
    rw [Real.coe_toNNReal _ (by positivity), dist_pi_le_iff (by positivity)]
    intro x
    rw [dist_pi_le_iff (by positivity)]
    intro a
    rw [Lp.dist_def]
    have hae : (⇑(Φ D x a) - ⇑(Φ D' x a)) =ᵐ[volume] fun z =>
        lam * bellmanCDF M γ μ.prob (fun y b z => D y b z - D' y b z) x a z := by
      filter_upwards [MemLp.coeFn_toLp (hΦm D x a), MemLp.coeFn_toLp (hΦm D' x a)]
        with z h1 h2
      rw [Pi.sub_apply, h1, h2, add_sub_add_left_eq_sub]
      simp only [bellmanCDF, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => by ring
    rw [eLpNorm_congr_ae hae]
    have hm : ∀ y b, eLpNorm (fun z => D y b z - D' y b z) p volume ≤
        ENNReal.ofReal (dist D D') := fun y b => by
      have hfin : eLpNorm (fun z => D y b z - D' y b z) p volume ≠ ⊤ :=
        ((Lp.memLp (D y b)).sub (Lp.memLp (D' y b))).ne
      have hdist : (eLpNorm (fun z => D y b z - D' y b z) p volume).toReal =
          dist (D y b) (D' y b) := (Lp.dist_def _ _).symm
      rw [← ENNReal.ofReal_toReal hfin, hdist]
      refine ENNReal.ofReal_le_ofReal ?_
      exact (dist_le_pi_dist (D y) (D' y) b).trans (dist_le_pi_dist D D' y)
    have h := eLpNorm_bellmanCDF_le hM hγ0 hp1 μ.prob hμ1
      (D := fun y b z => D y b z - D' y b z)
      (fun y b => ((Lp.memLp (D y b)).sub (Lp.memLp (D' y b))).aestronglyMeasurable) hm x a
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [show (fun z => lam * bellmanCDF M γ μ.prob (fun y b z => D y b z - D' y b z) x a z) =
      lam • bellmanCDF M γ μ.prob (fun y b z => D y b z - D' y b z) x a from rfl,
      eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hl0]
    calc ENNReal.ofReal lam *
          eLpNorm (bellmanCDF M γ μ.prob (fun y b z => D y b z - D' y b z) x a) p volume
        ≤ ENNReal.ofReal lam * (ENNReal.ofReal c * ENNReal.ofReal 1 *
            ENNReal.ofReal (dist D D')) := by
          rw [← hcE]
          gcongr
      _ = ENNReal.ofReal (lam * c * dist D D') := by
          rw [← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hl0]
          ring_nf
  set Dfix := ContractingWith.fixedPoint Φ hK with hDfix
  have hfix : Φ Dfix = Dfix := ContractingWith.fixedPoint_isFixedPt hK
  refine ⟨fun x a z => F x a z + Dfix x a z, fun x a => ?_, fun x a => ?_⟩
  · have e : (fun z => (fun x a z => F x a z + Dfix x a z) x a z - heaviside z) =
        (fun z => F x a z - heaviside z) + ⇑(Dfix x a) := by
      funext z
      simp only [Pi.add_apply]
      ring
    rw [e]
    exact (hF x a).add (Lp.memLp _)
  · have h1 : ⇑(Φ Dfix x a) =ᵐ[volume] fun z => (bellmanCDF M γ π.prob F x a z - F x a z) +
        lam * bellmanCDF M γ μ.prob (fun y b => ⇑(Dfix y b)) x a z :=
      MemLp.coeFn_toLp (hΦm Dfix x a)
    rw [hfix] at h1
    filter_upwards [h1] with z hz
    simp only [bellmanCDF, Pi.sub_apply, add_sub_cancel_left] at hz ⊢
    rw [hz]
    ring

omit [Fintype S] [Fintype A] in
-- A family whose distance to `Fπ` is `0` at every pair equals `Fπ` almost everywhere.
private lemma ae_eq_of_eLpNorm_eq_zero {p : ℝ≥0∞} (hp1 : 1 ≤ p) {G H : S → A → ℝ → ℝ}
    (h : ∀ x a, eLpNorm (fun z => G x a z - H x a z) p volume = 0) (x : S) (a : A) :
    G x a =ᵐ[volume] H x a := by
  have h0 := (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp1).ne').1 (h x a)
  filter_upwards [h0] with z hz
  simpa [sub_eq_zero] using hz

-- Fixed points and iterates of `A_λ`.
private lemma qLambda_fixed (hM : M.Stochastic) {γ lam : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {π μ : StochasticPolicy S A} {Fπ : S → A → ℝ → ℝ} (hFπ : MemFamily p Fπ)
    (hfix : ∀ x a, Fπ x a =ᵐ[volume] bellmanCDF M γ π.prob Fπ x a) :
    QLambda M γ lam π μ Fπ Fπ ∧
    (∀ G, MemFamily p G → QLambda M γ lam π μ G G → ∀ x a, G x a =ᵐ[volume] Fπ x a) ∧
    ∀ k : ℝ, (∀ y, ∑ b, |π.prob y b - lam * μ.prob y b| ≤ k) →
      ∀ Fs : ℕ → S → A → ℝ → ℝ, (∀ i, MemFamily p (Fs i)) →
        (∀ i, QLambda M γ lam π μ (Fs i) (Fs (i + 1))) → ∀ d : ℝ,
        (∀ x a, eLpNorm (fun z => Fs 0 x a z - Fπ x a z) p volume ≤ ENNReal.ofReal d) →
        ∀ i x a, eLpNorm (fun z => Fs i x a z - Fπ x a z) p volume ≤
          ENNReal.ofReal ((γ ^ (1 / p.toReal) * k / (1 - lam * γ ^ (1 / p.toReal))) ^ i * d) := by
  have hself : QLambda M γ lam π μ Fπ Fπ := fun x a => by
    filter_upwards [hfix x a] with z hz
    rw [hz]
    simp [bellmanCDF]
  refine ⟨hself, fun G hG hGG x a => ?_, fun k hk Fs hFs hstep d hd i => ?_⟩
  · -- `A_λ G = G` says that `G = T_π G`, and `T_π` contracts differences by `γ^{1/p}`.
    have hG0 : QLambda M γ 0 π μ G G := fun x a => by
      filter_upwards [hGG x a] with z hz
      have h0 : bellmanCDF M γ μ.prob (G - G) x a z = 0 := by simp [bellmanCDF]
      rw [h0, mul_zero] at hz
      rwa [zero_mul]
    have hself0 : QLambda M γ 0 π μ Fπ Fπ := fun x a => by
      filter_upwards [hfix x a] with z hz
      rwa [zero_mul, add_zero]
    have : Nonempty (S × A) := ⟨(x, a)⟩
    obtain ⟨⟨x0, a0⟩, hmax⟩ := Finite.exists_max fun q : S × A =>
      (eLpNorm (fun z => G q.1 q.2 z - Fπ q.1 q.2 z) p volume).toReal
    set d0 := (eLpNorm (fun z => G x0 a0 z - Fπ x0 a0 z) p volume).toReal with hd0
    have hfin : ∀ y b, eLpNorm (fun z => G y b z - Fπ y b z) p volume =
        ENNReal.ofReal (eLpNorm (fun z => G y b z - Fπ y b z) p volume).toReal :=
      fun y b => (ENNReal.ofReal_toReal (memLp_sub hG hFπ y b).ne).symm
    have hle : ∀ y b, eLpNorm (fun z => G y b z - Fπ y b z) p volume ≤ ENNReal.ofReal d0 :=
      fun y b => by
        rw [hfin]
        exact ENNReal.ofReal_le_ofReal (hmax (y, b))
    have hL := qLambda_lipschitz hM hγ0 hγ1 le_rfl zero_le_one hp1 hp hG hFπ hG hFπ hG0 hself0
      (k := 1) (fun y => by simp [abs_of_nonneg (π.prob_nonneg y _), π.sum_prob]) hle
    have h0 : d0 = 0 := by
      have h := hL x0 a0
      rw [hfin, ENNReal.ofReal_le_ofReal_iff', zero_mul, sub_zero, div_one, mul_one] at h
      have hd00 : 0 ≤ d0 := ENNReal.toReal_nonneg
      have hγp := (rpow_mem hγ0 hγ1 hp1 hp).2.2
      rcases h with h | h
      · nlinarith
      · linarith
    refine ae_eq_of_eLpNorm_eq_zero hp1 (fun y b => ?_) x a
    have h := hle y b
    rw [h0, ENNReal.ofReal_zero] at h
    exact le_antisymm h zero_le
  · induction i with
    | zero => simpa using hd
    | succ i ih =>
      intro x a
      have h := qLambda_lipschitz hM hγ0 hγ1 hl0 hl1 hp1 hp (hFs i) hFπ (hFs (i + 1)) hFπ
        (hstep i) hself hk ih x a
      refine h.trans_eq ?_
      congr 1
      ring

omit [Fintype S] in
-- `∑ b, |π - λ μ| ≤ 1 - λ + λ ε` when `∑ b, |π - μ| ≤ ε`.
private lemma sum_abs_sub_le {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (π μ : StochasticPolicy S A) {ε : ℝ} (hε : ∀ y, ∑ b, |π.prob y b - μ.prob y b| ≤ ε)
    (y : S) : ∑ b, |π.prob y b - lam * μ.prob y b| ≤ 1 - lam + lam * ε := by
  calc ∑ b, |π.prob y b - lam * μ.prob y b|
      ≤ ∑ b, (lam * |π.prob y b - μ.prob y b| + (1 - lam) * π.prob y b) :=
        Finset.sum_le_sum fun b _ => by
          have e : π.prob y b - lam * μ.prob y b =
              lam * (π.prob y b - μ.prob y b) + (1 - lam) * π.prob y b := by ring
          rw [e]
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg (sub_nonneg.2 hl1),
            abs_of_nonneg (π.prob_nonneg y b)]
    _ = lam * ∑ b, |π.prob y b - μ.prob y b| + (1 - lam) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, π.sum_prob, mul_one]
    _ ≤ lam * ε + (1 - lam) := by gcongr; exact hε y
    _ = 1 - lam + lam * ε := by ring

-- `(1 - λ)^{1 - 1/p} (1 - λ γ)^{1/p} ≤ 1 - λ γ^{1/p}`, by the weighted inequality of arithmetic
-- and geometric means and Bernoulli's inequality.
private lemma denominator_le {γ lam q : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 - lam) ^ (1 - q) * (1 - lam * γ) ^ q ≤ 1 - lam * γ ^ q := by
  have h1 := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hq1) hq0
    (sub_nonneg.2 hl1.le) (by nlinarith : 0 ≤ 1 - lam * γ) (by ring : 1 - q + q = 1)
  have h2 := rpow_one_add_le_one_add_mul_self (s := γ - 1) (by linarith) hq0 hq1
  rw [show 1 + (γ - 1) = γ by ring] at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 hl0]

-- With one state `x₀` and zero rewards, `T_w D(x, a)(z) = ∑ b, w(x₀, b) D(x₀, b)(z/γ)`.
private lemma bellmanCDF_one_state (hM : M.Stochastic) {x0 : S} (hS : ∀ x, x = x0)
    (hr0 : ∀ x a, M.reward x a = 0) (γ : ℝ) (w : S → A → ℝ) (D : S → A → ℝ → ℝ) (x : S)
    (a : A) (z : ℝ) : bellmanCDF M γ w D x a z = ∑ b, w x0 b * D x0 b (z / γ) := by
  simp only [bellmanCDF, hr0, sub_zero]
  calc ∑ y, M.prob x a y * ∑ b, w y b * D y b (z / γ)
      = ∑ y, M.prob x a y * ∑ b, w x0 b * D x0 b (z / γ) :=
        Finset.sum_congr rfl fun y _ => by rw [hS y]
    _ = ∑ b, w x0 b * D x0 b (z / γ) := by rw [← Finset.sum_mul, hM.2, one_mul]

/-! ### The theorems -/

/-- **For $0 < \gamma < 1$, $0 \le \lambda \le 1$ and $1 \le p < \infty$, off-policy distributional
Q($\lambda$) exists, is unique up to null sets and is Lipschitz in the largest $L^p$ distance of
distribution functions with constant $\gamma^{1/p} \kappa/(1 - \lambda \gamma^{1/p})$, where
$\kappa = \max_y \sum_b |\pi(b \mid y) - \lambda \mu(b \mid y)|$, also for $\lambda = 1$.** Let $X$
be a finite set of states and $A$ a finite set of actions, with real rewards $r(x, a)$ and
transition probabilities $P(x, a, y) \ge 0$ that sum to $1$ over $y$; let $0 < \gamma < 1$, $0 \le
\lambda \le 1$, $1 \le p < \infty$, and let $\pi$ (the target policy) and $\mu$ (the behaviour
policy) be stationary stochastic policies, giving probabilities $\pi(a \mid x)$ and $\mu(a \mid x)$.
A law on $\mathbb{R}$, or more generally a signed measure of mass $1$, is represented by its
distribution function. Let $H(z) = 1$ for $z \ge 0$ and $H(z) = 0$ otherwise, the distribution
function of the point mass at $0$. Consider the families $F$ of functions $F(x, a) : \mathbb{R} \to
\mathbb{R}$ with $F(x, a) - H \in L^p(\mathbb{R})$ for every pair, at distance $d_p(F, G) = \max_{x,
a} \|F(x, a) - G(x, a)\|_p$. For weights $w(y, b)$ let $(T_w F)(x, a)(z) = \sum_y P(x, a, y) \sum_b
w(y, b) F(y, b)((z - r(x, a))/\gamma)$; for $w = \pi$ this is the distributional Bellman operator of
$\pi$ on distribution functions. Call $U$ a value of the operator $A_\lambda$ at $F$ when $U$ is
such a family and $U = T_\pi F + \lambda T_\mu (U - F)$ almost everywhere, at every pair. Expanding
this equation gives $U = F + \sum_{t \ge 0} (\lambda T_\mu)^t (T_\pi F - F)$, the operator of the
source below, which averages the distributional Bellman errors along the trajectories of $\mu$ with
weights $\lambda^t$ (this expansion is not formalized). Then:

1. for every family $F$, $A_\lambda F$ exists;
2. if $\sum_b |\pi(b \mid y) - \lambda \mu(b \mid y)| \le k$ for every state $y$ and
   $d_p(F, G) \le d$, then $d_p(A_\lambda F, A_\lambda G) \le \beta d$ with
   $\beta = \gamma^{1/p} k/(1 - \lambda \gamma^{1/p})$, for all values $A_\lambda F$ and
   $A_\lambda G$; in particular $A_\lambda F$ is unique up to null sets;
3. if $F^\pi = T_\pi F^\pi$ almost everywhere, then $A_\lambda F^\pi = F^\pi$, and $F^\pi$ is, up to
   null sets, the only family with $A_\lambda G = G$; moreover $d_p(F_i, F^\pi) \le \beta^i d_p(F_0,
   F^\pi)$ when $F_{i+1} = A_\lambda F_i$ for every $i$; with $k = 1 - \lambda + \lambda
   \varepsilon$ as in the fourth item, $\lambda \varepsilon < \gamma^{-1/p} - 1$ suffices for $\beta
   < 1$, also for $\lambda = 1$;
4. if $\varepsilon \ge 0$ and $\sum_b |\pi(b \mid y) - \mu(b \mid y)| \le \varepsilon$ for every
   state $y$, then $\sum_b |\pi(b \mid y) - \lambda \mu(b \mid y)| \le 1 - \lambda + \lambda
   \varepsilon$, and for $\lambda < 1$ the constant
   $\gamma^{1/p}(1 - \lambda + \lambda \varepsilon)/(1 - \lambda \gamma^{1/p})$ is at most the
   constant $\gamma^{1/p}(1 - \lambda + \lambda \varepsilon)/((1 - \lambda)^{1 - 1/p}
   (1 - \lambda \gamma)^{1/p})$ of the source.

Source: [Y. Tang, M. Rowland, R. Munos, B. Ávila Pires and W. Dabney, *Off-Policy Distributional
Q(λ): Distributional RL without Importance Sampling*, arXiv:2402.05766, version of 8 February 2024
(read: Sections 2 to 4 and their proofs in the appendix)][tang2024offpolicy], for the operator in
its series form, the representation by signed measures of mass $1$, the fixed point $F^\pi$, and the
Lipschitz constant of the fourth item, which tends to infinity when $\lambda \to 1$ for $p > 1$ and
fixed $\varepsilon > 0$. Derived here: the equation with the existence and uniqueness of its
solution, the constant $\beta$ and its comparison with the constant of the source, and the case
$\lambda = 1$, with their proofs. -/
theorem distributional_q_lambda_spec (hM : M.Stochastic) {γ lam : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (π μ : StochasticPolicy S A) :
    (∀ F, MemFamily p F → ∃ U, MemFamily p U ∧ QLambda M γ lam π μ F U) ∧
    (∀ F G U V : S → A → ℝ → ℝ, MemFamily p F → MemFamily p G → MemFamily p U →
      MemFamily p V → QLambda M γ lam π μ F U → QLambda M γ lam π μ G V → ∀ k d : ℝ,
      (∀ y, ∑ b, |π.prob y b - lam * μ.prob y b| ≤ k) →
      (∀ x a, eLpNorm (fun z => F x a z - G x a z) p volume ≤ ENNReal.ofReal d) →
      ∀ x a, eLpNorm (fun z => U x a z - V x a z) p volume ≤
        ENNReal.ofReal (γ ^ (1 / p.toReal) * k / (1 - lam * γ ^ (1 / p.toReal)) * d)) ∧
    (∀ Fπ, MemFamily p Fπ → (∀ x a, Fπ x a =ᵐ[volume] bellmanCDF M γ π.prob Fπ x a) →
      QLambda M γ lam π μ Fπ Fπ ∧
      (∀ G, MemFamily p G → QLambda M γ lam π μ G G → ∀ x a, G x a =ᵐ[volume] Fπ x a) ∧
      ∀ k : ℝ, (∀ y, ∑ b, |π.prob y b - lam * μ.prob y b| ≤ k) →
        ∀ Fs : ℕ → S → A → ℝ → ℝ, (∀ i, MemFamily p (Fs i)) →
          (∀ i, QLambda M γ lam π μ (Fs i) (Fs (i + 1))) → ∀ d : ℝ,
          (∀ x a, eLpNorm (fun z => Fs 0 x a z - Fπ x a z) p volume ≤ ENNReal.ofReal d) →
          ∀ i x a, eLpNorm (fun z => Fs i x a z - Fπ x a z) p volume ≤ ENNReal.ofReal
            ((γ ^ (1 / p.toReal) * k / (1 - lam * γ ^ (1 / p.toReal))) ^ i * d)) ∧
    ∀ ε : ℝ, 0 ≤ ε → (∀ y, ∑ b, |π.prob y b - μ.prob y b| ≤ ε) →
      (∀ y, ∑ b, |π.prob y b - lam * μ.prob y b| ≤ 1 - lam + lam * ε) ∧
      (lam < 1 → γ ^ (1 / p.toReal) * (1 - lam + lam * ε) / (1 - lam * γ ^ (1 / p.toReal)) ≤
        γ ^ (1 / p.toReal) * (1 - lam + lam * ε) /
          ((1 - lam) ^ (1 - 1 / p.toReal) * (1 - lam * γ) ^ (1 / p.toReal))) := by
  refine ⟨fun F hF => exists_qLambda hM hγ0 hγ1 hl0 hl1 hp1 hp π μ hF,
    fun F G U V hF hG hU hV hFU hGV k d hk hd =>
      qLambda_lipschitz hM hγ0 hγ1 hl0 hl1 hp1 hp hF hG hU hV hFU hGV hk hd,
    fun Fπ hFπ hfix => qLambda_fixed hM hγ0 hγ1 hl0 hl1 hp1 hp hFπ hfix,
    fun ε hε0 hε => ⟨sum_abs_sub_le hl0 hl1 π μ hε, fun hl1' => ?_⟩⟩
  have hpr : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp hp1
  have hq0 : 0 ≤ 1 / p.toReal := by positivity
  have hq1 : 1 / p.toReal ≤ 1 := by rw [div_le_one (by linarith)]; exact hpr
  refine div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hγ0.le _) (by nlinarith))
    (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (by nlinarith) _)) (denominator_le hγ0 hγ1 hl0 hl1' hq0 hq1)

/-- **For $p = 1$ the Lipschitz constant of off-policy distributional Q($\lambda$) cannot be
lowered.** Let a Markov decision process have a single state $x_0$, a finite set of actions $A$,
zero rewards and discount $0 < \gamma < 1$, let $0 \le \lambda \le 1$, and let $\pi$ (the target
policy) and $\mu$ (the behaviour policy) be probability vectors on $A$. Let $H(z) = 1$ for $z \ge 0$
and $H(z) = 0$ otherwise. Consider the families $F$ of functions $F(a) : \mathbb{R} \to \mathbb{R}$
with $F(a) - H \in L^1(\mathbb{R})$ for every action $a$; the distribution functions of laws with a
finite mean are such functions. For weights $w$ on $A$ let
$(T_w F)(a)(z) = \sum_b w(b) F(b)(z/\gamma)$, and call $U$ a value of the operator $A_\lambda$ at
$F$ when $U$ is such a family and $U = T_\pi F + \lambda T_\mu (U - F)$ almost everywhere, for every
action. Let $\kappa = \sum_b |\pi(b) - \lambda \mu(b)|$.

There are families $F$ and $G$ with $\|F(a) - G(a)\|_1 = 1$ for every $a$ such that every value $U$
of $A_\lambda$ at $F$ and every value $V$ of $A_\lambda$ at $G$ satisfy
$\|U(a) - V(a)\|_1 = \gamma \kappa/(1 - \lambda \gamma)$ for every $a$. In every process,
$A_\lambda$ is Lipschitz with this constant for the largest $L^1$ distance, with $\kappa$ the
largest sum over the states; so the constant cannot be lowered. One can take $G = H$ and
$F(a) = H + s(a) \mathbf{1}_{[0, 1]}$, with $s(a) = 1$ if $\pi(a) \ge \lambda \mu(a)$ and
$s(a) = -1$ otherwise; integrating the equation of $A_\lambda$ shows that
$\int (U - V)(a) = \gamma \kappa/(1 - \lambda \gamma)$.

Source: [Y. Tang, M. Rowland, R. Munos, B. Ávila Pires and W. Dabney, *Off-Policy Distributional
Q(λ): Distributional RL without Importance Sampling*, arXiv:2402.05766, version of 8 February 2024
(read: Sections 2 to 4 and their proofs in the appendix)][tang2024offpolicy], for the operator in
its series form and a Lipschitz constant that is equal to this one for $p = 1$ when $\kappa = 1 -
\lambda + \lambda \max_x \sum_a |\pi(a \mid x) - \mu(a \mid x)|$. Derived here: the equality, with
its proof. -/
theorem distributional_q_lambda_optimal (hM : M.Stochastic) {γ lam : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (π μ : StochasticPolicy S A) {x0 : S}
    (hS : ∀ x, x = x0) (hr0 : ∀ x a, M.reward x a = 0) :
    ∃ F G : S → A → ℝ → ℝ, MemFamily 1 F ∧ MemFamily 1 G ∧
      (∀ x a, eLpNorm (fun z => F x a z - G x a z) 1 volume = 1) ∧
      ∀ U V : S → A → ℝ → ℝ, MemFamily 1 U → MemFamily 1 V → QLambda M γ lam π μ F U →
        QLambda M γ lam π μ G V → ∀ x a, eLpNorm (fun z => U x a z - V x a z) 1 volume =
          ENNReal.ofReal (γ * (∑ b, |π.prob x0 b - lam * μ.prob x0 b|) / (1 - lam * γ)) := by
  classical
  set κ := ∑ b, |π.prob x0 b - lam * μ.prob x0 b| with hκ
  set s : A → ℝ := fun b => if lam * μ.prob x0 b ≤ π.prob x0 b then 1 else -1 with hs
  set f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fun _ => 1 with hf
  have hfL : MemLp f 1 volume := memLp_indicator_const 1
    measurableSet_Icc.nullMeasurableSet (1 : ℝ) (Or.inr measure_Icc_lt_top.ne)
  have hfn : eLpNorm f 1 volume = 1 := by
    rw [hf, eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet one_ne_zero
      ENNReal.one_ne_top]
    simp [Real.volume_Icc]
  have hfi : ∫ z, f z = 1 := by
    rw [hf, integral_indicator_const _ measurableSet_Icc]
    simp [Measure.real, Real.volume_Icc]
  have hs1 : ∀ b, |s b| = 1 := fun b => by
    simp only [hs]
    split_ifs <;> simp
  have hsκ : ∀ b, (π.prob x0 b - lam * μ.prob x0 b) * s b =
      |π.prob x0 b - lam * μ.prob x0 b| := fun b => by
    simp only [hs]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg (by linarith)]
    · rw [mul_neg_one, abs_of_neg (by linarith)]
  set F : S → A → ℝ → ℝ := fun _ a z => heaviside z + s a * f z with hFdef
  set G : S → A → ℝ → ℝ := fun _ _ z => heaviside z with hGdef
  have hFG : ∀ x a, (fun z => F x a z - G x a z) = s a • f := fun x a => by
    funext z
    simp [hFdef, hGdef]
  have hFm : MemFamily 1 F := fun x a => by
    have e : (fun z => F x a z - heaviside z) = s a • f := hFG x a
    rw [e]
    exact hfL.const_smul _
  have hGm : MemFamily 1 G := fun x a => by
    have e : (fun z => G x a z - heaviside z) = 0 := by
      funext z
      simp [hGdef]
    rw [e, memLp_iff, eLpNorm_zero]
    exact ENNReal.zero_lt_top
  have hdist : ∀ x a, eLpNorm (fun z => F x a z - G x a z) 1 volume = 1 := fun x a => by
    rw [hFG x a, eLpNorm_const_smul, hfn, Real.eNorm_eq_ofReal_abs, hs1, ENNReal.ofReal_one,
      mul_one]
  refine ⟨F, G, hFm, hGm, hdist, fun U V hUm hVm hFU hGV x a => ?_⟩
  have hUV := memLp_sub hUm hVm
  have hint : ∀ y b, Integrable (fun z => U y b z - V y b z) volume :=
    fun y b => memLp_one_iff_integrable.1 (hUV y b)
  set I : A → ℝ := fun b => ∫ z, U x0 b z - V x0 b z with hI
  -- the integral of the difference at every pair
  have hstep : ∀ x a, ∫ z, U x a z - V x a z =
      γ * κ + lam * γ * ∑ b, μ.prob x0 b * I b := fun x a => by
    rw [integral_congr_ae (qLambda_sub hFU hGV x a)]
    simp only [bellmanCDF_one_state hM hS hr0, Pi.sub_apply]
    have e1 : ∀ b z, (π.prob x0 b - lam * μ.prob x0 b) * (F x0 b (z / γ) - G x0 b (z / γ)) =
        |π.prob x0 b - lam * μ.prob x0 b| * f (z / γ) := fun b z => by
      rw [← hsκ b]
      simp [hFdef, hGdef]
      ring
    have hi1 : ∀ b, Integrable (fun z => |π.prob x0 b - lam * μ.prob x0 b| * f (z / γ))
        volume := fun b => ((integrable_comp_div_iff f hγ0.ne').2
          (memLp_one_iff_integrable.1 hfL)).const_mul _
    have hi2 : ∀ b, Integrable (fun z => μ.prob x0 b * (U x0 b (z / γ) - V x0 b (z / γ)))
        volume := fun b => ((integrable_comp_div_iff (fun z => U x0 b z - V x0 b z)
          hγ0.ne').2 (hint x0 b)).const_mul _
    simp only [e1]
    rw [integral_add (integrable_finsetSum _ fun b _ => hi1 b)
      ((integrable_finsetSum _ fun b _ => hi2 b).const_mul lam),
      integral_finsetSum _ fun b _ => hi1 b, integral_const_mul,
      integral_finsetSum _ fun b _ => hi2 b]
    have hA : ∀ b, ∫ z, |π.prob x0 b - lam * μ.prob x0 b| * f (z / γ) =
        |π.prob x0 b - lam * μ.prob x0 b| * γ := fun b => by
      rw [integral_const_mul, Measure.integral_comp_div f γ, hfi, abs_of_pos hγ0, smul_eq_mul,
        mul_one]
    have hB : ∀ b, ∫ z, μ.prob x0 b * (U x0 b (z / γ) - V x0 b (z / γ)) =
        μ.prob x0 b * (γ * I b) := fun b => by
      rw [integral_const_mul, Measure.integral_comp_div (fun z => U x0 b z - V x0 b z) γ,
        abs_of_pos hγ0, smul_eq_mul]
    simp only [hA, hB, hκ, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun b _ => by ring
    · exact Finset.sum_congr rfl fun b _ => by ring
  -- all the integrals at `x₀` are equal, so they solve `c = γ κ + λ γ c`
  set c := γ * κ + lam * γ * ∑ b, μ.prob x0 b * I b with hc
  have hIc : ∀ b, I b = c := fun b => hstep x0 b
  have hsum : ∑ b, μ.prob x0 b * I b = c := by
    simp only [hIc, ← Finset.sum_mul, μ.sum_prob, one_mul]
  have hlγ : lam * γ < 1 := by nlinarith
  have hκ0 : 0 ≤ κ := Finset.sum_nonneg fun b _ => abs_nonneg _
  have hcval : c = γ * κ / (1 - lam * γ) := by
    rw [eq_div_iff (by linarith)]
    have h := hc
    rw [hsum] at h
    linarith
  have hc0 : 0 ≤ c := by rw [hcval]; exact div_nonneg (by positivity) (by linarith)
  refine le_antisymm ?_ ?_
  · -- the upper bound of the first theorem, with `k = κ` and `d = 1`
    have h := qLambda_lipschitz hM hγ0 hγ1 hl0 hl1 le_rfl ENNReal.one_ne_top hFm hGm hUm hVm
      hFU hGV (k := κ) (d := 1) (fun y => by rw [hS y]) (fun x a => by
        rw [hdist x a, ENNReal.ofReal_one]) x a
    simpa [Real.rpow_one] using h
  · -- the lower bound: the norm is at least the integral
    rw [eLpNorm_one_eq_lintegral_eNorm (hint x a).aestronglyMeasurable, ← hcval]
    calc ENNReal.ofReal c = ‖∫ z, U x a z - V x a z‖ₑ := by
          rw [hstep x a, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc0]
      _ ≤ ∫⁻ z, ‖U x a z - V x a z‖ₑ := eNorm_integral_le_lintegral_eNorm _

end Cslib.Algorithms.Lean.MarkovDecision.DistributionalQLambda
