/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.ReplicatorLotkaVolterra
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
import MathlibExt.Analysis.ODE.InvariantRegions
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The rate equation of multiplicatively interacting point processes

In a network of multiplicatively interacting point processes, each unit $a$ fires as a Cox
process whose rate is multiplied by $w_{aa'} > 0$ at each spike of unit $a'$. Writing
$\ell_{aa'} = \log w_{aa'}$, the rate equation of Cardanobile and Rotter is the Lotka–Volterra
system $\dot y_a = y_a \sum_{a'} \ell_{aa'} y_{a'}$ for the rates $y_a$, which the source
defines from a heuristic for the expected rates. Separating the units $P$ that fire as Poisson
processes of constant rates $i_p$ (the units $p$ with $\ell_{pa'} = 0$ for all $a'$) from the
recurrent units $R$ gives

$$\dot y_r = y_r \Bigl((\mathcal L_R y)_r + (\mathcal L_P i)_r\Bigr), \qquad r \in R,$$

where $\mathcal L_R = (\ell_{rs})_{r, s \in R}$ and $\mathcal L_P = (\ell_{rp})_{r \in R, p \in P}$.
Its vector field is the generalized Lotka–Volterra field `lvField (L_P *ᵥ i) L_R`, and with no
Poisson inputs it is the rate equation of all the units.

`lvField_cone_equilibria_bounded` proves the three properties of the rate equation: the
nonnegative and positive orthants are forward invariant along solutions on any interval of times
containing $0$; the equilibria are the vectors with $y_r = 0$ or
$(\mathcal L_R y + \mathcal L_P i)_r = 0$ for every $r$, and for invertible $\mathcal L_R$ the
vector $-\mathcal L_R^{-1} \mathcal L_P i$ is an equilibrium, and every equilibrium with no zero
coordinate equals it; and for negative definite $\mathcal L_R$ the solutions with a given
nonnegative initial value are bounded for $t \ge 0$ by one bound, whatever their interval of
definition. `rateEquation_cone_equilibria_bounded` states them under the source's Assumptions 4.2
and 4.3, with $\mathcal L_R$ negative definite for the equilibria too, and derives them from it.

## References

* [S. Cardanobile, S. Rotter, *Multiplicatively interacting point processes and applications to
  neural modeling* (Definitions 2.5–2.6, §4.1, Definition 4.1, Assumptions 4.2 and 4.3,
  Propositions 4.4, 4.5 and 4.7)][cardanobile2009multiplicatively]
-/

public section

namespace Domains.Biology.Neuroscience.MultiplicativeRateEquation

open Set Matrix MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra

variable {R P : Type*} [Fintype R] [Fintype P]

-- A coordinate of a solution on `[a, b]` of a Lotka–Volterra field that vanishes at one time of
-- `[a, b]` vanishes on all of `[a, b]`: it solves the linear equation `u' = κ(t) u`.
private theorem coord_eq_zero_of_eq_zero {c : R → ℝ} {L : Matrix R R ℝ} {y : ℝ → R → ℝ}
    {a b : ℝ} (hy : ∀ t ∈ Icc a b, HasDerivAt y (lvField c L (y t)) t) (r : R) {s : ℝ}
    (hs : s ∈ Icc a b) (h0 : y s r = 0) : ∀ t ∈ Icc a b, y t r = 0 := by
  set κ : ℝ → ℝ := fun t => c r + ∑ j, L r j * y t j with hκ
  have hycont : ContinuousOn y (Icc a b) := fun t ht =>
    (hy t ht).continuousAt.continuousWithinAt
  have hκcont : ContinuousOn κ (Icc a b) :=
    continuousOn_const.add (continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul ((continuous_apply j).comp_continuousOn hycont))
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hκcont.norm).bddAbove
  have hlip : ∀ t ∈ Icc a b,
      LipschitzOnWith ⟨max K 0, le_max_right _ _⟩ (fun u : ℝ => κ t * u) univ := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun u _ v _ => ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    have hκt : |κ t| ≤ max K 0 := (hK ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hκt (abs_nonneg _)
  have hderiv : ∀ t ∈ Icc a b, HasDerivAt (fun t => y t r) (κ t * y t r) t := by
    intro t ht
    have h := hasDerivAt_pi.1 (hy t ht) r
    rw [lvField] at h
    convert h using 1
    rw [hκ]
    ring
  have hfc : ContinuousOn (fun t => y t r) (Icc a b) :=
    (continuous_apply r).comp_continuousOn hycont
  have hzero : ∀ t : ℝ, ∀ T : Set ℝ,
      HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (κ t * (fun _ : ℝ => (0 : ℝ)) t) T t := by
    intro t T
    simpa using hasDerivWithinAt_const t T (0 : ℝ)
  intro t ht
  rcases le_total t s with hts | hst
  · have h := ODE_solution_unique_of_mem_Icc_left (v := fun t u => κ t * u) (s := fun _ => univ)
      (fun t' ht' => hlip t' ⟨ht.1.trans (le_of_lt ht'.1), ht'.2.trans hs.2⟩)
      (hfc.mono (Icc_subset_Icc ht.1 hs.2))
      (fun t' ht' => (hderiv t' ⟨ht.1.trans (le_of_lt ht'.1), ht'.2.trans hs.2⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const (fun t' _ => hzero t' _) (fun _ _ => mem_univ _)
      (by simpa using h0)
    simpa using h ⟨le_rfl, hts⟩
  · have h := ODE_solution_unique_of_mem_Icc_right (v := fun t u => κ t * u) (s := fun _ => univ)
      (fun t' ht' => hlip t' ⟨hs.1.trans ht'.1, ht'.2.le.trans ht.2⟩)
      (hfc.mono (Icc_subset_Icc hs.1 ht.2))
      (fun t' ht' => (hderiv t' ⟨hs.1.trans ht'.1, ht'.2.le.trans ht.2⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const (fun t' _ => hzero t' _) (fun _ _ => mem_univ _)
      (by simpa using h0)
    simpa using h ⟨hst, le_rfl⟩

-- Along a solution on an interval `I ∋ 0`, a coordinate that is positive at time `0` stays
-- positive at every later time of `I`.
private theorem coord_pos {c : R → ℝ} {L : Matrix R R ℝ} {y : ℝ → R → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0I : (0 : ℝ) ∈ I) (hy : ∀ t ∈ I, HasDerivAt y (lvField c L (y t)) t)
    {r : R} (h0 : 0 < y 0 r) {t : ℝ} (htI : t ∈ I) (ht : 0 ≤ t) : 0 < y t r := by
  have hsub : Icc 0 t ⊆ I := hI.ordConnected.out h0I htI
  have hy' : ∀ s ∈ Icc 0 t, HasDerivAt y (lvField c L (y s)) s := fun s hs => hy s (hsub hs)
  by_contra hneg
  rw [not_lt] at hneg
  have hcont : ContinuousOn (fun s => y s r) (Icc 0 t) := fun s hs =>
    (hasDerivAt_pi.1 (hy' s hs) r).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hcont ⟨hneg, h0.le⟩
  exact h0.ne' (coord_eq_zero_of_eq_zero hy' r hs hs0 0 ⟨le_rfl, ht⟩)

-- The Lotka–Volterra field is continuously differentiable.
private theorem contDiff_lvField (c : R → ℝ) (L : Matrix R R ℝ) :
    ContDiff ℝ 1 (lvField c L) := by
  refine contDiff_pi.2 fun r => ?_
  simp only [lvField]
  fun_prop

-- A negative definite quadratic form is bounded above by `-m ‖x‖²` for some `m > 0`.
private theorem exists_quadratic_le {L : Matrix R R ℝ}
    (hL : ∀ x : R → ℝ, x ≠ 0 → x ⬝ᵥ (L *ᵥ x) < 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : R → ℝ, x ⬝ᵥ (L *ᵥ x) ≤ -m * ‖x‖ ^ 2 := by
  have hq : ∀ (k : ℝ) (x : R → ℝ), (k • x) ⬝ᵥ (L *ᵥ (k • x)) = k ^ 2 * (x ⬝ᵥ (L *ᵥ x)) := by
    intro k x
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rcases isEmpty_or_nonempty R with hR | hR
  · refine ⟨1, one_pos, fun x => ?_⟩
    simp [dotProduct, Subsingleton.elim x 0]
  · have hcont : Continuous fun x : R → ℝ => x ⬝ᵥ (L *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_sphere (0 : R → ℝ) 1).exists_isMaxOn
      (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.continuousOn
    have hx₀0 : x₀ ≠ 0 := by
      rintro rfl
      simp at hx₀
    refine ⟨-(x₀ ⬝ᵥ (L *ᵥ x₀)), neg_pos.2 (hL x₀ hx₀0), fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : R → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
      have h1 := hmax hu
      have hxe : x = ‖x‖ • (‖x‖⁻¹ • x) := by
        rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
      have h2 : x ⬝ᵥ (L *ᵥ x) = ‖x‖ ^ 2 * ((‖x‖⁻¹ • x) ⬝ᵥ (L *ᵥ (‖x‖⁻¹ • x))) := by
        conv_lhs => rw [hxe]
        exact hq _ _
      rw [h2]
      have h3 : (‖x‖⁻¹ • x) ⬝ᵥ (L *ᵥ (‖x‖⁻¹ • x)) ≤ x₀ ⬝ᵥ (L *ᵥ x₀) := h1
      nlinarith [sq_nonneg ‖x‖]

/-- **Cone invariance, equilibria and boundedness for the rate equation.** This is the general form
of `rateEquation_cone_equilibria_bounded`, without the source's Assumptions 4.2 and 4.3 and, for
item 2, without the negative definiteness of $\mathcal L_R$.
Let $\mathcal L_R$ be a real matrix over the recurrent units $R$, $\mathcal L_P$ a real matrix
from the Poisson inputs $P$ to $R$, and $i$ the input rates, and consider the rate equation
$\dot y_r = y_r ((\mathcal L_R y)_r + (\mathcal L_P i)_r)$, whose vector field is the
generalized Lotka–Volterra field `lvField (L_P *ᵥ i) L_R`. A solution on an interval $I$ (a
convex set of times, such as $[0, T)$ or $[0, \infty)$) containing $0$ is a function $y$ with this
derivative at every $t \in I$. With no Poisson inputs the equation is the rate equation
$\dot y_a = y_a \sum_{a'} \ell_{aa'} y_{a'}$ of all the units.

1. The positive cone is forward invariant: along every solution on an interval $I \ni 0$, if
   $y(0) \ge 0$ then $y(t) \ge 0$ for all $t \in I$ with $t \ge 0$, and if $y(0) > 0$ then
   $y(t) > 0$ for all such $t$ (coordinatewise). The source's cone is the closed one,
   $\{y \ge 0\}$.
2. A vector $y$ is an equilibrium exactly when, for each $r$, $y_r = 0$ or
   $(\mathcal L_R y + \mathcal L_P i)_r = 0$. If $\mathcal L_R$ is invertible, then
   $-\mathcal L_R^{-1} \mathcal L_P i$ is an equilibrium, and every equilibrium with no zero
   coordinate equals it.
3. If $\mathcal L_R$ is negative definite ($x \cdot \mathcal L_R x < 0$ for $x \ne 0$), then
   for every $y_0 \ge 0$ there is a bound $C$ such that every solution with $y(0) = y_0$, on any
   interval $I \ni 0$, satisfies $\|y(t)\| \le C$ for all $t \in I$ with $t \ge 0$.

Source: [S. Cardanobile, S. Rotter, *Multiplicatively interacting point processes and
applications to neural modeling* (Definition 2.6 and equation (2.9); §4.1, Definition 4.1,
Assumptions 4.2 and 4.3, equation (4.1) and Propositions 4.4, 4.5 and
4.7)][cardanobile2009multiplicatively]. The source states these results under its Assumptions 4.2
and 4.3, and items 2 and 3 for negative definite $\mathcal L_R$, which it assumes from equation
(4.1) on; this general form is derived here. Proposition 4.5 states that for invertible
$\mathcal L_R$ the equilibria number $2^{|A|}$; item 2 states instead which vectors are
equilibria. Item 3 is stated for nonnegative initial values, which the source's proof also
covers. -/
theorem lvField_cone_equilibria_bounded [DecidableEq R] (LR : Matrix R R ℝ)
    (LP : Matrix R P ℝ) (i : P → ℝ) :
    (∀ (I : Set ℝ) (y : ℝ → R → ℝ), Convex ℝ I → (0 : ℝ) ∈ I →
      (∀ t ∈ I, HasDerivAt y (lvField (LP *ᵥ i) LR (y t)) t) →
      ((∀ r, 0 ≤ y 0 r) → ∀ t ∈ I, 0 ≤ t → ∀ r, 0 ≤ y t r) ∧
        ((∀ r, 0 < y 0 r) → ∀ t ∈ I, 0 ≤ t → ∀ r, 0 < y t r)) ∧
    (∀ y : R → ℝ, lvField (LP *ᵥ i) LR y = 0 ↔ ∀ r, y r = 0 ∨ (LR *ᵥ y + LP *ᵥ i) r = 0) ∧
    (IsUnit LR.det → lvField (LP *ᵥ i) LR (-(LR⁻¹ *ᵥ (LP *ᵥ i))) = 0 ∧
      ∀ y : R → ℝ, (∀ r, y r ≠ 0) → lvField (LP *ᵥ i) LR y = 0 →
        y = -(LR⁻¹ *ᵥ (LP *ᵥ i))) ∧
    ((∀ x : R → ℝ, x ≠ 0 → x ⬝ᵥ (LR *ᵥ x) < 0) →
      ∀ y₀ : R → ℝ, (∀ r, 0 ≤ y₀ r) → ∃ C, ∀ (I : Set ℝ) (y : ℝ → R → ℝ), Convex ℝ I →
        (0 : ℝ) ∈ I → (∀ t ∈ I, HasDerivAt y (lvField (LP *ᵥ i) LR (y t)) t) → y 0 = y₀ →
          ∀ t ∈ I, 0 ≤ t → ‖y t‖ ≤ C) := by
  set c : R → ℝ := LP *ᵥ i with hc
  -- the field in coordinates
  have hfield : ∀ (y : R → ℝ) (r : R), lvField c LR y r = y r * (LR *ᵥ y + c) r := by
    intro y r
    simp only [lvField, Pi.add_apply, Matrix.mulVec, dotProduct]
    ring
  have hequil : ∀ y : R → ℝ, lvField c LR y = 0 ↔ ∀ r, y r = 0 ∨ (LR *ᵥ y + c) r = 0 := by
    intro y
    rw [funext_iff]
    exact forall_congr' fun r => by rw [hfield, Pi.zero_apply, mul_eq_zero]
  have hloc : LocallyLipschitz (lvField c LR) := (contDiff_lvField c LR).locallyLipschitz
  have hbd : ∀ y : R → ℝ, (∀ s, 0 ≤ y s) → ∀ r, y r = 0 → 0 ≤ lvField c LR y r :=
    fun y _ r hr => by rw [hfield, hr, zero_mul]
  -- forward invariance of the closed orthant, by main's `orthant_invariant_of_boundary_nonneg`
  have hnn : ∀ (I : Set ℝ) (y : ℝ → R → ℝ), Convex ℝ I → (0 : ℝ) ∈ I →
      (∀ t ∈ I, HasDerivAt y (lvField c LR (y t)) t) → (∀ r, 0 ≤ y 0 r) →
        ∀ t ∈ I, 0 ≤ t → ∀ r, 0 ≤ y t r :=
    fun I y hI h0I hy h0 =>
      MetaMathlibExt.orthant_invariant_of_boundary_nonneg hloc hbd hI hy h0I h0
  refine ⟨fun I y hI h0I hy => ⟨hnn I y hI h0I hy,
    fun h0 t htI ht r => coord_pos hI h0I hy (h0 r) htI ht⟩, hequil, fun hdet => ?_,
    fun hL y₀ hy₀ => ?_⟩
  · -- item 2: the equilibrium `-(L_R⁻¹ L_P i)`
    have hstar : LR *ᵥ (-(LR⁻¹ *ᵥ c)) + c = 0 := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mulVec, neg_add_cancel]
    refine ⟨(hequil _).2 fun r => Or.inr (by rw [hstar, Pi.zero_apply]), fun y hy hy0 => ?_⟩
    have hlin : LR *ᵥ y + c = 0 := funext fun r =>
      ((hequil y).1 hy0 r).resolve_left (hy r)
    have hLy : LR *ᵥ y = -c := eq_neg_of_add_eq_zero_left hlin
    calc y = LR⁻¹ *ᵥ (LR *ᵥ y) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = -(LR⁻¹ *ᵥ c) := by rw [hLy, Matrix.mulVec_neg]
  · -- item 3: one bound through the energy `z = ∑ y_r`, whatever the interval
    obtain ⟨m, hm, hquad⟩ := exists_quadratic_le hL
    set C₁ : ℝ := ∑ r, |c r| with hC₁
    set n : ℝ := (Fintype.card R : ℝ) with hn
    have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun r _ => abs_nonneg _
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    set M : ℝ := max (∑ r, y₀ r) (n * C₁ / m) + 1 with hM
    refine ⟨M, fun I y hI h0I hy hy0 t htI ht => ?_⟩
    have hsub : Icc 0 t ⊆ I := hI.ordConnected.out h0I htI
    have hnt : ∀ r, 0 ≤ y t r := hnn I y hI h0I hy (by rw [hy0]; exact hy₀) t htI ht
    set z : ℝ → ℝ := fun s => ∑ r, y s r with hz
    have hz0 : z 0 = ∑ r, y₀ r := by
      simp only [hz, hy0]
    -- `‖y t‖ ≤ z t` at the nonnegative vector `y t`, and `z ≤ n ‖y‖` everywhere
    have hnorm_le : ‖y t‖ ≤ z t := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun r _ => hnt r)).2 fun r => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hnt r)]
      exact Finset.single_le_sum (fun r _ => hnt r) (Finset.mem_univ r)
    have hz_le : ∀ s, z s ≤ n * ‖y s‖ := by
      intro s
      calc z s ≤ ∑ _r : R, ‖y s‖ := Finset.sum_le_sum fun r _ =>
            (le_abs_self _).trans ((Real.norm_eq_abs (y s r)).symm.le.trans (norm_le_pi_norm _ r))
        _ = n * ‖y s‖ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    -- the derivative of the energy
    have hzderiv : ∀ s ∈ Icc 0 t,
        HasDerivAt z (y s ⬝ᵥ (LR *ᵥ y s) + c ⬝ᵥ y s) s := by
      intro s hs
      have hs' := HasDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        hasDerivAt_pi.1 (hy s (hsub hs)) r
      convert hs' using 1
      simp only [hfield, Pi.add_apply, dotProduct, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    have hcy : ∀ s, c ⬝ᵥ y s ≤ C₁ * ‖y s‖ := by
      intro s
      calc c ⬝ᵥ y s ≤ ∑ r, |c r| * ‖y s‖ := Finset.sum_le_sum fun r _ =>
            (le_abs_self _).trans (by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                ((Real.norm_eq_abs (y s r)).symm.le.trans (norm_le_pi_norm _ r)) (abs_nonneg _))
        _ = C₁ * ‖y s‖ := by rw [← Finset.sum_mul]
    -- the energy never exceeds `M` on `[0, t]`
    have hzM : z t ≤ M := by
      have hcontz : ContinuousOn z (Icc 0 t) := fun s hs =>
        (hzderiv s hs).continuousAt.continuousWithinAt
      refine image_le_of_deriv_right_lt_deriv_boundary' (f := z) (B := fun _ => M)
        (B' := fun _ => 0) hcontz
        (fun s hs => (hzderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
        (by rw [hz0, hM]; linarith [le_max_left (∑ r, y₀ r) (n * C₁ / m)]) continuousOn_const
        (fun s _ => hasDerivWithinAt_const s _ M) (fun s _ hzs => ?_) ⟨ht, le_rfl⟩
      -- at a time where `z = M`, the energy decreases
      have hMgt : n * C₁ / m < z s := by
        rw [hzs, hM]
        linarith [le_max_right (∑ r, y₀ r) (n * C₁ / m)]
      have hn_pos : 0 < n := by
        rcases hn0.eq_or_lt with h | h
        · exfalso
          have : z s ≤ 0 := by
            have := hz_le s
            rw [← h, zero_mul] at this
            exact this
          have : (0 : ℝ) ≤ n * C₁ / m := div_nonneg (mul_nonneg hn0 hC₁0) hm.le
          linarith
        · exact h
      have hy_big : C₁ / m < ‖y s‖ := by
        have h1 : n * C₁ / m < n * ‖y s‖ := hMgt.trans_le (hz_le s)
        rw [mul_div_assoc] at h1
        exact lt_of_mul_lt_mul_left h1 hn_pos.le
      have hy_pos : 0 < ‖y s‖ := lt_of_le_of_lt (div_nonneg hC₁0 hm.le) hy_big
      have hgap : C₁ < m * ‖y s‖ := by
        rw [div_lt_iff₀ hm] at hy_big
        linarith
      calc y s ⬝ᵥ (LR *ᵥ y s) + c ⬝ᵥ y s ≤ -m * ‖y s‖ ^ 2 + C₁ * ‖y s‖ :=
            add_le_add (hquad _) (hcy s)
        _ < 0 := by nlinarith
    exact hnorm_le.trans hzM

/-- **Rate equation of multiplicatively interacting point processes** (Cardanobile–Rotter).
Let $\mathcal L_R$ be a real matrix over the recurrent units $R$, $\mathcal L_P$ a real matrix
from the Poisson inputs $P$ to $R$, and $i$ the input rates, and consider the rate equation
$\dot y_r = y_r ((\mathcal L_R y)_r + (\mathcal L_P i)_r)$, whose vector field is the
generalized Lotka–Volterra field `lvField (L_P *ᵥ i) L_R`. A solution on an interval $I$ (a
convex set of times, such as $[0, T)$ or $[0, \infty)$) containing $0$ is a function $y$ with this
derivative at every $t \in I$. With no Poisson inputs the equation is the rate equation
$\dot y_a = y_a \sum_{a'} \ell_{aa'} y_{a'}$ of all the units.

1. The positive cone is forward invariant: along every solution on an interval $I \ni 0$, if
   $y(0) \ge 0$ then $y(t) \ge 0$ for all $t \in I$ with $t \ge 0$, and if $y(0) > 0$ then
   $y(t) > 0$ for all such $t$ (coordinatewise). The source's cone is the closed one,
   $\{y \ge 0\}$.
2. A vector $y$ is an equilibrium exactly when, for each $r$, $y_r = 0$ or
   $(\mathcal L_R y + \mathcal L_P i)_r = 0$. If $\mathcal L_R$ is invertible, then
   $-\mathcal L_R^{-1} \mathcal L_P i$ is an equilibrium, and every equilibrium with no zero
   coordinate equals it.
3. If $\mathcal L_R$ is negative definite ($x \cdot \mathcal L_R x < 0$ for $x \ne 0$), then
   for every $y_0 \ge 0$ there is a bound $C$ such that every solution with $y(0) = y_0$, on any
   interval $I \ni 0$, satisfies $\|y(t)\| \le C$ for all $t \in I$ with $t \ge 0$.

As in the source, the network has no transient input (its Assumption 4.2; its Definition 4.1,
read with $a' \ne a$, calls a transient input a unit $a$ with $\ell_{aa'} = 0$ for every unit
$a' \ne a$ and $\ell_{aa} \ne 0$): no recurrent unit $r$ has $\ell_{ra'} = 0$ for every recurrent or
Poisson unit $a' \ne r$ together with $\ell_{rr} \ne 0$. Every recurrent unit inhibits itself,
$(\mathcal L_R)_{rr} < 0$ for every $r$ (its Assumption 4.3), and items 2 and 3 take
$\mathcal L_R$ negative definite, as the source assumes from equation (4.1) on. Assumptions 4.2 and
4.3, and the negative definiteness in item 2, are kept from the source; the proof here does not use
them.

Source: [S. Cardanobile, S. Rotter, *Multiplicatively interacting point processes and
applications to neural modeling* (Definition 2.6 and equation (2.9); §4.1, Definition 4.1,
Assumptions 4.2 and 4.3, equation (4.1) and Propositions 4.4, 4.5 and
4.7)][cardanobile2009multiplicatively]. The source states these results under its Assumptions 4.2
and 4.3, and items 2 and 3 for negative definite $\mathcal L_R$, which it assumes from equation
(4.1) on; the general form, `lvField_cone_equilibria_bounded`, is derived here.
Proposition 4.5 states that for invertible $\mathcal L_R$ the equilibria number $2^{|A|}$; item 2
states instead which vectors are equilibria. Item 3 is stated for nonnegative initial values, which
the source's proof also covers. -/
theorem rateEquation_cone_equilibria_bounded [DecidableEq R] (LR : Matrix R R ℝ)
    (LP : Matrix R P ℝ) (i : P → ℝ)
    (_hnotrans : ¬ ∃ r, (∀ s, s ≠ r → LR r s = 0) ∧ (∀ p, LP r p = 0) ∧ LR r r ≠ 0)
    (_hself : ∀ r, LR r r < 0) :
    (∀ (I : Set ℝ) (y : ℝ → R → ℝ), Convex ℝ I → (0 : ℝ) ∈ I →
      (∀ t ∈ I, HasDerivAt y (lvField (LP *ᵥ i) LR (y t)) t) →
      ((∀ r, 0 ≤ y 0 r) → ∀ t ∈ I, 0 ≤ t → ∀ r, 0 ≤ y t r) ∧
        ((∀ r, 0 < y 0 r) → ∀ t ∈ I, 0 ≤ t → ∀ r, 0 < y t r)) ∧
    ((∀ x : R → ℝ, x ≠ 0 → x ⬝ᵥ (LR *ᵥ x) < 0) →
      ∀ y : R → ℝ, lvField (LP *ᵥ i) LR y = 0 ↔ ∀ r, y r = 0 ∨ (LR *ᵥ y + LP *ᵥ i) r = 0) ∧
    ((∀ x : R → ℝ, x ≠ 0 → x ⬝ᵥ (LR *ᵥ x) < 0) →
      IsUnit LR.det → lvField (LP *ᵥ i) LR (-(LR⁻¹ *ᵥ (LP *ᵥ i))) = 0 ∧
        ∀ y : R → ℝ, (∀ r, y r ≠ 0) → lvField (LP *ᵥ i) LR y = 0 →
          y = -(LR⁻¹ *ᵥ (LP *ᵥ i))) ∧
    ((∀ x : R → ℝ, x ≠ 0 → x ⬝ᵥ (LR *ᵥ x) < 0) →
      ∀ y₀ : R → ℝ, (∀ r, 0 ≤ y₀ r) → ∃ C, ∀ (I : Set ℝ) (y : ℝ → R → ℝ), Convex ℝ I →
        (0 : ℝ) ∈ I → (∀ t ∈ I, HasDerivAt y (lvField (LP *ᵥ i) LR (y t)) t) → y 0 = y₀ →
          ∀ t ∈ I, 0 ≤ t → ‖y t‖ ≤ C) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := lvField_cone_equilibria_bounded LR LP i
  exact ⟨h₁, fun _ => h₂, fun _ => h₃, h₄⟩

end Domains.Biology.Neuroscience.MultiplicativeRateEquation
