/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Holt–Lawton host–parasitoid model

In the Holt–Lawton model, $k$ host species with densities $x_1, \dots, x_k \ge 0$ share a
parasitoid with density $y \ge 0$. In generation $t$, a host of species $i$ escapes parasitism
with probability $e^{-a_i(t) y(t)}$, escapers produce $R_i(t)$ offspring, every parasitized host
yields one parasitoid, and $I(t)$ parasitoids immigrate. This module defines one generation of the
model, its trajectories for given parameter sequences, and the invariant measures of the model
whose parameters are drawn afresh, from one law, in every generation. It proves that the model is
dissipative: if the fecundities, attack rates and immigrations take values in intervals
$[\underline R, \bar R]$, $[\underline a, \bar a]$ and $[\underline I, \bar I]$ with
$\underline R, \underline a, \underline I > 0$, then every trajectory from a state with nonnegative
densities lies, from generation $4$ on, in one compact set that depends only on these intervals.

Source: as defined on the repository page
[Stochastic persistence of a host in the Holt–Lawton parasitoid model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/ecological-interactions-harvesting-and-resilience/stochastic-holt-lawton-apparent-competition/stochastic-persistence-of-a-host-in-the-holt-lawton-parasitoid-model.md),
which credits [S. J. Schreiber, *The $P^*$ rule in the stochastic Holt–Lawton model of apparent
competition* (Section 2)][schreiber2020rule] (not read; unverified).
-/

namespace Domains.Biology.Ecology.HoltLawtonParasitoid

open MeasureTheory Real

public section

/-- **One generation of the Holt–Lawton host–parasitoid model.** For $k$ host species with
fecundities $R_i$ and attack rates $a_i$, parasitoid immigration $I$, host densities $x_i$ and
parasitoid density $y$, the next host densities $x_i'$ and parasitoid density $y'$ are

$$x_i' = R_i\, x_i\, e^{-a_i y}, \qquad y' = \sum_{i=1}^k x_i \bigl(1 - e^{-a_i y}\bigr) + I.$$

Source: as defined on the repository page
[Stochastic persistence of a host in the Holt–Lawton parasitoid model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/ecological-interactions-harvesting-and-resilience/stochastic-holt-lawton-apparent-competition/stochastic-persistence-of-a-host-in-the-holt-lawton-parasitoid-model.md),
which credits [S. J. Schreiber, *The $P^*$ rule in the stochastic Holt–Lawton model of apparent
competition* (Section 2)][schreiber2020rule] (not read; unverified). -/
noncomputable def step {k : ℕ} (R a : Fin k → ℝ) (I : ℝ) (z : (Fin k → ℝ) × ℝ) :
    (Fin k → ℝ) × ℝ :=
  (fun i => R i * z.1 i * exp (-(a i * z.2)), ∑ i, z.1 i * (1 - exp (-(a i * z.2))) + I)

/-- **Trajectories of the Holt–Lawton model.** For sequences of fecundities $R(t)$, attack rates
$a(t)$ and immigrations $I(t)$, $t = 0, 1, \dots$, and an initial state $z_0$, the state in
generation $t$: the state in generation $t + 1$ is obtained from the state in generation $t$ by one
generation of the model with the parameters $R(t)$, $a(t)$ and $I(t)$.

Source: as defined on the repository page
[Stochastic persistence of a host in the Holt–Lawton parasitoid model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/ecological-interactions-harvesting-and-resilience/stochastic-holt-lawton-apparent-competition/stochastic-persistence-of-a-host-in-the-holt-lawton-parasitoid-model.md),
which credits [S. J. Schreiber, *The $P^*$ rule in the stochastic Holt–Lawton model of apparent
competition* (Section 2)][schreiber2020rule] (not read; unverified). -/
noncomputable def traj {k : ℕ} (R a : ℕ → Fin k → ℝ) (I : ℕ → ℝ) (z₀ : (Fin k → ℝ) × ℝ) :
    ℕ → (Fin k → ℝ) × ℝ
  | 0 => z₀
  | t + 1 => step (R t) (a t) (I t) (traj R a I z₀ t)

theorem step_apply {k : ℕ} (R a : Fin k → ℝ) (I : ℝ) (z : (Fin k → ℝ) × ℝ) :
    step R a I z =
      (fun i => R i * z.1 i * exp (-(a i * z.2)), ∑ i, z.1 i * (1 - exp (-(a i * z.2))) + I) := by
  rw [step]

theorem traj_zero {k : ℕ} (R a : ℕ → Fin k → ℝ) (I : ℕ → ℝ) (z₀ : (Fin k → ℝ) × ℝ) :
    traj R a I z₀ 0 = z₀ := by
  rw [traj]

theorem traj_succ {k : ℕ} (R a : ℕ → Fin k → ℝ) (I : ℕ → ℝ) (z₀ : (Fin k → ℝ) × ℝ) (t : ℕ) :
    traj R a I z₀ (t + 1) = step (R t) (a t) (I t) (traj R a I z₀ t) := by
  rw [traj]

/-- **Invariant measures of the Holt–Lawton model.** Let $\nu$ be a law of the parameters
$(R, a, I)$ of one generation, drawn independently in every generation. A measure $\mu$ on the
states is invariant if, for a state drawn from $\mu$ and independent parameters drawn from $\nu$,
the next state again has law $\mu$: the image of $\mu \otimes \nu$ under one generation of the
model is $\mu$.

This measure-theoretic form of the invariant probability measures of the page is introduced
here.

Source: as defined on the repository page
[Stochastic persistence of a host in the Holt–Lawton parasitoid model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/ecological-interactions-harvesting-and-resilience/stochastic-holt-lawton-apparent-competition/stochastic-persistence-of-a-host-in-the-holt-lawton-parasitoid-model.md),
which credits [S. J. Schreiber, *The $P^*$ rule in the stochastic Holt–Lawton model of apparent
competition* (Theorem 3.1)][schreiber2020rule] (not read; unverified). -/
def IsInvariant {k : ℕ} (ν : Measure ((Fin k → ℝ) × (Fin k → ℝ) × ℝ))
    (μ : Measure ((Fin k → ℝ) × ℝ)) : Prop :=
  (μ.prod ν).map (fun p => step p.2.1 p.2.2.1 p.2.2.2 p.1) = μ

theorem isInvariant_iff {k : ℕ} (ν : Measure ((Fin k → ℝ) × (Fin k → ℝ) × ℝ))
    (μ : Measure ((Fin k → ℝ) × ℝ)) :
    IsInvariant ν μ ↔ (μ.prod ν).map (fun p => step p.2.1 p.2.2.1 p.2.2.2 p.1) = μ :=
  Iff.rfl

end

/-- **Dissipativity of the Holt–Lawton model.** Let $\underline R > 0$, $\underline a > 0$ and
$\underline I > 0$. There is a compact set $\mathcal S \subseteq [0, \infty)^k \times
[\underline I, \infty)$ such that for all sequences of fecundities
$R_i(t) \in [\underline R, \bar R]$, attack rates $a_i(t) \in [\underline a, \bar a]$ and
immigrations $I(t) \in [\underline I, \bar I]$, and every initial state with nonnegative
densities, the state of the model lies in $\mathcal S$ in every generation $t \ge 4$.

Source: Derived here from the repository page
[Stochastic persistence of a host in the Holt–Lawton parasitoid model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/ecological-interactions-harvesting-and-resilience/stochastic-holt-lawton-apparent-competition/stochastic-persistence-of-a-host-in-the-holt-lawton-parasitoid-model.md),
which states it for random parameters, each family independent and identically distributed in
$t$, and credits [S. J. Schreiber, *The $P^*$ rule in the stochastic Holt–Lawton model of apparent
competition* (Proposition 1)][schreiber2020rule] (not read; unverified). -/
public theorem exists_isCompact_traj_mem {k : ℕ} {Rlo Rhi alo ahi Ilo Ihi : ℝ} (hR : 0 < Rlo)
    (ha : 0 < alo) (hI : 0 < Ilo) :
    ∃ S : Set ((Fin k → ℝ) × ℝ), IsCompact S ∧ S ⊆ {z | (∀ i, 0 ≤ z.1 i) ∧ Ilo ≤ z.2} ∧
      ∀ (R a : ℕ → Fin k → ℝ) (I : ℕ → ℝ), (∀ t i, R t i ∈ Set.Icc Rlo Rhi) →
        (∀ t i, a t i ∈ Set.Icc alo ahi) → (∀ t, I t ∈ Set.Icc Ilo Ihi) →
        ∀ z₀ : (Fin k → ℝ) × ℝ, (∀ i, 0 ≤ z₀.1 i) → 0 ≤ z₀.2 →
          ∀ t, 4 ≤ t → traj R a I z₀ t ∈ S := by
  set c := 1 - exp (-(alo * Ilo)) with hc
  have hc0 : 0 < c := by
    rw [hc, sub_pos, exp_lt_one_iff, neg_lt_zero]
    positivity
  set X := Rhi ^ 2 * (exp (-1) / (alo * c)) with hX
  set Y := k * X + Ihi with hY
  refine ⟨(Set.univ.pi fun _ => Set.Icc 0 X) ×ˢ Set.Icc Ilo Y,
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc, ?_, ?_⟩
  · rintro z ⟨hz1, hz2⟩
    exact ⟨fun i => (hz1 i (Set.mem_univ i)).1, hz2.1⟩
  intro R a I hRb hab hIb z₀ hx₀ hy₀
  set x : ℕ → Fin k → ℝ := fun t => (traj R a I z₀ t).1 with hxdef
  set y : ℕ → ℝ := fun t => (traj R a I z₀ t).2 with hydef
  have hxs : ∀ t i, x (t + 1) i = R t i * x t i * exp (-(a t i * y t)) := fun t i => rfl
  have hys : ∀ t, y (t + 1) = ∑ i, x t i * (1 - exp (-(a t i * y t))) + I t := fun t => rfl
  -- nonnegativity
  have hnn : ∀ t, (∀ i, 0 ≤ x t i) ∧ 0 ≤ y t := by
    intro t
    induction t with
    | zero => exact ⟨hx₀, hy₀⟩
    | succ t ih =>
      have hay : ∀ i, 0 ≤ a t i * y t := fun i => mul_nonneg (ha.le.trans (hab t i).1) ih.2
      refine ⟨fun i => ?_, ?_⟩
      · rw [hxs]
        exact mul_nonneg (mul_nonneg (hR.le.trans (hRb t i).1) (ih.1 i)) (exp_pos _).le
      · rw [hys]
        refine add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ih.1 i) ?_)
          (hI.le.trans (hIb t).1)
        rw [sub_nonneg, exp_le_one_iff, neg_nonpos]
        exact hay i
  -- the parasitoid density is at least `Ilo` from generation 1 on
  have hterm : ∀ t i, 0 ≤ x t i * (1 - exp (-(a t i * y t))) := by
    intro t i
    refine mul_nonneg ((hnn t).1 i) ?_
    rw [sub_nonneg, exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (ha.le.trans (hab t i).1) (hnn t).2
  have hylo : ∀ t, Ilo ≤ y (t + 1) := by
    intro t
    rw [hys]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm t i, (hIb t).1]
  -- one generation multiplies a host density by at most `Rhi`
  have hxle : ∀ t i, x (t + 1) i ≤ Rhi * x t i := by
    intro t i
    rw [hxs]
    have h1 : exp (-(a t i * y t)) ≤ 1 := by
      rw [exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (ha.le.trans (hab t i).1) (hnn t).2
    calc R t i * x t i * exp (-(a t i * y t)) ≤ R t i * x t i * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (hR.le.trans (hRb t i).1) ((hnn t).1 i))
      _ ≤ Rhi * x t i := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (hRb t i).2 ((hnn t).1 i)
  -- from generation 1 on, the next parasitoid density is at least `c` times each host density
  have hyge : ∀ t i, c * x (t + 1) i ≤ y (t + 2) := by
    intro t i
    have hsingle : x (t + 1) i * (1 - exp (-(a (t + 1) i * y (t + 1)))) ≤ y (t + 2) := by
      rw [hys (t + 1)]
      have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hterm (t + 1) j)
        (Finset.mem_univ i)
      linarith [(hIb (t + 1)).1]
    have hcle : c ≤ 1 - exp (-(a (t + 1) i * y (t + 1))) := by
      rw [hc]
      have : alo * Ilo ≤ a (t + 1) i * y (t + 1) :=
        mul_le_mul (hab (t + 1) i).1 (hylo t) hI.le (ha.le.trans (hab (t + 1) i).1)
      have := exp_le_exp.2 (neg_le_neg this)
      linarith
    calc c * x (t + 1) i ≤ (1 - exp (-(a (t + 1) i * y (t + 1)))) * x (t + 1) i :=
          mul_le_mul_of_nonneg_right hcle ((hnn (t + 1)).1 i)
      _ ≤ y (t + 2) := by linarith
  -- host densities are at most `X` from generation 3 on
  have hxX : ∀ t i, x (t + 3) i ≤ X := by
    intro t i
    have hRhi : 0 ≤ Rhi := hR.le.trans ((hRb 0 i).1.trans (hRb 0 i).2)
    have h1 : x (t + 3) i ≤ Rhi * x (t + 2) i * exp (-(alo * y (t + 2))) := by
      rw [hxs]
      have hle : exp (-(a (t + 2) i * y (t + 2))) ≤ exp (-(alo * y (t + 2))) := by
        rw [exp_le_exp, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_right (hab (t + 2) i).1 (hnn (t + 2)).2
      calc R (t + 2) i * x (t + 2) i * exp (-(a (t + 2) i * y (t + 2)))
          ≤ Rhi * x (t + 2) i * exp (-(a (t + 2) i * y (t + 2))) := by
            gcongr
            · exact (hnn (t + 2)).1 i
            · exact (hRb (t + 2) i).2
        _ ≤ Rhi * x (t + 2) i * exp (-(alo * y (t + 2))) := by
            gcongr
            exact mul_nonneg hRhi ((hnn (t + 2)).1 i)
    have h2 : exp (-(alo * y (t + 2))) ≤ exp (-(alo * c * x (t + 1) i)) := by
      rw [exp_le_exp, neg_le_neg_iff, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hyge t i) ha.le
    have h3 : x (t + 1) i * exp (-(alo * c * x (t + 1) i)) ≤ exp (-1) / (alo * c) := by
      rw [le_div_iff₀ (mul_pos ha hc0)]
      linarith [mul_exp_neg_le_exp_neg_one (alo * c * x (t + 1) i)]
    calc x (t + 3) i ≤ Rhi * x (t + 2) i * exp (-(alo * y (t + 2))) := h1
      _ ≤ Rhi * (Rhi * x (t + 1) i) * exp (-(alo * c * x (t + 1) i)) := by
          refine mul_le_mul ?_ h2 (exp_pos _).le
            (mul_nonneg hRhi (mul_nonneg hRhi ((hnn (t + 1)).1 i)))
          exact mul_le_mul_of_nonneg_left (hxle (t + 1) i) hRhi
      _ = Rhi ^ 2 * (x (t + 1) i * exp (-(alo * c * x (t + 1) i))) := by ring
      _ ≤ X := by rw [hX]; gcongr
  intro t ht
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
  refine ⟨fun i _ => ⟨(hnn (s + 4)).1 i, hxX (s + 1) i⟩, hylo (s + 3), ?_⟩
  change y (s + 3 + 1) ≤ Y
  rw [hys, hY]
  have hsum : ∑ i, x (s + 3) i * (1 - exp (-(a (s + 3) i * y (s + 3)))) ≤ ∑ _i : Fin k, X := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : 1 - exp (-(a (s + 3) i * y (s + 3))) ≤ 1 := by
      linarith [exp_pos (-(a (s + 3) i * y (s + 3)))]
    calc x (s + 3) i * (1 - exp (-(a (s + 3) i * y (s + 3)))) ≤ x (s + 3) i * 1 :=
          mul_le_mul_of_nonneg_left h1 ((hnn (s + 3)).1 i)
      _ ≤ X := by rw [mul_one]; exact hxX s i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith [(hIb (s + 3)).2]

end Domains.Biology.Ecology.HoltLawtonParasitoid
