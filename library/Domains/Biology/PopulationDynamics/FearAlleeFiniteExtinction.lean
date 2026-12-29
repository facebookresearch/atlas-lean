/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.SublinearExtinction
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ThresholdBarrier
import MathlibExt.Analysis.ODE.ComparisonBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-time extinction in the fear–Allee susceptible–infectious–predator model

The three state variables are susceptible prey, infectious prey and predators. The prescribed
constant-pressure bound is Theorem 6.2 of the preprint; the published article's Theorem 4.1
instead gives a logarithmic bound from an exponentially decaying lower estimate for predators.
Neither estimate asserts finite-time disappearance of the other two populations.
-/

@[expose] public section

open Set Filter
open MathlibExt.Analysis.ODE

namespace FearAlleeSIP

/-- **Parameters of the fear–Allee system.**
The birth rate `b`, capacity `K`, transmission rate `e`, fear factors `k₁,k₂`, attack and
conversion rates `d₀,d₁,d₂,d₃`, and mortalities `a₁,a₂` are strictly positive reals.
The real Allee threshold `L` may have either sign, and the aggregation exponent is `0 < r < 1`.

Sources: K. Antwi-Fordjour and E. M. Takyi, doi:10.3934/mbe.2026104, §2.1, equation (2.1). -/
structure Parameters where
  b : ℝ
  K : ℝ
  e : ℝ
  k₁ : ℝ
  k₂ : ℝ
  d₀ : ℝ
  d₁ : ℝ
  d₂ : ℝ
  d₃ : ℝ
  a₁ : ℝ
  a₂ : ℝ
  L : ℝ
  r : ℝ
  b_pos : 0 < b
  K_pos : 0 < K
  e_pos : 0 < e
  k₁_pos : 0 < k₁
  k₂_pos : 0 < k₂
  d₀_pos : 0 < d₀
  d₁_pos : 0 < d₁
  d₂_pos : 0 < d₂
  d₃_pos : 0 < d₃
  a₁_pos : 0 < a₁
  a₂_pos : 0 < a₂
  r_pos : 0 < r
  r_lt_one : r < 1

/-- **Fear–Allee vector field.**
Fix model parameters (strictly positive rates and capacity, `0 < r < 1`, and real `L`).
For real inputs `(s,i,p)`, set `B = b s(1-(s+i)/K)(s-L)/(1+k₁p)` and `F = e s i/(1+k₂p)`.
The three rates are `B-d₀s^r p-F`, `F-d₁ip-a₁i`, and `d₂s^r p+d₃ip-a₂p`.
On the biological nonnegative orthant the denominators are positive; outside it division is
Lean's totalized real division and `s^r` is its real power.

Sources: K. Antwi-Fordjour and E. M. Takyi, doi:10.3934/mbe.2026104, equation (2.1). -/
noncomputable def rates (q : Parameters) (s i p : ℝ) : ℝ × ℝ × ℝ :=
  let birth := q.b * s / (1 + q.k₁ * p) * (1 - (s + i) / q.K) * (s - q.L)
  let infection := q.e * s * i / (1 + q.k₂ * p)
  (birth - q.d₀ * s ^ q.r * p - infection, infection - q.d₁ * i * p - q.a₁ * i,
    q.d₂ * s ^ q.r * p + q.d₃ * i * p - q.a₂ * p)

/-- **Solution on the nonnegative time axis.**
For model parameters and three real trajectories `S,I,P`, their derivatives within `[0,∞)` at
every `t ≥ 0` are the three components of `rates` evaluated at
`(max (S t) 0, max (I t) 0, max (P t) 0)`. Only a right derivative is required at `t=0`;
negative-time values are unrestricted.
The positive-part extension specifies the otherwise undefined biological field outside the
orthant; it agrees with (2.1) throughout the orthant, including its faces.

Sources: K. Antwi-Fordjour and E. M. Takyi, doi:10.3934/mbe.2026104, equation (2.1);
the positive-part extension off its state space is a convention used here. -/
def IsSolution (q : Parameters) (S I P : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → let v := rates q (max (S t) 0) (max (I t) 0) (max (P t) 0)
    HasDerivWithinAt S v.1 (Ici 0) t ∧ HasDerivWithinAt I v.2.1 (Ici 0) t ∧
      HasDerivWithinAt P v.2.2 (Ici 0) t

-- Apply the two-sided threshold lemma to a linear extension, never to the original curve at 0.
private theorem forward_barrier {x v : ℝ → ℝ} {a b c A : ℝ}
    (hd : ∀ s, 0 ≤ s → HasDerivWithinAt x (v s) (Ici 0) s) (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : x a ≤ c) (hb : ∀ s ∈ Ico a b, c < x s → x s ≤ c + 1 → v s ≤ A * (x s - c)) :
    x b ≤ c := by
  let u := fun s => if 0 ≤ s then x s else x 0 + s • v 0
  have hu (s : ℝ) (hs : 0 ≤ s) : u s = x s := ite_eq_left hs
  have hd' (s : ℝ) (hs : 0 ≤ s) : HasDerivAt u (v s) s :=
    BarrierDissipation.hasDerivAt_extend hd hs
  have h := ThresholdBarrier.le_of_deriv_le_mul_sub (T := b - a) (c := c) (L := A)
    (f := fun s => u (a + s)) (f' := fun s => v (a + s))
    (fun s hs => (hd' (a + s) (add_nonneg ha hs.1)).comp_const_add a s)
    (by simpa only [add_zero, hu a ha] using hx) (fun s hs => by
      simp only [hu (a + s) (add_nonneg ha hs.1)]
      exact hb (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩
  simpa only [add_sub_cancel, hu b (ha.trans hab)] using h

private theorem nonneg_coordinate {x v : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt x (v t) (Ici 0) t)
    (h0 : 0 ≤ x 0) (hz : ∀ t, x t ≤ 0 → v t = 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ x t := by
  have h := forward_barrier (x := fun s => -x s) (c := 0) (A := 0)
    (fun s hs => (hd s hs).neg) le_rfl ht (neg_nonpos.mpr h0)
    (fun s _ hs _ => by simp [hz s (by linarith)])
  simpa using h

/-- **Nonnegative orthant invariance.**
Fix model parameters and a solution of the positive-part extension of (2.1).
Assume `S(0) ≥ 0`.
Assume `I(0) ≥ 0`.
Assume `P(0) ≥ 0`.
At every `t ≥ 0`, all three coordinates are nonnegative.

Sources: K. Antwi-Fordjour and E. M. Takyi, doi:10.3934/mbe.2026104, Theorem 2.1. -/
theorem nonneg {q : Parameters} {S I P : ℝ → ℝ} (h : IsSolution q S I P)
    (hS : 0 ≤ S 0) (hI : 0 ≤ I 0) (hP : 0 ≤ P 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ S t ∧ 0 ≤ I t ∧ 0 ≤ P t := by
  refine ⟨nonneg_coordinate (fun s hs => (h s hs).1) hS ?_ ht,
    nonneg_coordinate (fun s hs => (h s hs).2.1) hI ?_ ht,
    nonneg_coordinate (fun s hs => (h s hs).2.2) hP ?_ ht⟩ <;>
    intro s hs <;> simp [rates, max_eq_right hs, Real.zero_rpow q.r_pos.ne']

private theorem solution_rates {q : Parameters} {S I P : ℝ → ℝ} (h : IsSolution q S I P)
    {t : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ S t ∧ 0 ≤ I t ∧ 0 ≤ P t) :
    HasDerivWithinAt S (rates q (S t) (I t) (P t)).1 (Ici 0) t ∧
    HasDerivWithinAt I (rates q (S t) (I t) (P t)).2.1 (Ici 0) t ∧
    HasDerivWithinAt P (rates q (S t) (I t) (P t)).2.2 (Ici 0) t := by
  simpa only [max_eq_left hp.1, max_eq_left hp.2.1, max_eq_left hp.2.2] using h t ht

private theorem den_pos {k p : ℝ} (hk : 0 < k) (hp : 0 ≤ p) : 0 < 1 + k * p :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk.le hp)

/-- **Finite-time extinction of susceptible prey under sustained predator pressure.**
Fix model parameters and a solution of the positive-part extension of (2.1).
Assume `S(0) > 0`.
Assume `I(0) ≥ 0`.
Assume `P(0) ≥ 0`.
Fix `p₀ > 0`.
For every `t ≥ 0` at which `S` has remained positive on `[0,t]`, assume:
* `S(t) < L`;
* `S(t) + I(t) ≤ K`;
* `P(t) ≥ p₀`.
There is a first zero `0 < T ≤ S(0)^(1-r)/((1-r)d₀p₀)`; `S` is positive on `[0,T)`.
No lower bound on predator density is imposed after that first zero.

Sources: K. Antwi-Fordjour and E. M. Takyi, *Aggregation as a Double-Edged Sword: Fear,
Allee Effects, and Finite-Time Collapse*, arXiv:2606.17586v1, Theorem 6.2;
doi:10.3934/mbe.2026104, equation (2.1). -/
theorem susceptible_first_zero {q : Parameters} {S I P : ℝ → ℝ} (h : IsSolution q S I P)
    (hS : 0 < S 0) (hI : 0 ≤ I 0) (hP : 0 ≤ P 0) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hphase : ∀ t, 0 ≤ t → (∀ s ∈ Icc 0 t, 0 < S s) →
      S t < q.L ∧ S t + I t ≤ q.K ∧ p₀ ≤ P t) :
    ∃ T ∈ Ioc 0 (S 0 ^ (1 - q.r) / ((1 - q.r) * (q.d₀ * p₀))),
      S T = 0 ∧ ∀ s ∈ Ico 0 T, 0 < S s := by
  apply exists_first_zero_of_deriv_le_neg_mul_rpow q.r_lt_one (mul_pos q.d₀_pos hp₀) hS
    (fun t ht => (h t ht).1.continuousWithinAt)
  intro t ht hbefore
  obtain ⟨hs, hi, hp⟩ := nonneg h hS.le hI hP ht.le
  obtain ⟨hL, hK, hfloor⟩ := hphase t ht.le hbefore
  refine ⟨_, (solution_rates h ht.le ⟨hs, hi, hp⟩).1.hasDerivAt (Ici_mem_nhds ht), ?_⟩
  have hb := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (div_nonneg (mul_nonneg q.b_pos.le hs) (den_pos q.k₁_pos hp).le)
      (sub_nonneg.mpr ((div_le_one q.K_pos).2 hK))) (sub_nonpos.mpr hL.le)
  have hf := div_nonneg (mul_nonneg (mul_nonneg q.e_pos.le hs) hi) (den_pos q.k₂_pos hp).le
  have hl := mul_le_mul_of_nonneg_left hfloor (mul_nonneg q.d₀_pos.le (Real.rpow_nonneg hs q.r))
  dsimp [rates]
  linarith only [hb, hf, hl]

private lemma birth_le {q : Parameters} {s i p : ℝ} (hs : 0 ≤ s) (hi : 0 ≤ i)
    (hp : 0 ≤ p) (hL : q.L ≤ 0) :
    q.b * s / (1 + q.k₁ * p) * (1 - (s + i) / q.K) * (s - q.L) ≤
      q.b * s * (s - q.L) * max (1 - s / q.K) 0 := by
  have hden : 1 ≤ 1 + q.k₁ * p := by linarith [mul_nonneg q.k₁_pos.le hp]
  have hlog : 1 - (s + i) / q.K ≤ max (1 - s / q.K) 0 := by
    apply le_trans _ (le_max_left _ _)
    rw [add_div]
    linarith [div_nonneg hi q.K_pos.le]
  have ha := div_nonneg (mul_nonneg q.b_pos.le hs) (den_pos q.k₁_pos hp).le
  have hb := div_le_self (mul_nonneg q.b_pos.le hs) hden
  have hc := mul_le_mul_of_nonneg_left hlog ha
  have hd := mul_le_mul_of_nonneg_right hb (le_max_right (1 - s / q.K) 0)
  calc _ ≤ q.b * s * max (1 - s / q.K) 0 * (s - q.L) :=
             mul_le_mul_of_nonneg_right (hc.trans hd) (sub_nonneg.mpr (hL.trans hs))
       _ = _ := by ring

/-- **Weak-Allee bounds for arbitrary nonnegative initial densities.**
Fix model parameters and a solution of the positive-part extension of (2.1).
Assume `S(0) ≥ 0`.
Assume `I(0) ≥ 0`.
Assume `P(0) ≥ 0`.
Assume `L ≤ 0`.
Assume `d₂ ≤ d₀`.
Assume `d₃ ≤ d₁`.
Let `μ > 0`.
Assume `μ ≤ min(a₁,a₂)`.
At every `t ≥ 0`, `S(t) ≤ B` and `S(t)+I(t)+P(t) ≤ max(S(0)+I(0)+P(0), M/μ)`, where
`B=max(S(0),K)` and `M` is the supremum of `b s(s-L) max(1-s/K,0)+μs` on `[0,B]`.

Sources: derived here from equation (2.1) of K. Antwi-Fordjour and E. M. Takyi,
doi:10.3934/mbe.2026104. Compare arXiv:2606.17586v1, Theorem 2.2; this estimate uses `L≤0`
and does not require the initial prey sum to be below capacity. -/
theorem weakAllee_bounds {q : Parameters} {S I P : ℝ → ℝ} (h : IsSolution q S I P)
    (hS : 0 ≤ S 0) (hI : 0 ≤ I 0) (hP : 0 ≤ P 0) (hL : q.L ≤ 0)
    (h₂ : q.d₂ ≤ q.d₀) (h₃ : q.d₃ ≤ q.d₁) {μ : ℝ} (hμ : 0 < μ)
    (hμa : μ ≤ min q.a₁ q.a₂) {t : ℝ} (ht : 0 ≤ t) :
    let B := max (S 0) q.K
    let M := sSup ((fun s => q.b * s * (s - q.L) * max (1 - s / q.K) 0 + μ * s) '' Icc 0 B)
    S t ≤ B ∧ S t + I t + P t ≤ max (S 0 + I 0 + P 0) (M / μ) := by
  let B := max (S 0) q.K
  let f := fun s => q.b * s * (s - q.L) * max (1 - s / q.K) 0 + μ * s
  let M := sSup (f '' Icc 0 B)
  let C := max (S 0 + I 0 + P 0) (M / μ)
  have posn := fun s (hs : 0 ≤ s) => nonneg h hS hI hP hs
  have eqs := fun s (hs : 0 ≤ s) => solution_rates h hs (posn s hs)
  have hB : ∀ s, 0 ≤ s → S s ≤ B := by
    intro u hu
    refine forward_barrier (A := 0) (fun s hs => (eqs s hs).1) le_rfl hu (le_max_left _ _) ?_
    intro s hs
    have hs := hs.1
    intro hex _
    obtain ⟨h₁, h₂', h₃'⟩ := posn s hs
    have hb := birth_le h₁ h₂' h₃' hL
    have hcap : q.K ≤ S s := (le_max_right _ _).trans hex.le
    rw [max_eq_right (sub_nonpos.mpr ((one_le_div q.K_pos).2 hcap)), mul_zero] at hb
    have hpred := mul_nonneg (mul_nonneg q.d₀_pos.le (Real.rpow_nonneg h₁ q.r)) h₃'
    have hinf := div_nonneg (mul_nonneg (mul_nonneg q.e_pos.le h₁) h₂') (den_pos q.k₂_pos h₃').le
    dsimp [rates]
    linarith only [hb, hpred, hinf]
  refine ⟨hB t ht, ?_⟩
  change S t + I t + P t ≤ C
  have hbd : BddAbove (f '' Icc 0 B) := isCompact_Icc.bddAbove_image (by dsimp [f]; fun_prop)
  refine forward_barrier (x := fun s => S s + I s + P s) (c := C) (A := 0)
    (fun s hs => ((eqs s hs).1.add (eqs s hs).2.1).add (eqs s hs).2.2) le_rfl ht
    (le_max_left _ _) (fun s hs hc _ => ?_)
  have hs := hs.1
  obtain ⟨h₁, h₂', h₃'⟩ := posn s hs
  have hm : f (S s) ≤ M := le_csSup hbd ⟨S s, ⟨h₁, hB s hs⟩, rfl⟩
  have hsum : M ≤ (S s + I s + P s) * μ :=
    (div_le_iff₀ hμ).1 ((le_max_right _ _).trans hc.le)
  have hd := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (Real.rpow_nonneg h₁ q.r) h₃')
  have he := mul_le_mul_of_nonneg_right h₃ (mul_nonneg h₂' h₃')
  have hi := mul_le_mul_of_nonneg_right (hμa.trans (min_le_left _ _)) h₂'
  have hp := mul_le_mul_of_nonneg_right (hμa.trans (min_le_right _ _)) h₃'
  dsimp [rates, f] at hm ⊢
  linarith only [birth_le h₁ h₂' h₃' hL, hm, hsum, hd, he, hi, hp]

/-- **Susceptible-only equilibria.**
For model parameters and any real `s`, the point `(s,0,0)` has zero vector field if and only
if `s=0`, `s=K`, or `s=L`. This algebraic classification imposes no feasibility restriction.

Sources: the all-real root classification is derived here from equation (2.1) of
K. Antwi-Fordjour and E. M. Takyi, doi:10.3934/mbe.2026104. Section 3.1 lists E₀–E₂ and
requires `0 < L ≤ K` for biological feasibility of E₂; at `L=K` it coincides with E₁. -/
theorem susceptibleAxis_equilibria (q : Parameters) (s : ℝ) :
    rates q s 0 0 = (0, 0, 0) ↔ s = 0 ∨ s = q.K ∨ s = q.L := by
  have hk : 1 - s / q.K = 0 ↔ s = q.K := by
    constructor
    · intro h
      exact (div_eq_one_iff_eq q.K_pos.ne').1 (by linarith)
    · rintro rfl
      simp [q.K_pos.ne']
  simp [rates, mul_eq_zero, q.b_pos.ne', hk, sub_eq_zero, or_assoc]

/-- **Nullclines for equilibria off the susceptible-only axis.**
Fix model parameters and real `s,i,p`.
Assume `p ≥ 0`.
All three rates vanish precisely when birth equals the two susceptible losses,
`i=0` or `s=(d₁p+a₁)(1+k₂p)/e`, and `p=0` or `s^r=(a₂-d₃i)/d₂`.
This includes the predator-free, infectious-free and coexistence cases without dividing by a
population that may vanish.

Sources: K. Antwi-Fordjour and E. M. Takyi, doi:10.3934/mbe.2026104, equations (3.1)–(3.3);
the factorized characterization is derived here. -/
theorem equilibrium_iff (q : Parameters) (s i p : ℝ) (hp : 0 ≤ p) :
    rates q s i p = (0, 0, 0) ↔
      q.b * s / (1 + q.k₁ * p) * (1 - (s + i) / q.K) * (s - q.L) =
        q.d₀ * s ^ q.r * p + q.e * s * i / (1 + q.k₂ * p) ∧
      (i = 0 ∨ s = (q.d₁ * p + q.a₁) * (1 + q.k₂ * p) / q.e) ∧
      (p = 0 ∨ s ^ q.r = (q.a₂ - q.d₃ * i) / q.d₂) := by
  have hd := (den_pos q.k₂_pos hp).ne'
  simp only [rates, Prod.mk.injEq]
  apply and_congr
  · constructor <;> intro h <;> linarith only [h]
  apply and_congr
  · rw [eq_div_iff q.e_pos.ne']
    have heq : q.e * s * i / (1 + q.k₂ * p) - q.d₁ * i * p - q.a₁ * i =
        i * (q.e * s / (1 + q.k₂ * p) - (q.d₁ * p + q.a₁)) := by ring
    rw [heq, mul_eq_zero, sub_eq_zero, div_eq_iff hd, mul_comm q.e s]
  · rw [eq_div_iff q.d₂_pos.ne']
    have heq : q.d₂ * s ^ q.r * p + q.d₃ * i * p - q.a₂ * p =
        p * (s ^ q.r * q.d₂ - (q.a₂ - q.d₃ * i)) := by ring
    rw [heq, mul_eq_zero, sub_eq_zero]

private theorem absorbed {q : Parameters} {S I P : ℝ → ℝ} (h : IsSolution q S I P)
    (hn : ∀ t, 0 ≤ t → 0 ≤ S t ∧ 0 ≤ I t ∧ 0 ≤ P t) {T t : ℝ} (hT : 0 ≤ T)
    (hz : S T = 0) (ht : T ≤ t) : S t = 0 := by
  let g := fun s => q.b / (1 + q.k₁ * P s) * (1 - (S s + I s) / q.K) * (S s - q.L)
  have eqs := fun s (hs : 0 ≤ s) => solution_rates h hs (hn s hs)
  have hSc : ContinuousOn S (Icc T t) := fun s hs =>
    (eqs s (hT.trans hs.1)).1.continuousWithinAt.mono (fun _ hu => hT.trans hu.1)
  have hIc : ContinuousOn I (Icc T t) := fun s hs =>
    (eqs s (hT.trans hs.1)).2.1.continuousWithinAt.mono (fun _ hu => hT.trans hu.1)
  have hPc : ContinuousOn P (Icc T t) := fun s hs =>
    (eqs s (hT.trans hs.1)).2.2.continuousWithinAt.mono (fun _ hu => hT.trans hu.1)
  have hden : ∀ s ∈ Icc T t, 1 + q.k₁ * P s ≠ 0 := fun s hs =>
    (den_pos q.k₁_pos (hn s (hT.trans hs.1)).2.2).ne'
  have hgc : ContinuousOn g (Icc T t) := by dsimp [g]; fun_prop (disch := assumption)
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image hgc
  apply le_antisymm _ (hn t (hT.trans ht)).1
  refine forward_barrier (c := 0) (A := A) (fun s hs => (eqs s hs).1) hT ht hz.le ?_
  intro s hs _ _
  obtain ⟨hsn, hin, hpn⟩ := hn s (hT.trans hs.1)
  have hcomp := mul_le_mul_of_nonneg_right (hA (mem_image_of_mem g (Ico_subset_Icc_self hs))) hsn
  have hp := mul_nonneg (mul_nonneg q.d₀_pos.le (Real.rpow_nonneg hsn q.r)) hpn
  have hi := div_nonneg (mul_nonneg (mul_nonneg q.e_pos.le hsn) hin) (den_pos q.k₂_pos hpn).le
  dsimp [rates, g] at hcomp ⊢
  simp only [div_eq_mul_inv] at hcomp hi ⊢
  linarith only [hcomp, hi, hp]

/-- **Cascade after susceptible extinction.**
Fix model parameters and a solution of the positive-part extension of (2.1).
Assume `S(0) ≥ 0`.
Assume `I(0) ≥ 0`.
Assume `P(0) ≥ 0`.
Let `T ≥ 0`.
Suppose `S(T)=0`.
Then `S(t)=0` for every `t≥T`, while both `I(t)` and `P(t)` tend to zero as `t→∞`.
These last two limits are asymptotic, not assertions of finite-time extinction.

Sources: K. Antwi-Fordjour and E. M. Takyi, doi:10.3934/mbe.2026104, Theorem 4.1,
post-extinction dynamics (4.6) and the following predator estimate. -/
theorem cascade_after_first_zero {q : Parameters} {S I P : ℝ → ℝ} (h : IsSolution q S I P)
    (hS : 0 ≤ S 0) (hI : 0 ≤ I 0) (hP : 0 ≤ P 0) {T : ℝ} (hT : 0 ≤ T) (hz : S T = 0) :
    (∀ t, T ≤ t → S t = 0) ∧ Tendsto I atTop (nhds 0) ∧ Tendsto P atTop (nhds 0) := by
  have hn := fun s (hs : 0 ≤ s) => nonneg h hS hI hP hs
  have he := fun t (ht : T ≤ t) => absorbed h hn hT hz ht
  have eqs := fun t (ht : T ≤ t) => solution_rates h (hT.trans ht) (hn t (hT.trans ht))
  have hlim : Tendsto I atTop (nhds 0) := by
    apply ComparisonBounds.tendsto_zero_of_decay (T := T + 1)
      (a := fun t => q.d₁ * P t + q.a₁) q.a₁_pos
    · intro t ht
      have hTt : T ≤ t := by linarith
      apply ((eqs t hTt).2.1.hasDerivAt (Ici_mem_nhds (by linarith))).congr_deriv
      simp [rates, he t hTt]
      ring
    · intro t ht
      linarith [mul_nonneg q.d₁_pos.le (hn t (by linarith)).2.2]
  refine ⟨he, hlim, ?_⟩
  have hδ : 0 < q.a₂ / (2 * q.d₃) := div_pos q.a₂_pos (by linarith [q.d₃_pos])
  obtain ⟨u, hu⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  apply ComparisonBounds.tendsto_zero_of_decay (T := max (T + 1) u)
    (a := fun t => q.a₂ - q.d₃ * I t) (show 0 < q.a₂ / 2 by linarith [q.a₂_pos])
  · intro t ht
    have ht1 := (le_max_left (T + 1) u).trans ht
    have ht' : T ≤ t := by linarith
    apply ((eqs t ht').2.2.hasDerivAt (Ici_mem_nhds (by linarith))).congr_deriv
    simp [rates, he t ht', Real.zero_rpow q.r_pos.ne']
    ring
  · intro t ht
    have hx := (lt_div_iff₀ (show 0 < 2 * q.d₃ by linarith [q.d₃_pos])).1
      (hu t ((le_max_right (T + 1) u).trans ht))
    linarith only [hx]

/-- **An unbounded solution on the predator-free face.**
Fix model parameters.
Suppose `L=K+Ke/b`.
Suppose `eK>a₁`.
Choose `i₀>0`.
The trajectories `S(t)=K`, `I(t)=i₀ exp((eK-a₁)t)`, `P(t)=0` solve the system, and `I`
tends to infinity. Thus the weak-Allee bound cannot in general be extended to strong Allee
effects and arbitrary nonnegative initial data. The initial prey sum here exceeds capacity.

Sources: derived here from K. Antwi-Fordjour and E. M. Takyi, doi:10.3934/mbe.2026104,
equation (2.1); the example is outside the initial-data hypothesis of published Theorem 2.2. -/
theorem unbounded_predatorFree_solution (q : Parameters) (hL : q.L = q.K + q.K * q.e / q.b)
    (hg : q.a₁ < q.e * q.K) {i₀ : ℝ} (hi : 0 < i₀) :
    let I := fun t => i₀ * Real.exp ((q.e * q.K - q.a₁) * t)
    IsSolution q (fun _ => q.K) I (fun _ => 0) ∧ Tendsto I atTop atTop := by
  let g := q.e * q.K - q.a₁
  let I := fun t => i₀ * Real.exp (g * t)
  have hI (t : ℝ) : 0 < I t := mul_pos hi (Real.exp_pos _)
  constructor
  · intro t _
    apply And.imp HasDerivAt.hasDerivWithinAt
      (And.imp HasDerivAt.hasDerivWithinAt HasDerivAt.hasDerivWithinAt)
    change HasDerivAt (fun _ : ℝ => q.K) (rates q (max q.K 0) (max (I t) 0) (max 0 0)).1 t ∧
      HasDerivAt I (rates q (max q.K 0) (max (I t) 0) (max 0 0)).2.1 t ∧
      HasDerivAt (fun _ : ℝ => 0) (rates q (max q.K 0) (max (I t) 0) (max 0 0)).2.2 t
    simp only [max_eq_left q.K_pos.le, max_eq_left (hI t).le, max_self, rates, mul_zero,
      add_zero, div_one, sub_zero]
    refine ⟨(hasDerivAt_const t q.K).congr_deriv ?_, ?_, (hasDerivAt_const t 0).congr_deriv ?_⟩
    · rw [hL]
      field_simp [q.K_pos.ne', q.b_pos.ne']
      ring
    · apply ((((hasDerivAt_id t).const_mul g).exp).const_mul i₀).congr_deriv
      dsimp [I, g]
      ring
    · ring
  · exact (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr hg))).const_mul_atTop hi

end FearAlleeSIP
