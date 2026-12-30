/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Labor.TelephoneLineMatching
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The telephone-line matching rate

For the telephone-line matching process of M. Stevens, "New microfoundations for the aggregate
matching function", International Economic Review 48(3) (2007), 847–868,
`Process.matchingRate_steadyState` shows that the steady state is unique, with waiting share
`γ v / (α u + γ v)`, and that the matching rate there is `p α u γ v / (α u + γ v)`.
`matchingFunction_concave_constantReturns` shows that the contact function
`Φ(a, b) = a b / (a + b)` (the helper `contactFunction`) is strictly increasing and concave in
each argument and homogeneous of degree one, that the matching rate `p Φ(α u, γ v)` is strictly
increasing and concave in each of `u`, `v`, `α` and `γ` with constant returns to scale in `(u, v)`,
and its limits.

In each variable, with the others fixed, these functions have the form `A - B / (x + M)` with
`B > 0` and `M ≥ 0` on `x > 0`, which is strictly increasing, concave (as `x ↦ (x + M)⁻¹` is
convex) and tends to `A` at infinity.
-/

@[expose] public section

open Set Filter Topology

namespace Domains.Economics.Labor.TelephoneLineMatching

noncomputable section

-- The contact function `Φ(a, b) = a b / (a + b)`: the contact rate at the steady state is
-- `Φ(α u, γ v)`.
def contactFunction (a b : ℝ) : ℝ := a * b / (a + b)

/-! ### The steady state -/

/-- **The telephone-line matching rate.** In a telephone-line matching process with $u$ unemployed
workers, $v$ vacancies, application rate $\alpha$, processing rate $\gamma$ and match probability
$p$, the steady state is unique, with waiting share

$$\frac{v_0}{v} = \frac{\gamma v}{\alpha u + \gamma v},$$

and the matching rate at it is

$$m(u, v) = p\, \frac{\alpha u\, \gamma v}{\alpha u + \gamma v}.$$

Source's version: Stevens equates the inflow $\alpha u v_0 / v$ of applications into processing
with the outflow $\gamma (v - v_0)$ from it, which gives the share (17), and calls the resulting
rate of meetings $\alpha u \gamma v / (\alpha u + \gamma v)$, (18), the matching rate. Here a
meeting becomes a match with probability $p$, and the matching rate is $p$ times (18).

Source: derived here, for equations (17) and (18) of M. Stevens, "New microfoundations for the
aggregate matching function", International Economic Review 48(3) (2007), 847–868, numbering of
University of Oxford Department of Economics Discussion Paper 95 (2002) (the version read):
Section 3 (p. 10), which are stated there for the rate of meetings, without the match
probability $p$. -/
theorem Process.matchingRate_steadyState (P : Process) :
    (∃! v₀, P.IsSteadyState v₀) ∧
      ∀ v₀, P.IsSteadyState v₀ →
        v₀ / P.v = P.γ * P.v / (P.α * P.u + P.γ * P.v) ∧
        P.matchingRate v₀ = P.p * (P.α * P.u * (P.γ * P.v)) / (P.α * P.u + P.γ * P.v) := by
  have hu := P.u_pos
  have hv := P.v_pos
  have hα := P.α_pos
  have hγ := P.γ_pos
  have hv0 : P.v ≠ 0 := hv.ne'
  have hD : 0 < P.α * P.u + P.γ * P.v := by positivity
  -- every steady state is `γ v² / (α u + γ v)`
  have hsol : ∀ v₀, P.IsSteadyState v₀ → v₀ = P.γ * P.v ^ 2 / (P.α * P.u + P.γ * P.v) := by
    intro v₀ hv₀
    obtain ⟨-, -, h⟩ := hv₀
    simp only [arrivalRate] at h
    field_simp at h
    rw [eq_div_iff hD.ne']
    linear_combination -h
  refine ⟨⟨P.γ * P.v ^ 2 / (P.α * P.u + P.γ * P.v), ?_, fun w hw => hsol w hw⟩,
    fun v₀ hv₀ => ?_⟩
  · refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ hD]
      nlinarith [mul_pos (mul_pos hα hu) hv]
    · simp only [arrivalRate]
      field_simp
      ring
  · rw [hsol v₀ hv₀]
    refine ⟨?_, ?_⟩
    · field_simp
    · simp only [matchingRate]
      field_simp

/-! ### The contact function -/

section ContactFunction

private theorem contactFunction_comm (a b : ℝ) : contactFunction a b = contactFunction b a := by
  unfold contactFunction
  rw [mul_comm, add_comm]

-- In its first argument, scaled by `k > 0`, the contact function is `c - c² / k / (x + c / k)`.
private theorem contactFunction_scaled {k c x : ℝ} (hk : 0 < k) (hc : 0 < c) (hx : 0 < x) :
    contactFunction (k * x) c = c - c ^ 2 / k / (x + c / k) := by
  unfold contactFunction
  have h1 : k * x + c ≠ 0 := by positivity
  have h2 : x + c / k ≠ 0 := by positivity
  field_simp
  ring

-- `x ↦ A - B / (x + M)` is strictly increasing on `x > 0` when `B > 0` and `M ≥ 0`.
private theorem strictMonoOn_sub_div {A B M : ℝ} (hB : 0 < B) (hM : 0 ≤ M) :
    StrictMonoOn (fun x => A - B / (x + M)) (Ioi 0) := by
  intro x hx y _ hxy
  have hx' : 0 < x + M := by linarith [hx.out]
  have : B / (y + M) < B / (x + M) := div_lt_div_of_pos_left hB hx' (by linarith)
  simp only
  linarith

-- `x ↦ A - B / (x + M)` is concave on `x > 0` when `B ≥ 0` and `M ≥ 0`.
private theorem concaveOn_sub_div {A B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ConcaveOn ℝ (Ioi 0) (fun x => A - B / (x + M)) := by
  have h1 : ConvexOn ℝ (Ioi 0) fun x : ℝ => x ^ (-1 : ℤ) := convexOn_zpow (-1)
  have h2 : ConvexOn ℝ (Ioi 0) fun x : ℝ => (M + x) ^ (-1 : ℤ) :=
    (h1.translate_right M).subset (fun x hx => by
      simp only [mem_preimage, mem_Ioi] at hx ⊢
      linarith) (convex_Ioi 0)
  have h3 := ((h2.smul hB).neg).add (concaveOn_const A (convex_Ioi 0))
  refine h3.congr fun x _ => ?_
  simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul, zpow_neg_one]
  rw [div_eq_mul_inv, add_comm x M]
  ring

-- `x ↦ A - B / (x + M)` tends to `A` at infinity.
private theorem tendsto_sub_div_atTop (A B M : ℝ) :
    Tendsto (fun x => A - B / (x + M)) atTop (𝓝 A) := by
  have h : Tendsto (fun x : ℝ => B / (x + M)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ M tendsto_id)
  simpa using tendsto_const_nhds.sub h

-- The contact function is homogeneous of degree one.
private theorem contactFunction_smul {t a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    contactFunction (t * a) (t * b) = t * contactFunction a b := by
  unfold contactFunction
  have h1 : a + b ≠ 0 := by positivity
  have h2 : t * a + t * b ≠ 0 := by positivity
  field_simp

-- The matching rate in one variable `x > 0`, scaled by `k > 0`, with the contact function's other
-- argument `c > 0`: the form `A - B / (x + M)`.
private theorem mul_contactFunction_scaled (K : ℝ) {k c x : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hx : 0 < x) :
    K * contactFunction (k * x) c = K * c - K * c ^ 2 / k / (x + c / k) := by
  rw [contactFunction_scaled hk hc hx]
  ring

end ContactFunction

/-- **The telephone-line matching function is concave with constant returns.** Let
$\Phi(a, b) = ab/(a + b)$ for $a, b > 0$. In a telephone-line matching process with $u$ unemployed
workers, $v$ vacancies, application rate $\alpha$, processing rate $\gamma$ and match probability
$p$:

1. $\Phi$ is strictly increasing and concave in each argument on $(0, \infty)$, the other fixed, and
   homogeneous of degree one: $\Phi(ta, tb) = t\, \Phi(a, b)$ for $t > 0$;
2. the matching rate at the steady state is $m = p\, \Phi(\alpha u, \gamma v)$; as a function of
   each of $u$, $v$, $\alpha$ and $\gamma$ on $(0, \infty)$, the others fixed, it is strictly
   increasing and concave, and it has constant returns to scale in $(u, v)$:
   $p\, \Phi(\alpha t u, \gamma t v) = t\, p\, \Phi(\alpha u, \gamma v)$ for $t > 0$;
3. $p\, \Phi(\alpha u, \gamma v)$ tends to $0$ as $u \to 0^+$ and as $v \to 0^+$, and the contact
   rate $\Phi(\alpha u, \gamma v)$ tends to the application rate $\alpha u$ as $v \to \infty$ and to
   the processing rate $\gamma v$ as $u \to \infty$.

Source's version: Stevens lists the properties of the matching function (18),
$\alpha u \gamma v / (\alpha u + \gamma v)$: it rises with, and is concave in, the numbers of
unemployed workers and of vacancies, and the search intensity $\alpha$ and the recruitment intensity
$\gamma$; it has constant returns to scale; it vanishes in the limit when either $u$ or $v$ does;
and it approaches the rate of applications $\alpha u$ as the number of vacancies grows without
bound.

Source: derived here, for the properties of (18) stated after it in M. Stevens, "New
microfoundations for the aggregate matching function", International Economic Review 48(3) (2007),
847–868, numbering of University of Oxford Department of Economics Discussion Paper 95 (2002) (the
version read): Section 3 (p. 10), which are stated there for (18) itself, without the properties of
$\Phi$ or the limit as $u \to \infty$. -/
theorem matchingFunction_concave_constantReturns :
    ((∀ b, 0 < b → StrictMonoOn (fun a => contactFunction a b) (Ioi 0) ∧
          ConcaveOn ℝ (Ioi 0) (fun a => contactFunction a b)) ∧
        (∀ a, 0 < a → StrictMonoOn (contactFunction a) (Ioi 0) ∧
          ConcaveOn ℝ (Ioi 0) (contactFunction a)) ∧
        ∀ t, 0 < t → ∀ a, 0 < a → ∀ b, 0 < b →
          contactFunction (t * a) (t * b) = t * contactFunction a b) ∧
      ∀ P : Process,
        (∀ v₀, P.IsSteadyState v₀ →
          P.matchingRate v₀ = P.p * contactFunction (P.α * P.u) (P.γ * P.v)) ∧
        (StrictMonoOn (fun u => P.p * contactFunction (P.α * u) (P.γ * P.v)) (Ioi 0) ∧
          ConcaveOn ℝ (Ioi 0) (fun u => P.p * contactFunction (P.α * u) (P.γ * P.v))) ∧
        (StrictMonoOn (fun v => P.p * contactFunction (P.α * P.u) (P.γ * v)) (Ioi 0) ∧
          ConcaveOn ℝ (Ioi 0) (fun v => P.p * contactFunction (P.α * P.u) (P.γ * v))) ∧
        (StrictMonoOn (fun a => P.p * contactFunction (a * P.u) (P.γ * P.v)) (Ioi 0) ∧
          ConcaveOn ℝ (Ioi 0) (fun a => P.p * contactFunction (a * P.u) (P.γ * P.v))) ∧
        (StrictMonoOn (fun g => P.p * contactFunction (P.α * P.u) (g * P.v)) (Ioi 0) ∧
          ConcaveOn ℝ (Ioi 0) (fun g => P.p * contactFunction (P.α * P.u) (g * P.v))) ∧
        (∀ t, 0 < t → P.p * contactFunction (P.α * (t * P.u)) (P.γ * (t * P.v)) =
          t * (P.p * contactFunction (P.α * P.u) (P.γ * P.v))) ∧
        Tendsto (fun u => P.p * contactFunction (P.α * u) (P.γ * P.v)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun v => P.p * contactFunction (P.α * P.u) (P.γ * v)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun v => contactFunction (P.α * P.u) (P.γ * v)) atTop (𝓝 (P.α * P.u)) ∧
        Tendsto (fun u => contactFunction (P.α * u) (P.γ * P.v)) atTop (𝓝 (P.γ * P.v)) := by
  -- one variable of the form `A - B / (x + M)`
  have key : ∀ {K k c : ℝ}, 0 < K → 0 < k → 0 < c →
      StrictMonoOn (fun x => K * contactFunction (k * x) c) (Ioi 0) ∧
        ConcaveOn ℝ (Ioi 0) (fun x => K * contactFunction (k * x) c) := by
    intro K k c hK hk hc
    have heq : EqOn (fun x => K * c - K * c ^ 2 / k / (x + c / k))
        (fun x => K * contactFunction (k * x) c) (Ioi 0) := fun x hx =>
      (mul_contactFunction_scaled K hk hc hx).symm
    exact ⟨(strictMonoOn_sub_div (by positivity) (by positivity)).congr heq,
      (concaveOn_sub_div (by positivity) (by positivity)).congr heq⟩
  refine ⟨⟨fun b hb => ?_, fun a ha => ?_, fun t ht a ha b hb => contactFunction_smul ht ha hb⟩,
    fun P => ?_⟩
  · simpa only [one_mul] using key one_pos one_pos hb
  · have h := key one_pos one_pos ha
    simp only [one_mul] at h
    have heq : EqOn (fun x => contactFunction x a) (contactFunction a) (Ioi 0) := fun x _ =>
      contactFunction_comm x a
    exact ⟨h.1.congr heq, h.2.congr heq⟩
  have hu := P.u_pos
  have hv := P.v_pos
  have hα := P.α_pos
  have hγ := P.γ_pos
  have hp := P.p_pos
  have hαu : 0 < P.α * P.u := mul_pos hα hu
  have hγv : 0 < P.γ * P.v := mul_pos hγ hv
  refine ⟨fun v₀ hv₀ => ?_, key hp hα hγv, ?_, ?_, ?_, fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · rw [((Process.matchingRate_steadyState P).2 v₀ hv₀).2, contactFunction, mul_div_assoc]
  · have h := key hp hγ hαu
    have heq : EqOn (fun x => P.p * contactFunction (P.γ * x) (P.α * P.u))
        (fun v => P.p * contactFunction (P.α * P.u) (P.γ * v)) (Ioi 0) := fun x _ => by
      simp only [contactFunction_comm (P.γ * x)]
    exact ⟨h.1.congr heq, h.2.congr heq⟩
  · have h := key hp hu hγv
    have heq : EqOn (fun x => P.p * contactFunction (P.u * x) (P.γ * P.v))
        (fun a => P.p * contactFunction (a * P.u) (P.γ * P.v)) (Ioi 0) := fun x _ => by
      simp only [mul_comm P.u x]
    exact ⟨h.1.congr heq, h.2.congr heq⟩
  · have h := key hp hv hαu
    have heq : EqOn (fun x => P.p * contactFunction (P.v * x) (P.α * P.u))
        (fun g => P.p * contactFunction (P.α * P.u) (g * P.v)) (Ioi 0) := fun x _ => by
      dsimp only
      rw [mul_comm P.v x, contactFunction_comm (x * P.v)]
    exact ⟨h.1.congr heq, h.2.congr heq⟩
  · have e1 : P.α * (t * P.u) = t * (P.α * P.u) := by ring
    have e2 : P.γ * (t * P.v) = t * (P.γ * P.v) := by ring
    rw [e1, e2, contactFunction_smul ht hαu hγv]
    ring
  · have hc : ContinuousAt (fun u => P.p * contactFunction (P.α * u) (P.γ * P.v)) 0 := by
      unfold contactFunction
      exact continuousAt_const.mul
        ((by fun_prop : ContinuousAt (fun u => P.α * u * (P.γ * P.v)) 0).div (by fun_prop)
          (by simp only [mul_zero, zero_add]; exact hγv.ne'))
    have h : Tendsto (fun u => P.p * contactFunction (P.α * u) (P.γ * P.v)) (𝓝 0)
        (𝓝 (P.p * contactFunction (P.α * 0) (P.γ * P.v))) := hc.tendsto
    rw [show P.p * contactFunction (P.α * 0) (P.γ * P.v) = 0 by simp [contactFunction]] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have hc : ContinuousAt (fun v => P.p * contactFunction (P.α * P.u) (P.γ * v)) 0 := by
      unfold contactFunction
      exact continuousAt_const.mul
        ((by fun_prop : ContinuousAt (fun v => P.α * P.u * (P.γ * v)) 0).div (by fun_prop)
          (by simp only [mul_zero, add_zero]; exact hαu.ne'))
    have h : Tendsto (fun v => P.p * contactFunction (P.α * P.u) (P.γ * v)) (𝓝 0)
        (𝓝 (P.p * contactFunction (P.α * P.u) (P.γ * 0))) := hc.tendsto
    rw [show P.p * contactFunction (P.α * P.u) (P.γ * 0) = 0 by simp [contactFunction]] at h
    exact h.mono_left nhdsWithin_le_nhds
  · refine (tendsto_sub_div_atTop (P.α * P.u) ((P.α * P.u) ^ 2 / P.γ) (P.α * P.u / P.γ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with v hv'
    rw [contactFunction_comm, contactFunction_scaled hγ hαu hv']
  · refine (tendsto_sub_div_atTop (P.γ * P.v) ((P.γ * P.v) ^ 2 / P.α) (P.γ * P.v / P.α)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu'
    rw [contactFunction_scaled hα hγv hu']

end

end Domains.Economics.Labor.TelephoneLineMatching
