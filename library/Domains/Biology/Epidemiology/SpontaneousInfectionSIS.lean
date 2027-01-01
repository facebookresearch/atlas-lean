/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIS
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The SISa model: SIS contagion with spontaneous infection

The SISa model adds to the SIS model a rate $\alpha$ at which susceptible individuals become
infected spontaneously, independently of contacts. With $\alpha > 0$ the prevalence has a unique
steady state in $(0, 1)$ that attracts every solution, for every transmission rate: there is no
epidemic threshold. With $\alpha = 0$ the model is the SIS model.

## Main statements

* `thresholdless_steadyState`: the unique steady-state prevalence, its formula, global
  convergence, its monotonicity in the rates and its lower bound $\alpha/(\alpha + \gamma)$; and
  the reduction to the SIS model for $\alpha = 0$, with limit $\max(0, 1 - \gamma/\beta)$.

## Conventions

* A solution is a pair `(S, I)` with the model's derivatives at every `t ≥ 0`, as in
  `MathlibExt.Biology.Epidemiology.SIS.IsSolution`; the population size is `N > 0` and the
  prevalence is `i = I / N`.
* The steady-state prevalence `iStar a b g` is the page's formula: for `b = 0` it is
  `a / (a + g)`.
-/

open Filter Set Real
open scoped Topology

public section

namespace Domains.Biology.Epidemiology.SpontaneousInfectionSIS

/-- **SISa: SIS contagion with spontaneous infection has no epidemic threshold.** In a
well-mixed population of constant size $N$ with $S + I = N$, transmission rate $\beta \ge 0$,
recovery rate $\gamma > 0$ and spontaneous infection rate $\alpha \ge 0$, consider

$$\dot S = -\beta \frac{S I}{N} - \alpha S + \gamma I, \qquad
\dot I = \beta \frac{S I}{N} + \alpha S - \gamma I,$$

and write $i = I/N$, so that $\dot i = q(i)$ with
$q(i) = \beta i (1 - i) + \alpha (1 - i) - \gamma i$. If $\alpha > 0$, then:

1. $q$ has exactly one zero in $[0, 1]$, the steady-state prevalence
   $i^* = \bigl(b + \sqrt{b^2 + 4 \alpha \beta}\bigr)/(2 \beta)$ with $b = \beta - \alpha - \gamma$
   for $\beta > 0$ and $i^* = \alpha/(\alpha + \gamma)$ for $\beta = 0$, and $0 < i^* < 1$;
2. every solution with $i(0) \in [0, 1]$ has $i(t) \to i^*$;
3. $i^*$ increases strictly in $\beta$ and in $\alpha$, decreases strictly in $\gamma$, and
   $i^* \ge \alpha/(\alpha + \gamma)$.

In particular the prevalence is positive for every $\beta$. With $\alpha = 0$ the model is the
SIS model, and the prevalence tends to $\max(0, 1 - \gamma/\beta)$.

Reading solutions as pairs $(S, I)$ with these derivatives at every $t \ge 0$ and
$S(0) + I(0) = N$, as in `MathlibExt.Biology.Epidemiology.SIS.IsSolution`, is introduced here,
as are $N > 0$, implicit in $i = I/N$, reading the steady state for $\alpha = 0$ as the limit of
every solution with $i(0) \in (0, 1]$, and reading $\max(0, 1 - \gamma/\beta)$ as $0$ when
$\beta = 0$. The page's $\alpha \ge 0$ and the bounds $i(0) \le 1$ are kept but not used: the
cases $\alpha > 0$ and $\alpha = 0$ are stated separately, and convergence needs only
$i(0) \ge 0$.

Source: as stated on the repository page *SISa model: SIS contagion with spontaneous infection
has no epidemic threshold* (`sisa-model-and-its-thresholdless-steady-state.md` in
`sis-model-with-spontaneous-infection` under
`graph/roadmap/Biology/epidemiology/chronic-disease-and-social-contagion`), which credits
[A. L. Hill, D. G. Rand, M. A. Nowak and N. A. Christakis, *Infectious disease modeling of social
contagion in networks* (Methods, Equations 1–2, and Results)][hill2010infectious]
(not read; unverified). -/
theorem thresholdless_steadyState {N α β γ : ℝ} (hN : 0 < N) (_hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 < γ) :
    let q : ℝ → ℝ := fun i => β * i * (1 - i) + α * (1 - i) - γ * i
    let iStar : ℝ → ℝ → ℝ → ℝ := fun a b g =>
      if b = 0 then a / (a + g) else (b - a - g + √((b - a - g) ^ 2 + 4 * a * b)) / (2 * b)
    let IsSolution : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun S I =>
      (∀ t, 0 ≤ t → HasDerivAt S (-(β * S t * I t / N) - α * S t + γ * I t) t) ∧
        ∀ t, 0 ≤ t → HasDerivAt I (β * S t * I t / N + α * S t - γ * I t) t
    (0 < α →
      ((∀ i ∈ Icc (0 : ℝ) 1, q i = 0 ↔ i = iStar α β γ) ∧ iStar α β γ ∈ Ioo 0 1) ∧
      (∀ S I : ℝ → ℝ, IsSolution S I → S 0 + I 0 = N → I 0 / N ∈ Icc 0 1 →
        Tendsto (fun t => I t / N) atTop (𝓝 (iStar α β γ))) ∧
      StrictMonoOn (fun b => iStar α b γ) (Ici 0) ∧ StrictMonoOn (fun a => iStar a β γ) (Ioi 0) ∧
      StrictAntiOn (fun g => iStar α β g) (Ioi 0) ∧ α / (α + γ) ≤ iStar α β γ) ∧
    (α = 0 → ∀ S I : ℝ → ℝ,
      (IsSolution S I ↔ MathlibExt.Biology.Epidemiology.SIS.IsSolution β γ N S I) ∧
      (IsSolution S I → S 0 + I 0 = N → I 0 / N ∈ Ioc 0 1 →
        Tendsto (fun t => I t / N) atTop (𝓝 (if β = 0 then 0 else max 0 (1 - γ / β))))) := by
  intro q iStar IsSolution
  -- The steady state solves the quadratic and lies in `(0, 1)`.
  have hcore : ∀ a b g : ℝ, 0 < a → 0 ≤ b → 0 < g →
      b * iStar a b g * (1 - iStar a b g) + a * (1 - iStar a b g) - g * iStar a b g = 0 ∧
        0 < iStar a b g ∧ iStar a b g < 1 := by
    intro a b g ha hb hg
    rcases hb.eq_or_lt with rfl | hb'
    · have hag : 0 < a + g := by linarith
      have h0 : iStar a 0 g = a / (a + g) := by simp [iStar]
      rw [h0]
      refine ⟨by field_simp; ring, div_pos ha hag, (div_lt_one hag).2 (by linarith)⟩
    · have h0 : iStar a b g = (b - a - g + √((b - a - g) ^ 2 + 4 * a * b)) / (2 * b) := by
        simp [iStar, hb'.ne']
      rw [h0]
      set c := b - a - g with hc
      set D := c ^ 2 + 4 * a * b with hD
      have hab : 0 < a * b := mul_pos ha hb'
      have hD0 : 0 ≤ D := by positivity
      set s := √D with hs
      have hs2 : s ^ 2 = D := Real.sq_sqrt hD0
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hpos : 0 < c + s := by
        by_contra! hcon
        nlinarith [mul_nonneg (show 0 ≤ -c - s by linarith) (show 0 ≤ -c + s by linarith)]
      have hlt : c + s < 2 * b := by
        by_contra! hcon
        nlinarith [mul_nonneg (show 0 ≤ s - (b + a + g) by linarith)
          (show 0 ≤ s + (b + a + g) by linarith)]
      have h2b : 0 < 2 * b := by linarith
      refine ⟨?_, div_pos hpos h2b, (div_lt_one h2b).2 hlt⟩
      have key : b * ((c + s) / (2 * b)) * (1 - (c + s) / (2 * b)) + a * (1 - (c + s) / (2 * b)) -
          g * ((c + s) / (2 * b)) = (D - s ^ 2) / (4 * b) := by
        rw [hD, hc]
        field_simp
        ring
      rw [key, hs2, sub_self, zero_div]
  -- Factorization through a zero `j > 0`.
  have hfac : ∀ a b g i j : ℝ, 0 < j → b * j * (1 - j) + a * (1 - j) - g * j = 0 →
      b * i * (1 - i) + a * (1 - i) - g * i = (i - j) * (-(a / j) - b * i) := by
    intro a b g i j hj hq
    have h : b * i * (1 - i) + a * (1 - i) - g * i - (i - j) * (-(a / j) - b * i) =
        (b * j * (1 - j) + a * (1 - j) - g * j) * i / j := by
      field_simp
      ring
    rw [hq, zero_mul, zero_div, sub_eq_zero] at h
    exact h
  have hneg : ∀ a b i j : ℝ, 0 < a → 0 ≤ b → 0 ≤ i → 0 < j → -(a / j) - b * i < 0 := by
    intro a b i j ha hb hi hj
    have : 0 < a / j := div_pos ha hj
    nlinarith [mul_nonneg hb hi]
  -- The sign of `q` on `[0, ∞)` and the comparison principle.
  have hsign : ∀ a b g i : ℝ, 0 < a → 0 ≤ b → 0 < g → 0 ≤ i →
      b * i * (1 - i) + a * (1 - i) - g * i = (i - iStar a b g) * (-(a / iStar a b g) - b * i) ∧
        -(a / iStar a b g) - b * i < 0 := by
    intro a b g i ha hb hg hi
    obtain ⟨hq, hj, -⟩ := hcore a b g ha hb hg
    exact ⟨hfac a b g i _ hj hq, hneg a b i _ ha hb hi hj⟩
  refine ⟨fun hα => ?_, fun hα0 S I => ?_⟩
  · obtain ⟨hq, hj0, hj1⟩ := hcore α β γ hα hβ hγ
    set j := iStar α β γ with hjdef
    refine ⟨⟨fun i hi => ?_, hj0, hj1⟩, ?_, ?_, ?_, ?_, ?_⟩
    · -- uniqueness of the zero
      obtain ⟨hf, hn⟩ := hsign α β γ i hα hβ hγ hi.1
      change β * i * (1 - i) + α * (1 - i) - γ * i = 0 ↔ i = j
      rw [hf]
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h | h
        · linarith
        · linarith
      · intro h
        rw [h, sub_self, zero_mul]
    · -- convergence
      intro S I hSI hS0 hI0
      obtain ⟨hdS, hdI⟩ := hSI
      have htot : ∀ t, 0 ≤ t → S t + I t = N := by
        intro t ht
        have hF : ∀ x, 0 ≤ x → HasDerivAt (fun x => S x + I x) 0 x := by
          intro x hx
          convert (hdS x hx).add (hdI x hx) using 1
          ring
        have := constant_of_has_deriv_right_zero (f := fun x => S x + I x) (a := 0) (b := t)
          (fun x hx => (hF x hx.1).continuousAt.continuousWithinAt)
          (fun x hx => (hF x hx.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
        simpa [hS0] using this
      set i : ℝ → ℝ := fun t => I t / N with hidef
      have hdi : ∀ t, 0 ≤ t → HasDerivAt i (β * i t * (1 - i t) + α * (1 - i t) - γ * i t) t := by
        intro t ht
        have hSt : S t = N - I t := by linarith [htot t ht]
        convert (hdI t ht).div_const N using 1
        rw [hSt]
        simp only [hidef]
        field_simp
      -- `i` stays nonnegative
      have hi0 : ∀ t, 0 ≤ t → 0 ≤ i t := by
        intro t ht
        have h := image_le_of_deriv_right_lt_deriv_boundary' (a := 0) (b := t)
          (f := fun x => -i x) (f' := fun x => -(β * i x * (1 - i x) + α * (1 - i x) - γ * i x))
          (B := fun _ => 0) (B' := fun _ => 0)
          (fun x hx => (hdi x hx.1).continuousAt.neg.continuousWithinAt)
          (fun x hx => (hdi x hx.1).neg.hasDerivWithinAt)
          (by simp only [hidef]; linarith [hI0.1])
          continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _)
          (fun x _ hx => by
            have hix : i x = 0 := by linarith
            simp only [hix]
            linarith)
          ⟨ht, le_rfl⟩
        linarith
      -- Lyapunov function
      set c := α / j with hcdef
      have hc : 0 < c := div_pos hα hj0
      set V : ℝ → ℝ := fun t => (i t - j) ^ 2 with hVdef
      have hdV : ∀ t, 0 ≤ t → HasDerivAt V
          (2 * (i t - j) * (β * i t * (1 - i t) + α * (1 - i t) - γ * i t)) t := by
        intro t ht
        have := ((hdi t ht).sub_const j).pow 2
        convert this using 1
        simp
      have hVle : ∀ t, 0 ≤ t →
          2 * (i t - j) * (β * i t * (1 - i t) + α * (1 - i t) - γ * i t) ≤ -(2 * c) * V t := by
        intro t ht
        obtain ⟨hf, -⟩ := hsign α β γ (i t) hα hβ hγ (hi0 t ht)
        rw [hf]
        simp only [hVdef, hcdef]
        nlinarith [mul_nonneg (mul_nonneg hβ (hi0 t ht)) (sq_nonneg (i t - j))]
      set W : ℝ → ℝ := fun t => V t * exp (2 * c * t) with hWdef
      have hW : AntitoneOn W (Ici 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
          (f' := fun t => (2 * (i t - j) * (β * i t * (1 - i t) + α * (1 - i t) - γ * i t) +
            2 * c * V t) * exp (2 * c * t)) ?_ ?_ ?_
        · intro x hx
          exact ((hdV x hx).continuousAt.mul (by fun_prop)).continuousWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          have h1 := hdV x (le_of_lt hx)
          have h2 : HasDerivAt (fun t => exp (2 * c * t)) (exp (2 * c * x) * (2 * c)) x := by
            simpa using ((hasDerivAt_id x).const_mul (2 * c)).exp
          convert (h1.mul h2).hasDerivWithinAt using 1
          ring
        · intro x hx
          rw [interior_Ici] at hx
          have := hVle x (le_of_lt hx)
          have he := exp_pos (2 * c * x)
          nlinarith
      have hVbound : ∀ t, 0 ≤ t → V t ≤ V 0 * exp (-(2 * c * t)) := by
        intro t ht
        have h := hW (mem_Ici.2 le_rfl) ht ht
        simp only [hWdef, mul_zero, exp_zero, mul_one] at h
        rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
        exact h
      have hlim : Tendsto V atTop (𝓝 0) := by
        have he : Tendsto (fun t => V 0 * exp (-(2 * c * t))) atTop (𝓝 0) := by
          have := (tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * c))).const_mul (V 0)
          simpa [Function.comp_def] using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
        · exact Eventually.of_forall fun t => sq_nonneg _
        · filter_upwards [eventually_ge_atTop 0] with t ht using hVbound t ht
      have hsq : Tendsto (fun t => |i t - j|) atTop (𝓝 0) := by
        have := (continuous_sqrt.tendsto 0).comp hlim
        simpa [Function.comp_def, hVdef, Real.sqrt_sq_eq_abs] using this
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [Real.norm_eq_abs] using hsq
    · -- monotone in β
      intro b₁ hb₁ b₂ hb₂ hb
      obtain ⟨hq₁, hj₁, hj₁'⟩ := hcore α b₁ γ hα hb₁ hγ
      obtain ⟨hf, hn⟩ := hsign α b₂ γ (iStar α b₁ γ) hα hb₂ hγ hj₁.le
      have hgt : 0 < b₂ * iStar α b₁ γ * (1 - iStar α b₁ γ) + α * (1 - iStar α b₁ γ) -
          γ * iStar α b₁ γ := by
        have : 0 < (b₂ - b₁) * iStar α b₁ γ * (1 - iStar α b₁ γ) := by
          have := sub_pos.2 hb
          have : 0 < 1 - iStar α b₁ γ := by linarith
          positivity
        nlinarith
      rw [hf] at hgt
      change iStar α b₁ γ < iStar α b₂ γ
      nlinarith
    · -- monotone in α
      intro a₁ ha₁ a₂ ha₂ ha
      obtain ⟨hq₁, hj₁, hj₁'⟩ := hcore a₁ β γ ha₁ hβ hγ
      obtain ⟨hf, hn⟩ := hsign a₂ β γ (iStar a₁ β γ) ha₂ hβ hγ hj₁.le
      have hgt : 0 < β * iStar a₁ β γ * (1 - iStar a₁ β γ) + a₂ * (1 - iStar a₁ β γ) -
          γ * iStar a₁ β γ := by
        have : 0 < (a₂ - a₁) * (1 - iStar a₁ β γ) := by
          have := sub_pos.2 ha
          have : 0 < 1 - iStar a₁ β γ := by linarith
          positivity
        nlinarith
      rw [hf] at hgt
      change iStar a₁ β γ < iStar a₂ β γ
      nlinarith
    · -- antitone in γ
      intro g₁ hg₁ g₂ hg₂ hg
      obtain ⟨hq₁, hj₁, hj₁'⟩ := hcore α β g₁ hα hβ hg₁
      obtain ⟨hf, hn⟩ := hsign α β g₂ (iStar α β g₁) hα hβ hg₂ hj₁.le
      have hlt : β * iStar α β g₁ * (1 - iStar α β g₁) + α * (1 - iStar α β g₁) -
          g₂ * iStar α β g₁ < 0 := by
        have : 0 < (g₂ - g₁) * iStar α β g₁ := mul_pos (sub_pos.2 hg) hj₁
        nlinarith
      rw [hf] at hlt
      change iStar α β g₂ < iStar α β g₁
      nlinarith
    · -- lower bound
      have hag : 0 < α + γ := by linarith
      have hi₀ : 0 ≤ α / (α + γ) := (div_pos hα hag).le
      obtain ⟨hf, hn⟩ := hsign α β γ (α / (α + γ)) hα hβ hγ hi₀
      have hge : 0 ≤ β * (α / (α + γ)) * (1 - α / (α + γ)) + α * (1 - α / (α + γ)) -
          γ * (α / (α + γ)) := by
        have h1 : α * (1 - α / (α + γ)) - γ * (α / (α + γ)) = 0 := by
          field_simp
          ring
        have h2 : 0 ≤ β * (α / (α + γ)) * (1 - α / (α + γ)) := by
          have : 0 ≤ 1 - α / (α + γ) := by
            rw [sub_nonneg, div_le_one hag]
            linarith
          positivity
        linarith
      rw [hf] at hge
      nlinarith
  · -- the case `α = 0`
    subst hα0
    have hiff : IsSolution S I ↔ MathlibExt.Biology.Epidemiology.SIS.IsSolution β γ N S I := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun t ht => by simpa using h1 t ht, fun t ht => by simpa using h2 t ht⟩
      · intro h
        exact ⟨fun t ht => by simpa using h.hasDerivAt_susceptible t ht,
          fun t ht => by simpa using h.hasDerivAt_infected t ht⟩
    refine ⟨hiff, fun hSI hS0 hI0 => ?_⟩
    have h := hiff.mp hSI
    have hIpos : 0 < I 0 := by
      have := hI0.1
      rwa [div_pos_iff_of_pos_right hN] at this
    rcases hβ.eq_or_lt with hβ0 | hβpos
    · subst hβ0
      have hlim := h.tendsto_infected_zero le_rfl hγ hγ.le hN hS0 hIpos.le
      simpa using hlim.div_const N
    · have hite : (if β = 0 then (0 : ℝ) else max 0 (1 - γ / β)) = max 0 (1 - γ / β) := by
        simp [hβpos.ne']
      rw [hite]
      rcases lt_or_ge γ β with hγβ | hβγ
      · have hlim := h.tendsto_infected_endemic hγ.le hγβ hN hS0 hIpos
        have hmax : max 0 (1 - γ / β) = 1 - γ / β := by
          rw [max_eq_right]
          rw [sub_nonneg, div_le_one hβpos]
          exact hγβ.le
        rw [hmax]
        have := hlim.div_const N
        rwa [mul_div_cancel_left₀ _ hN.ne'] at this
      · have hlim := h.tendsto_infected_zero hβ hγ hβγ hN hS0 hIpos.le
        have hmax : max 0 (1 - γ / β) = 0 := by
          rw [max_eq_left]
          rw [sub_nonpos, le_div_iff₀ hβpos]
          linarith
        rw [hmax]
        simpa using hlim.div_const N

end Domains.Biology.Epidemiology.SpontaneousInfectionSIS
