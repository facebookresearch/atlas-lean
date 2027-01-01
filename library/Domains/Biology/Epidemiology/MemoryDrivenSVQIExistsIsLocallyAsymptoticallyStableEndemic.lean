/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MemoryDrivenSVQI
public import Domains.Biology.Epidemiology.MemoryDrivenSVQIExistsCharFunEqDetLinearization

/-!
# Stability of the endemic equilibrium for small behavioral sensitivities

This module proves `exists_isLocallyAsymptoticallyStable_endemic`, in the namespace
`WantedExt.Biology.Epidemiology.MemoryDrivenSVQIWanted`: for admissible parameters with
`R₀ > 1` and a memory kernel `f` with window `τ`, there is `η > 0` such that for all
`q₁, q₂ ∈ (0, η)` the SVQI model with these sensitivities has exactly one endemic equilibrium,
and it is locally asymptotically stable for the solutions of that model.

## Proof outline

* Existence of an endemic equilibrium is `exists_isEndemicEquilibrium_of_one_lt`. For
  uniqueness, the equilibrium equations show that two endemic equilibria with prevalences
  `I > I'` satisfy `(μ + γ) (ρ + μ) (λ + μ) (I - I') ≤ η C (I - I')` for a constant `C` that does
  not depend on the sensitivities, which fails for small `η`.
* For stability, write `n = N - N*` for the deviation of the total population `N = S + V + Q + I`,
  whose equation `N' = b - μ N - γ I` is linear, and use the quadratic Lyapunov function
  `W = n² / 2 + γ / (β I*) (I - I*)² / 2 + K₁ (V - V*)² / 2 + K₂ (Q - Q*)² / 2`. Near the
  equilibrium its right derivative along a solution is at most `-a W(t) + b K` whenever `K`
  bounds `W` on the memory window `[t - τ, t]`: after dropping the nonpositive term `-K₂ hm y₂²`,
  with `y₂ = Q - Q*` and `hm = δ / (1 + α m)` the return rate at the memory value `m`, the memory
  enters only through terms carrying `q₁`, `q₂` or `Q*`, so `b` is of the order of the sensitivities
  and `b < a` below the threshold. A Halanay-type comparison for right derivatives then gives the
  exponential decay of `W` along every solution whose history is close to the equilibrium, hence
  Lyapunov stability and attractivity.

Source: M. Bouziane, S. Bercisse, A. Chekroun and S. Girel, *How delay, isolation and vaccination
shape epidemic waves: a bifurcation approach in mathematical epidemiology*, arXiv:2603.24107v1
(2026), Section 5, Proposition 5.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.MemoryDrivenSVQIWanted

open Set Filter
open scoped Topology
open Domains.Biology.Epidemiology.MemoryDrivenSVQI
open MathlibExt.Dynamics.DelayEquilibriumStability

/-- Halanay-type comparison for a right-differentiable function whose derivative is controlled
by its current value and by a bound on its recent history. -/
private theorem halanay {w w' : ℝ → ℝ} {τ a b γ M L : ℝ} (hτ : 0 ≤ τ) (hγ : 0 < γ)
    (hb : 0 ≤ b) (hab : 2 * b * Real.exp (γ * τ) < a - γ) (hM : 0 ≤ M)
    (hML : M * Real.exp (γ * τ) < L) (hw : ContinuousOn w (Ici (-τ)))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt w (w' t) (Ici t) t)
    (hbound : ∀ t, 0 ≤ t → ∀ K, K ≤ L → (∀ s ∈ Icc (t - τ) t, w s ≤ K) →
      w' t ≤ -a * w t + b * K)
    (hhist : ∀ s ∈ Icc (-τ) 0, w s ≤ M) :
    ∀ t, 0 ≤ t → w t ≤ M * Real.exp (-γ * t) := by
  set E := Real.exp (γ * τ) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have key : ∀ ε, 0 < ε → (M + ε) * E < L → ∀ t, 0 ≤ t →
      w t < (M + ε) * Real.exp (-γ * t) := by
    intro ε hε hεL
    by_contra hcon
    push Not at hcon
    obtain ⟨t₀, ht₀, hle⟩ := hcon
    set A := Ici (0 : ℝ) ∩ (fun t => w t - (M + ε) * Real.exp (-γ * t)) ⁻¹' Ici 0 with hA
    have hcont : ContinuousOn (fun t => w t - (M + ε) * Real.exp (-γ * t)) (Ici 0) :=
      (hw.mono (Ici_subset_Ici.2 (by linarith))).sub (by fun_prop)
    have hAc : IsClosed A := hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    have hAne : A.Nonempty := ⟨t₀, ht₀, by simp only [mem_preimage, mem_Ici]; linarith⟩
    have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1⟩
    set t₁ := sInf A with ht₁
    have ht₁A : t₁ ∈ A := hAc.csInf_mem hAne hAbdd
    have ht₁0 : 0 ≤ t₁ := ht₁A.1
    have hpast : ∀ s ∈ Ico (-τ) t₁, w s ≤ (M + ε) * Real.exp (-γ * s) := by
      intro s hs
      rcases lt_or_ge s 0 with hs0 | hs0
      · have h1 : 1 ≤ Real.exp (-γ * s) := Real.one_le_exp (by nlinarith)
        have := hhist s ⟨hs.1, hs0.le⟩
        nlinarith
      · by_contra h
        push Not at h
        have hsA : s ∈ A := ⟨hs0, by simp only [mem_preimage, mem_Ici]; linarith⟩
        exact absurd (csInf_le hAbdd hsA) (not_le.2 hs.2)
    have hB : ∀ x, HasDerivAt (fun y => (M + ε / 2) * Real.exp (-γ * y))
        ((M + ε / 2) * (Real.exp (-γ * x) * (-γ * 1))) x :=
      fun x => ((hasDerivAt_id' x).const_mul (-γ)).exp.const_mul _
    have hcmp := image_le_of_deriv_right_lt_deriv_boundary (f := w) (f' := w') (a := 0)
      (b := t₁) (hw.mono (Icc_subset_Ici_iff ht₁0 |>.2 (by linarith)))
      (fun x hx => hd x hx.1) (B := fun y => (M + ε / 2) * Real.exp (-γ * y))
      (B' := fun x => (M + ε / 2) * (Real.exp (-γ * x) * (-γ * 1)))
      (by
        have := hhist 0 ⟨by linarith, le_rfl⟩
        simp only [mul_zero, Real.exp_zero, mul_one]
        linarith) hB
      (by
        intro x hx hxB
        set e := Real.exp (-γ * x) with he
        have he0 : 0 < e := Real.exp_pos _
        have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hx.1])
        have hK : ∀ s ∈ Icc (x - τ) x, w s ≤ (M + ε) * E * e := by
          intro s hs
          have h1 := hpast s ⟨by linarith [hs.1, hx.1], lt_of_le_of_lt hs.2 hx.2⟩
          have h2 : Real.exp (-γ * s) ≤ E * e := by
            rw [hE, he, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by nlinarith [hs.1])
          have : 0 ≤ M + ε := by linarith
          nlinarith
        have hKL : (M + ε) * E * e ≤ L := by
          have : 0 ≤ (M + ε) * E := by positivity
          nlinarith
        have h := hbound x hx.1 _ hKL hK
        have hxB' : w x = (M + ε / 2) * e := hxB
        rw [hxB'] at h
        change w' x < (M + ε / 2) * (e * (-γ * 1))
        have hpos : 0 < M + ε / 2 := by linarith
        have hbE : 0 ≤ b * E := by positivity
        nlinarith [mul_pos hpos he0, mul_nonneg hbE (mul_nonneg hM he0.le),
          mul_lt_mul_of_pos_right hab (mul_pos hpos he0)])
      ⟨ht₁0, le_rfl⟩
    have hA1 := ht₁A.2
    simp only [mem_preimage, mem_Ici] at hA1 hcmp
    have : 0 < Real.exp (-γ * t₁) := Real.exp_pos _
    nlinarith
  intro t ht
  have hE0 : 0 < E := by positivity
  set ε₀ := (L - M * E) / (2 * E) with hε₀
  have hε₀pos : 0 < ε₀ := div_pos (by linarith) (by positivity)
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set ε' := min ε ε₀
  have hε' : 0 < ε' := lt_min hε hε₀pos
  have hε'L : (M + ε') * E < L := by
    have h1 : ε' * E ≤ ε₀ * E := mul_le_mul_of_nonneg_right (min_le_right _ _) hE0.le
    have h2 : ε₀ * E = (L - M * E) / 2 := by rw [hε₀]; field_simp
    nlinarith
  have h := key ε' hε' hε'L t ht
  have he1 : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have he0 : 0 < Real.exp (-γ * t) := Real.exp_pos _
  have : ε' * Real.exp (-γ * t) ≤ ε := by
    calc ε' * Real.exp (-γ * t) ≤ ε' * 1 := mul_le_mul_of_nonneg_left he1 hε'.le
      _ ≤ ε := by rw [mul_one]; exact min_le_left _ _
  nlinarith

/-- The part of the Lyapunov derivative that does not involve the sensitivities is bounded by
`-min μ (γ / 2)` times the squared deviation. -/
private theorem lin_le {μ γ ρ lam σ wb K1 K2 c hm sb n y1 y2 y3 r : ℝ}
    (hγ : 0 < γ) (hρμ : 0 < ρ + μ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hwb : 0 ≤ wb) (hwr : wb * (4 * r) ≤ γ / 8) (hK1 : K1 * (ρ + μ) = 6 * γ) (hK10 : 0 ≤ K1)
    (hc : c * (2 * (ρ + μ)) = K1 * lam ^ 2) (hK2 : K2 * (lam + μ) = 3 * γ + c)
    (hK20 : 0 ≤ K2) (hext : 0 ≤ hm + sb)
    (hn : |n| ≤ r) (h1 : |y1| ≤ r) (h2 : |y2| ≤ r) (h3 : |y3| ≤ r) :
    -μ * n ^ 2 - γ * y3 ^ 2 - γ * y3 * (y1 + (1 - σ) * y2) +
      wb * y3 ^ 2 * (n - y1 - (1 - σ) * y2 - y3) +
      K1 * (lam * y1 * y2 - (ρ + μ) * y1 ^ 2) - K2 * (lam + μ + hm + sb) * y2 ^ 2 ≤
    -(min μ (γ / 2)) * (n ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
  have a1 : wb * y3 ^ 2 * (n - y1 - (1 - σ) * y2 - y3) ≤ γ / 8 * y3 ^ 2 := by
    have hb : n - y1 - (1 - σ) * y2 - y3 ≤ 4 * r := by
      have : |(1 - σ) * y2| ≤ r := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - σ)]
        nlinarith [abs_nonneg y2]
      linarith [le_abs_self n, neg_abs_le y1, neg_abs_le ((1 - σ) * y2), neg_abs_le y3]
    have : 0 ≤ wb * y3 ^ 2 := by positivity
    calc _ ≤ wb * y3 ^ 2 * (4 * r) := mul_le_mul_of_nonneg_left hb this
      _ = (wb * (4 * r)) * y3 ^ 2 := by ring
      _ ≤ γ / 8 * y3 ^ 2 := mul_le_mul_of_nonneg_right hwr (sq_nonneg _)
  have a2 : -γ * y3 * (y1 + (1 - σ) * y2) ≤ γ / 4 * y3 ^ 2 + 2 * γ * (y1 ^ 2 + y2 ^ 2) := by
    have ht : (1 - σ) ^ 2 ≤ 1 := by nlinarith
    have hs : (y1 + (1 - σ) * y2) ^ 2 ≤ 2 * (y1 ^ 2 + y2 ^ 2) := by
      nlinarith [sq_nonneg (y1 - (1 - σ) * y2), mul_le_mul_of_nonneg_right ht (sq_nonneg y2)]
    have h0 : 0 ≤ (y3 / 2 + (y1 + (1 - σ) * y2)) ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg hγ.le h0, mul_le_mul_of_nonneg_left hs hγ.le]
  have a3 : K1 * (lam * y1 * y2) ≤ K1 * (ρ + μ) / 2 * y1 ^ 2 + c * y2 ^ 2 := by
    have e : 2 * (ρ + μ) * (K1 * (ρ + μ) / 2 * y1 ^ 2 + c * y2 ^ 2 - K1 * (lam * y1 * y2)) =
        K1 * ((ρ + μ) * y1 - lam * y2) ^ 2 := by linear_combination y2 ^ 2 * hc
    have h0 : 0 ≤ K1 * ((ρ + μ) * y1 - lam * y2) ^ 2 := by positivity
    rw [← e] at h0
    have := (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * (ρ + μ))).1 h0
    linarith
  have a4 : 0 ≤ K2 * (hm + sb) * y2 ^ 2 := by positivity
  have e1 : K1 * (ρ + μ) * y1 ^ 2 = 6 * γ * y1 ^ 2 := by rw [hK1]
  have e2 : K2 * (lam + μ) * y2 ^ 2 = (3 * γ + c) * y2 ^ 2 := by rw [hK2]
  have m1 : 0 ≤ (μ - min μ (γ / 2)) * n ^ 2 :=
    mul_nonneg (sub_nonneg.2 (min_le_left _ _)) (sq_nonneg _)
  have m2 : 0 ≤ (γ / 2 - min μ (γ / 2)) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) :=
    mul_nonneg (sub_nonneg.2 (min_le_right _ _)) (by positivity)
  nlinarith [sq_nonneg y1, sq_nonneg y2, sq_nonneg y3]

/-- A five-term Cauchy–Schwarz bound. -/
private theorem sq_sum_five_le (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d),
    sq_nonneg (c - e), sq_nonneg (d - e)]

/-- The terms of the Lyapunov derivative that carry a sensitivity or the isolated class at
equilibrium are bounded by `η Mc (4 E + 3 z²)`. -/
private theorem t7_le {K1 K2 q₁ q₂ η S S0 B I Q Qc hm hs dα sb z n y1 y2 y3 : ℝ}
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hq1 : 0 ≤ q₁) (hq1η : q₁ ≤ η) (hq2 : 0 ≤ q₂)
    (hq2η : q₂ ≤ η) (hS : 0 ≤ S) (hSS : S ≤ S0) (hI : 0 ≤ I) (hIB : I ≤ B) (hQ : 0 ≤ Q)
    (hQc : Q ≤ η * Qc) (hQc' : 0 ≤ Qc) (hh : |hm - hs| ≤ dα * |z|) (hdα : 0 ≤ dα) (hsb : 0 ≤ sb)
    (hy0 : |n - y1 - y2 - y3| ≤ 1) :
    K1 * q₂ * y1 * (z * (S + (n - y1 - y2 - y3)) + I * (n - y1 - y2 - y3)) +
        K2 * q₁ * y2 * (z * (S + (n - y1 - y2 - y3)) + I * (n - y1 - y2 - y3)) -
        K2 * y2 * (hm - hs) * Q - K2 * sb * Q * y2 * y3 ≤
      η * ((K1 + K2) * (S0 + 1 + B) + K2 * dα * Qc + K2 * sb * Qc) *
        (4 * (n ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) + 3 * z ^ 2) := by
  set y0 := n - y1 - y2 - y3 with hy0def
  set A1 := |y1| + |y2| with hA1
  set A2 := |z| + |n| + |y1| + |y2| + |y3| with hA2
  have hA10 : 0 ≤ A1 := by positivity
  have hA20 : 0 ≤ A2 := by positivity
  have hη : 0 ≤ η := hq1.trans hq1η
  have hQc0 : 0 ≤ η * Qc := hQ.trans hQc
  have hS0 : 0 ≤ S0 := hS.trans hSS
  have hB0 : 0 ≤ B := hI.trans hIB
  have hy0n : |y0| ≤ |n| + |y1| + |y2| + |y3| := by
    have h := abs_sub (n - y1 - y2) y3
    have h' := abs_sub (n - y1) y2
    have h'' := abs_sub n y1
    rw [hy0def]
    linarith
  have hg : |z * (S + y0) + I * y0| ≤ (S0 + 1 + B) * A2 := by
    have hSy : |S + y0| ≤ S0 + 1 := by
      have := abs_add_le S y0
      rw [abs_of_nonneg hS] at this
      linarith
    have h1 : |z * (S + y0)| ≤ (S0 + 1) * |z| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hSy (abs_nonneg _)
    have h2 : |I * y0| ≤ B * (|n| + |y1| + |y2| + |y3|) := by
      rw [abs_mul, abs_of_nonneg hI]
      exact mul_le_mul hIB hy0n (abs_nonneg _) hB0
    have := abs_add_le (z * (S + y0)) (I * y0)
    have hz0 := abs_nonneg z
    have hr0 : 0 ≤ |n| + |y1| + |y2| + |y3| := by positivity
    nlinarith
  have hy1 : |y1| ≤ A1 := by simp only [hA1]; linarith [abs_nonneg y2]
  have hy2 : |y2| ≤ A1 := by simp only [hA1]; linarith [abs_nonneg y1]
  have hz : |z| ≤ A2 := by
    simp only [hA2]
    linarith [abs_nonneg n, abs_nonneg y1, abs_nonneg y2, abs_nonneg y3]
  have hy3 : |y3| ≤ A2 := by
    simp only [hA2]
    linarith [abs_nonneg n, abs_nonneg y1, abs_nonneg y2, abs_nonneg z]
  set g := z * (S + y0) + I * y0 with hgdef
  have t1 : K1 * q₂ * y1 * g ≤ η * (K1 * (S0 + 1 + B)) * (A1 * A2) := by
    calc K1 * q₂ * y1 * g ≤ |K1 * q₂ * y1 * g| := le_abs_self _
      _ = K1 * q₂ * (|y1| * |g|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hK1, abs_of_nonneg hq2]; ring
      _ ≤ K1 * η * (A1 * ((S0 + 1 + B) * A2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq2η hK1) (mul_le_mul hy1 hg (abs_nonneg _) hA10)
          (by positivity) (by positivity)
      _ = η * (K1 * (S0 + 1 + B)) * (A1 * A2) := by ring
  have t2 : K2 * q₁ * y2 * g ≤ η * (K2 * (S0 + 1 + B)) * (A1 * A2) := by
    calc K2 * q₁ * y2 * g ≤ |K2 * q₁ * y2 * g| := le_abs_self _
      _ = K2 * q₁ * (|y2| * |g|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hK2, abs_of_nonneg hq1]; ring
      _ ≤ K2 * η * (A1 * ((S0 + 1 + B) * A2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq1η hK2) (mul_le_mul hy2 hg (abs_nonneg _) hA10)
          (by positivity) (by positivity)
      _ = η * (K2 * (S0 + 1 + B)) * (A1 * A2) := by ring
  have t3 : -(K2 * y2 * (hm - hs) * Q) ≤ η * (K2 * dα * Qc) * (A1 * A2) := by
    calc -(K2 * y2 * (hm - hs) * Q) ≤ |K2 * y2 * (hm - hs) * Q| := neg_le_abs _
      _ = K2 * (|y2| * |hm - hs|) * Q := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hK2, abs_of_nonneg hQ]; ring
      _ ≤ K2 * (A1 * (dα * A2)) * (η * Qc) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hy2 (hh.trans
          (mul_le_mul_of_nonneg_left hz hdα)) (abs_nonneg _) hA10) hK2) hQc hQ (by positivity)
      _ = η * (K2 * dα * Qc) * (A1 * A2) := by ring
  have t4 : -(K2 * sb * Q * y2 * y3) ≤ η * (K2 * sb * Qc) * (A1 * A2) := by
    calc -(K2 * sb * Q * y2 * y3) ≤ |K2 * sb * Q * y2 * y3| := neg_le_abs _
      _ = K2 * sb * Q * (|y2| * |y3|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hK2, abs_of_nonneg hsb,
          abs_of_nonneg hQ]; ring
      _ ≤ K2 * sb * (η * Qc) * (A1 * A2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hQc (by positivity))
          (mul_le_mul hy2 hy3 (abs_nonneg _) hA10) (by positivity) (by positivity)
      _ = η * (K2 * sb * Qc) * (A1 * A2) := by ring
  have hAA : A1 * A2 ≤ 4 * (n ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) + 3 * z ^ 2 := by
    have q1 : A1 ^ 2 ≤ 2 * (y1 ^ 2 + y2 ^ 2) := by
      simp only [hA1]
      linarith [sq_abs y1, sq_abs y2, sq_nonneg (|y1| - |y2|)]
    have q2 : A2 ^ 2 ≤ 5 * (z ^ 2 + n ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
      have := sq_sum_five_le |z| |n| |y1| |y2| |y3|
      rw [sq_abs, sq_abs, sq_abs, sq_abs, sq_abs] at this
      simpa only [hA2] using this
    linarith [sq_nonneg (A1 - A2), sq_nonneg n, sq_nonneg y1, sq_nonneg y2, sq_nonneg y3,
      sq_nonneg z]
  have hMc : 0 ≤ η * ((K1 + K2) * (S0 + 1 + B) + K2 * dα * Qc + K2 * sb * Qc) := by
    positivity
  have := mul_le_mul_of_nonneg_left hAA hMc
  linarith

/-- The return rate `δ / (1 + α m)` is `δ α`-Lipschitz on nonnegative memories. -/
private theorem abs_ret_sub_le {δ α m I : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hm : 0 ≤ m)
    (hI : 0 ≤ I) : |δ / (1 + α * m) - δ / (1 + α * I)| ≤ δ * α * |m - I| := by
  have h1 : 0 < 1 + α * m := by positivity
  have h2 : 0 < 1 + α * I := by positivity
  have e : δ / (1 + α * m) - δ / (1 + α * I) =
      δ * α * (I - m) / ((1 + α * m) * (1 + α * I)) := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < (1 + α * m) * (1 + α * I)),
    div_le_iff₀ (by positivity), abs_mul, abs_of_pos (by positivity : 0 < δ * α), abs_sub_comm]
  have h3 : 1 ≤ (1 + α * m) * (1 + α * I) := by
    nlinarith [mul_nonneg hα.le hm, mul_nonneg hα.le hI,
      mul_nonneg (mul_nonneg hα.le hm) (mul_nonneg hα.le hI)]
  have : 0 ≤ δ * α * |m - I| := by positivity
  nlinarith

/-- For a memory kernel, the memory of a continuous history within `√D` of `c` on the window is
within `√D` of `c`. -/
private theorem memory_sub_sq_le {f : ℝ → ℝ} {τ : ℝ} (hf : IsMemoryKernel f τ) {y : ℝ → ℝ}
    {t c D : ℝ} (hyc : ContinuousOn y (Icc (t - τ) t))
    (hy : ∀ s ∈ Icc (t - τ) t, (y s - c) ^ 2 ≤ D) : (memory f τ y t - c) ^ 2 ≤ D := by
  have hτ := hf.pos
  have hD : 0 ≤ D := le_trans (sq_nonneg _) (hy t ⟨by linarith, le_rfl⟩)
  have hab : ∀ s ∈ Icc (t - τ) t, |y s - c| ≤ Real.sqrt D :=
    fun s hs => Real.abs_le_sqrt (hy s hs)
  have hup : memory f τ y t ≤ c + Real.sqrt D :=
    memory_le hf hyc fun s hs => by linarith [(abs_le.1 (hab s hs)).2]
  have hneg : memory f τ (fun s => -y s) t = -memory f τ y t := by
    simp only [memory, mul_neg, intervalIntegral.integral_neg]
  have hlo : memory f τ (fun s => -y s) t ≤ -c + Real.sqrt D :=
    memory_le hf hyc.neg fun s hs => by linarith [(abs_le.1 (hab s hs)).1]
  have habs : |memory f τ y t - c| ≤ Real.sqrt D := abs_le.2 ⟨by linarith, by linarith⟩
  calc (memory f τ y t - c) ^ 2 = |memory f τ y t - c| ^ 2 := (sq_abs _).symm
    _ ≤ Real.sqrt D ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = D := Real.sq_sqrt hD

/-- For admissible parameters, the level `S⁰ = (γ + μ) / β` of `S + σ Q` at which the prevalence is
stationary. -/
private noncomputable def sZero (P : Params) : ℝ := (P.γ + P.μ) / P.β

/-- The bound `b / μ` on the prevalence at equilibrium. -/
private noncomputable def bMax (P : Params) : ℝ := P.b / P.μ

/-- The isolated class at an endemic equilibrium for admissible parameters is at most `q₁ qC`. -/
private noncomputable def qC (P : Params) : ℝ := bMax P * sZero P / (P.lam + P.μ)

/-- The weight of the vaccinated deviation in the Lyapunov function. -/
private noncomputable def kOne (P : Params) : ℝ := 6 * P.γ / (P.ρ + P.μ)

/-- The coupling constant `K₁ λ² / (2 (ρ + μ))`. -/
private noncomputable def cLam (P : Params) : ℝ := kOne P * P.lam ^ 2 / (2 * (P.ρ + P.μ))

/-- The weight of the isolated deviation in the Lyapunov function. -/
private noncomputable def kTwo (P : Params) : ℝ := (3 * P.γ + cLam P) / (P.lam + P.μ)

/-- The coefficient `min μ (γ / 2)` of the squared deviation in the local dissipation estimate
without sensitivities. -/
private noncomputable def kap (P : Params) : ℝ := min P.μ (P.γ / 2)

/-- The constant of the terms carrying a sensitivity. -/
private noncomputable def mC (P : Params) : ℝ :=
  (kOne P + kTwo P) * (sZero P + 1 + bMax P) + kTwo P * (P.δ * P.α) * qC P +
    kTwo P * (P.σ * P.β) * qC P

/-- For `q₁, q₂ ≤ η`, `μ (V + Q)` at an endemic equilibrium for admissible parameters is at most
`η cZero`. -/
private noncomputable def cZero (P : Params) : ℝ :=
  P.μ * ((bMax P * sZero P + P.lam * qC P) / (P.ρ + P.μ) + qC P)

/-- A lower bound for the prevalence at an endemic equilibrium for small sensitivities. -/
private noncomputable def iLo (P : Params) : ℝ := (P.b - P.μ * sZero P) / (2 * (P.μ + P.γ))

/-- The constant of the uniqueness argument. -/
private noncomputable def cU (P : Params) : ℝ :=
  P.μ * ((P.ρ + P.μ + P.lam) * qC P * P.σ * (P.β + 1) +
    P.σ * bMax P * (sZero P + qC P * (P.δ * P.α)))

/-- The lower comparison constant between the Lyapunov function and the squared deviation. -/
private noncomputable def cLo (P : Params) : ℝ :=
  min (min 1 (kOne P)) (min (kTwo P) (P.γ / (P.β * bMax P))) / 2

/-- The upper comparison constant between the Lyapunov function and the squared deviation. -/
private noncomputable def cHi (P : Params) : ℝ := (1 + kOne P + kTwo P + P.γ / (P.β * iLo P)) / 2

/-- The threshold on the sensitivities. -/
private noncomputable def etaB (P : Params) : ℝ :=
  min (min 1 ((P.b - P.μ * sZero P) / (2 * (cZero P + 1))))
    (min ((P.μ + P.γ) * (P.ρ + P.μ) * (P.lam + P.μ) / (2 * (cU P + 1)))
      (min (kap P / (8 * (mC P + 1))) (kap P * cLo P / (48 * cHi P * (mC P + 1)))))

private theorem consts_pos {P : Params} (hP : P.Admissible) (hR : P.μ * sZero P < P.b) :
    0 < sZero P ∧ 0 < bMax P ∧ 0 < qC P ∧ 0 < kOne P ∧ 0 ≤ cLam P ∧ 0 < kTwo P ∧
      0 < kap P ∧ 0 ≤ mC P ∧ 0 ≤ cZero P ∧ 0 < iLo P ∧ 0 ≤ cU P ∧ 0 < cLo P ∧
      0 < cHi P := by
  have := hP.b_pos; have := hP.β_pos; have := hP.μ_pos; have := hP.γ_pos; have := hP.ρ_pos
  have := hP.lam_pos; have := hP.σ_nonneg; have := hP.δ_pos; have := hP.α_pos
  have h1 : 0 < sZero P := by unfold sZero; positivity
  have h2 : 0 < bMax P := by unfold bMax; positivity
  have h3 : 0 < qC P := by unfold qC; positivity
  have h4 : 0 < kOne P := by unfold kOne; positivity
  have h5 : 0 ≤ cLam P := by unfold cLam; positivity
  have h6 : 0 < kTwo P := by unfold kTwo; positivity
  have h7 : 0 < kap P := lt_min (by assumption) (by positivity)
  have h10 : 0 < iLo P := by unfold iLo; exact div_pos (by linarith) (by positivity)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, by unfold mC; positivity, by unfold cZero; positivity,
    h10, by unfold cU; positivity, ?_, by unfold cHi; positivity⟩
  unfold cLo
  have : 0 < P.γ / (P.β * bMax P) := by positivity
  exact div_pos (lt_min (lt_min one_pos h4) (lt_min h6 this)) two_pos

private theorem mul_le_of_le_div {η A c X : ℝ} (hη : 0 ≤ η) (hc : 0 < c) (hX : 0 ≤ X)
    (h : η ≤ A / (c * (X + 1))) : c * η * X ≤ A := by
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith [mul_nonneg hc.le hη]

private theorem etaB_facts {P : Params} (hP : P.Admissible) (hR : P.μ * sZero P < P.b) :
    0 < etaB P ∧ etaB P ≤ 1 ∧ etaB P * cZero P ≤ (P.b - P.μ * sZero P) / 2 ∧
      etaB P * cU P < (P.μ + P.γ) * (P.ρ + P.μ) * (P.lam + P.μ) ∧
      4 * (etaB P * mC P) ≤ kap P / 2 ∧ 48 * etaB P * mC P * cHi P ≤ kap P * cLo P := by
  obtain ⟨-, -, -, -, -, -, hk, hM, hZ, -, hU, hlo, hhi⟩ := consts_pos hP hR
  have := hP.μ_pos; have := hP.γ_pos; have := hP.ρ_pos; have := hP.lam_pos
  have hA : 0 < (P.μ + P.γ) * (P.ρ + P.μ) * (P.lam + P.μ) := by positivity
  have hpos : 0 < etaB P := by
    unfold etaB
    refine lt_min (lt_min one_pos (div_pos (by linarith) (by positivity)))
      (lt_min (div_pos hA (by positivity)) (lt_min (div_pos hk (by positivity))
        (div_pos (by positivity) (by positivity))))
  have e1 : etaB P ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : etaB P ≤ (P.b - P.μ * sZero P) / (2 * (cZero P + 1)) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have e3 : etaB P ≤ (P.μ + P.γ) * (P.ρ + P.μ) * (P.lam + P.μ) / (2 * (cU P + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have e4 : etaB P ≤ kap P / (8 * (mC P + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e5 : etaB P ≤ kap P * cLo P / (48 * cHi P * (mC P + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hpos, e1, ?_, ?_, ?_, ?_⟩
  · have := mul_le_of_le_div hpos.le two_pos hZ e2
    linarith
  · have := mul_le_of_le_div hpos.le two_pos hU e3
    linarith
  · have := mul_le_of_le_div hpos.le (by norm_num : (0 : ℝ) < 8) hM e4
    linarith
  · have := mul_le_of_le_div hpos.le (by positivity : (0 : ℝ) < 48 * cHi P) hM e5
    linarith

private theorem eq_facts {P : Params} (hP : P.Admissible) {x : Fin 4 → ℝ}
    (hx : IsEndemicEquilibrium P x) :
    (∀ i, 0 < x i) ∧
    P.b - P.β * x 0 * x 3 - P.q₁ * x 3 * x 0 - P.q₂ * x 3 * x 0 - P.μ * x 0 +
      P.δ / (1 + P.α * x 3) * x 2 + P.ρ * x 1 = 0 ∧
    P.q₂ * x 3 * x 0 + P.lam * x 2 - (P.ρ + P.μ) * x 1 = 0 ∧
    P.q₁ * x 3 * x 0 - P.δ / (1 + P.α * x 3) * x 2 - P.σ * P.β * x 2 * x 3 -
      (P.lam + P.μ) * x 2 = 0 ∧
    P.β * x 0 + P.σ * P.β * x 2 - (P.γ + P.μ) = 0 := by
  obtain ⟨heq, hI⟩ := hx
  have hpos : ∀ i, 0 < x i := fun i => by
    rw [eq_endemicState hP heq hI]; exact endemicState_pos hP hI i
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  have h3 := congrFun heq 3
  simp only [field, Matrix.cons_val, Pi.zero_apply] at h0 h1 h2 h3
  have e3 : P.β * x 0 + P.σ * P.β * x 2 - (P.γ + P.μ) = 0 := by
    have : x 3 * (P.β * x 0 + P.σ * P.β * x 2 - (P.γ + P.μ)) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 this).resolve_left hI.ne'
  exact ⟨hpos, by linear_combination h0, by linear_combination h1, by linear_combination h2, e3⟩

private theorem eq_bounds {P : Params} (hP : P.Admissible) {x : Fin 4 → ℝ}
    (hx : IsEndemicEquilibrium P x) {η : ℝ} (hq1 : P.q₁ ≤ η) (hq2 : P.q₂ ≤ η) :
    x 0 ≤ sZero P ∧ x 3 ≤ bMax P ∧ x 2 ≤ η * qC P ∧ P.μ * (x 1 + x 2) ≤ η * cZero P ∧
      P.b = P.μ * (x 0 + x 1 + x 2 + x 3) + P.γ * x 3 := by
  obtain ⟨hpos, f0, f1, f2, g3⟩ := eq_facts hP hx
  have := hP.b_pos; have hβ := hP.β_pos; have hμ := hP.μ_pos; have := hP.γ_pos
  have := hP.ρ_pos; have := hP.lam_pos; have hσ := hP.σ_nonneg; have := hP.δ_pos
  have := hP.α_pos
  have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2; have h3 := hpos 3
  have hsum : P.b = P.μ * (x 0 + x 1 + x 2 + x 3) + P.γ * x 3 := by
    linear_combination f0 + f1 + f2 + x 3 * g3
  have hS : x 0 ≤ sZero P := by
    unfold sZero
    rw [le_div_iff₀ hβ]
    nlinarith [mul_nonneg (mul_nonneg hσ hβ.le) h2.le]
  have hB : x 3 ≤ bMax P := by
    unfold bMax
    rw [le_div_iff₀ hμ]
    nlinarith [mul_pos hμ h0, mul_pos hμ h1, mul_pos hμ h2]
  have hIS : P.q₁ * x 3 * x 0 ≤ η * (bMax P * sZero P) := by
    have := hP.q₁_pos
    calc P.q₁ * x 3 * x 0 = P.q₁ * (x 3 * x 0) := by ring
      _ ≤ η * (bMax P * sZero P) :=
        mul_le_mul hq1 (mul_le_mul hB hS h0.le (by unfold bMax; positivity)) (by positivity)
          (by linarith)
  have hIS2 : P.q₂ * x 3 * x 0 ≤ η * (bMax P * sZero P) := by
    have := hP.q₂_pos
    calc P.q₂ * x 3 * x 0 = P.q₂ * (x 3 * x 0) := by ring
      _ ≤ η * (bMax P * sZero P) :=
        mul_le_mul hq2 (mul_le_mul hB hS h0.le (by unfold bMax; positivity)) (by positivity)
          (by linarith)
  have hQ : x 2 ≤ η * qC P := by
    have hh : 0 ≤ P.δ / (1 + P.α * x 3) * x 2 := by positivity
    have : (P.lam + P.μ) * x 2 ≤ η * (bMax P * sZero P) := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hσ hβ.le) h2.le) h3.le]
    unfold qC
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  refine ⟨hS, hB, hQ, ?_, hsum⟩
  have hV : (P.ρ + P.μ) * x 1 ≤ η * (bMax P * sZero P + P.lam * qC P) := by
    nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ P.lam)]
  have hV' : x 1 ≤ η * ((bMax P * sZero P + P.lam * qC P) / (P.ρ + P.μ)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  unfold cZero
  nlinarith [mul_le_mul_of_nonneg_left hV' hμ.le, mul_le_mul_of_nonneg_left hQ hμ.le]

/-- For small sensitivities the prevalence of an endemic equilibrium is at most that of any other
one; applied both ways, two endemic equilibria have the same prevalence. -/
private theorem eq3_le {P : Params} (hP : P.Admissible) {η : ℝ} (hη1 : η ≤ 1)
    (hq1 : P.q₁ ≤ η) (hq2 : P.q₂ ≤ η)
    (hηU : η * cU P < (P.μ + P.γ) * (P.ρ + P.μ) * (P.lam + P.μ)) {x x' : Fin 4 → ℝ}
    (hx : IsEndemicEquilibrium P x) (hx' : IsEndemicEquilibrium P x') : x 3 ≤ x' 3 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hp, -, f1, f2, g3⟩ := eq_facts hP hx
  obtain ⟨hp', -, f1', f2', g3'⟩ := eq_facts hP hx'
  obtain ⟨-, hB, -, -, hsum⟩ := eq_bounds hP hx hq1 hq2
  obtain ⟨-, -, hQ', -, hsum'⟩ := eq_bounds hP hx' hq1 hq2
  have hβ := hP.β_pos; have hμ := hP.μ_pos; have hγ := hP.γ_pos; have hρ := hP.ρ_pos
  have hlam := hP.lam_pos; have hσ := hP.σ_nonneg; have hσ1 := hP.σ_lt_one
  have hδ := hP.δ_pos; have hα := hP.α_pos; have hq1p := hP.q₁_pos; have hq2p := hP.q₂_pos
  have hb := hP.b_pos
  have hη0 : 0 ≤ η := hq1p.le.trans hq1
  have hqC : 0 ≤ qC P := by unfold qC bMax sZero; positivity
  have hbM : 0 ≤ bMax P := by unfold bMax; positivity
  have hs0p : 0 ≤ sZero P := by unfold sZero; positivity
  have hI := hp 3; have hI' := hp' 3; have hS' := hp' 0; have hQ0 := hp 2; have hQ0' := hp' 2
  set S := x 0; set V := x 1; set Q := x 2; set I := x 3
  set S' := x' 0; set V' := x' 1; set Q' := x' 2; set I' := x' 3
  set hs := P.δ / (1 + P.α * I) with hhs
  set hs' := P.δ / (1 + P.α * I') with hhs'
  set s0 := sZero P with hs0def
  have hsd : hs * (1 + P.α * I) = P.δ := div_mul_cancel₀ _ (by positivity)
  have hsd' : hs' * (1 + P.α * I') = P.δ := div_mul_cancel₀ _ (by positivity)
  have hsn0 : 0 ≤ hs := by positivity
  have hsn0' : 0 ≤ hs' := by positivity
  have hd : 0 < I - I' := by linarith
  have hdiff : (hs - hs') * (1 + P.α * I) = -(hs' * P.α * (I - I')) := by
    linear_combination hsd - hsd'
  have hs'δ : hs' ≤ P.δ := by linarith [mul_nonneg hsn0' (mul_nonneg hα.le hI'.le)]
  have hsn : hs - hs' ≤ 0 := by
    by_contra h
    push Not at h
    have : 0 < (hs - hs') * (1 + P.α * I) := mul_pos h (by positivity)
    have : 0 ≤ hs' * P.α * (I - I') := by positivity
    linarith
  have hsl : -(P.δ * P.α * (I - I')) ≤ hs - hs' := by
    have h1 : (hs - hs') * (P.α * I) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hsn (by positivity)
    have h2 : hs' * (P.α * (I - I')) ≤ P.δ * (P.α * (I - I')) :=
      mul_le_mul_of_nonneg_right hs'δ (by positivity)
    linarith
  have hS0 : S + P.σ * Q = s0 := by
    rw [hs0def, sZero, eq_div_iff hβ.ne']
    linear_combination g3
  have hS0' : S' + P.σ * Q' = s0 := by
    rw [hs0def, sZero, eq_div_iff hβ.ne']
    linear_combination g3'
  have hkQ : Q * (hs + P.σ * P.β * I + (P.lam + P.μ) + P.σ * P.q₁ * I) = P.q₁ * I * s0 := by
    linear_combination -f2 + P.q₁ * I * hS0
  have hkQ' : Q' * (hs' + P.σ * P.β * I' + (P.lam + P.μ) + P.σ * P.q₁ * I') =
      P.q₁ * I' * s0 := by
    linear_combination -f2' + P.q₁ * I' * hS0'
  have hrel : (hs + P.σ * P.β * I + (P.lam + P.μ) + P.σ * P.q₁ * I) * (Q - Q') =
      P.q₁ * s0 * (I - I') - Q' * (hs - hs') - Q' * (P.σ * (P.β + P.q₁) * (I - I')) := by
    linear_combination hkQ - hkQ'
  have hkge : 0 ≤ hs + P.σ * P.β * I + P.σ * P.q₁ * I := by positivity
  have hQη : Q' * (P.σ * (P.β + P.q₁) * (I - I')) ≤
      η * qC P * (P.σ * (P.β + 1) * (I - I')) := by
    refine mul_le_mul hQ' ?_ (by positivity) (by positivity)
    have : P.σ * (P.β + P.q₁) ≤ P.σ * (P.β + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hσ
    exact mul_le_mul_of_nonneg_right this hd.le
  have hlo : -(η * qC P * (P.σ * (P.β + 1) * (I - I'))) ≤ (P.lam + P.μ) * (Q - Q') := by
    have hA : -(η * qC P * (P.σ * (P.β + 1) * (I - I'))) ≤
        (hs + P.σ * P.β * I + (P.lam + P.μ) + P.σ * P.q₁ * I) * (Q - Q') := by
      rw [hrel]
      have : 0 ≤ P.q₁ * s0 * (I - I') := by positivity
      have : Q' * (hs - hs') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hQ0'.le hsn
      linarith
    rcases le_or_gt 0 (Q - Q') with h | h
    · have : 0 ≤ (P.lam + P.μ) * (Q - Q') := by positivity
      have : 0 ≤ η * qC P * (P.σ * (P.β + 1) * (I - I')) := by positivity
      linarith
    · have : (hs + P.σ * P.β * I + P.σ * P.q₁ * I) * (Q - Q') ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hkge h.le
      linarith
  have hhi : (P.lam + P.μ) * (Q - Q') ≤ η * (s0 + qC P * (P.δ * P.α)) * (I - I') := by
    have hA : (hs + P.σ * P.β * I + (P.lam + P.μ) + P.σ * P.q₁ * I) * (Q - Q') ≤
        η * (s0 + qC P * (P.δ * P.α)) * (I - I') := by
      rw [hrel]
      have e1 : P.q₁ * s0 * (I - I') ≤ η * s0 * (I - I') :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq1 hs0p) hd.le
      have e2 : -(Q' * (hs - hs')) ≤ η * qC P * (P.δ * P.α * (I - I')) := by
        have := mul_le_mul_of_nonneg_left hsl hQ0'.le
        have h3 : Q' * (P.δ * P.α * (I - I')) ≤ η * qC P * (P.δ * P.α * (I - I')) :=
          mul_le_mul_of_nonneg_right hQ' (by positivity)
        linarith
      have e3 : 0 ≤ Q' * (P.σ * (P.β + P.q₁) * (I - I')) := by positivity
      linarith
    rcases le_or_gt (Q - Q') 0 with h | h
    · have : (P.lam + P.μ) * (Q - Q') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      have : 0 ≤ η * (s0 + qC P * (P.δ * P.α)) * (I - I') := by positivity
      linarith
    · have : 0 ≤ (hs + P.σ * P.β * I + P.σ * P.q₁ * I) * (Q - Q') := mul_nonneg hkge h.le
      linarith
  have hIS : -(P.σ * bMax P * (η * (s0 + qC P * (P.δ * P.α)) * (I - I'))) ≤
      (P.lam + P.μ) * (I * S - I' * S') := by
    have e : (P.lam + P.μ) * (I * S - I' * S') =
        -(P.σ * I) * ((P.lam + P.μ) * (Q - Q')) + (P.lam + P.μ) * S' * (I - I') := by
      linear_combination (P.lam + P.μ) * I * hS0 - (P.lam + P.μ) * I * hS0'
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ P.σ * I)
    have h2 : P.σ * I * (η * (s0 + qC P * (P.δ * P.α)) * (I - I')) ≤
        P.σ * bMax P * (η * (s0 + qC P * (P.δ * P.α)) * (I - I')) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hσ) (by positivity)
    have h3 : 0 ≤ (P.lam + P.μ) * S' * (I - I') := by positivity
    linarith
  have hrel2 : (P.μ + P.γ) * (P.ρ + P.μ) * (P.lam + P.μ) * (I - I') =
      -P.μ * (((P.ρ + P.μ) * (1 - P.σ) + P.lam) * ((P.lam + P.μ) * (Q - Q')) +
        P.q₂ * ((P.lam + P.μ) * (I * S - I' * S'))) := by
    linear_combination -(P.ρ + P.μ) * (P.lam + P.μ) * (hsum - hsum') -
      P.μ * (P.lam + P.μ) * (P.ρ + P.μ) * (hS0 - hS0') + P.μ * (P.lam + P.μ) * (f1 - f1')
  set c := (P.ρ + P.μ) * (1 - P.σ) + P.lam with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ 1 - P.σ := by linarith
    positivity
  have hc1 : c ≤ P.ρ + P.μ + P.lam := by
    rw [hc]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ P.ρ + P.μ) hσ]
  set X := η * qC P * (P.σ * (P.β + 1) * (I - I')) with hX
  set Y := P.σ * bMax P * (η * (s0 + qC P * (P.δ * P.α)) * (I - I')) with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have k1 := mul_le_mul_of_nonneg_left hlo hc0
  have k2 := mul_le_mul_of_nonneg_left hIS hq2p.le
  have k3 : c * X ≤ (P.ρ + P.μ + P.lam) * X := mul_le_mul_of_nonneg_right hc1 hX0
  have k4 : P.q₂ * Y ≤ 1 * Y := mul_le_mul_of_nonneg_right (hq2.trans hη1) hY0
  have k5 : -((P.ρ + P.μ + P.lam) * X + Y) ≤
      c * ((P.lam + P.μ) * (Q - Q')) + P.q₂ * ((P.lam + P.μ) * (I * S - I' * S')) := by
    linarith
  have k6 := mul_le_mul_of_nonneg_left k5 hμ.le
  have hid : P.μ * ((P.ρ + P.μ + P.lam) * X + Y) = η * cU P * (I - I') := by
    rw [hX, hY, hs0def]
    unfold cU
    ring
  have k7 := mul_lt_mul_of_pos_right hηU hd
  linarith

/-- The derivative of the Lyapunov function along the field, split into the part without
sensitivities and the part carrying them. -/
private theorem dexpr_identity {b β μ γ ρ lam σ q₁ q₂ w3 K1 K2 S V Q I v0 v1 v2 v3 m hm hs
      n y1 y2 y3 z : ℝ}
    (f0 : b - β * S * I - q₁ * I * S - q₂ * I * S - μ * S + hs * Q + ρ * V = 0)
    (f1 : q₂ * I * S + lam * Q - (ρ + μ) * V = 0)
    (f2 : q₁ * I * S - hs * Q - σ * β * Q * I - (lam + μ) * Q = 0)
    (g3 : β * S + σ * β * Q - (γ + μ) = 0) (hw : w3 * β * I = γ)
    (hn : n = v0 + v1 + v2 + v3 - (S + V + Q + I)) (hy1 : y1 = v1 - V) (hy2 : y2 = v2 - Q)
    (hy3 : y3 = v3 - I) (hz : z = m - I) :
    n * ((b - β * v0 * v3 - q₁ * m * v0 - q₂ * m * v0 - μ * v0 + hm * v2 + ρ * v1) +
        (q₂ * m * v0 + lam * v2 - (ρ + μ) * v1) +
        (q₁ * m * v0 - hm * v2 - σ * β * v2 * v3 - (lam + μ) * v2) +
        (β * v0 * v3 + σ * β * v2 * v3 - (γ + μ) * v3)) +
      w3 * y3 * (β * v0 * v3 + σ * β * v2 * v3 - (γ + μ) * v3) +
      K1 * y1 * (q₂ * m * v0 + lam * v2 - (ρ + μ) * v1) +
      K2 * y2 * (q₁ * m * v0 - hm * v2 - σ * β * v2 * v3 - (lam + μ) * v2) =
    (-μ * n ^ 2 - γ * y3 ^ 2 - γ * y3 * (y1 + (1 - σ) * y2) +
      w3 * β * y3 ^ 2 * (n - y1 - (1 - σ) * y2 - y3) +
      K1 * (lam * y1 * y2 - (ρ + μ) * y1 ^ 2) - K2 * (lam + μ + hm + σ * β * v3) * y2 ^ 2) +
    (K1 * q₂ * y1 * (z * (S + (n - y1 - y2 - y3)) + I * (n - y1 - y2 - y3)) +
        K2 * q₁ * y2 * (z * (S + (n - y1 - y2 - y3)) + I * (n - y1 - y2 - y3)) -
        K2 * y2 * (hm - hs) * Q - K2 * (σ * β) * Q * y2 * y3) := by
  subst hn hy1 hy2 hy3 hz
  linear_combination (v0 + v1 + v2 + v3 - (S + V + Q + I)) * (f0 + f1 + f2 + I * g3) +
    (v3 - I) * ((v0 - S) + σ * (v2 - Q)) * hw + w3 * (v3 - I) * v3 * g3 +
    K1 * (v1 - V) * f1 + K2 * (v2 - Q) * f2

/-- **Derivative bound for the Lyapunov function.** Near an endemic equilibrium and for small
sensitivities, the derivative of the Lyapunov function along the field is at most
`-(κ / 2) E + 3 η Mc z²`, where `E` is the squared deviation and `z` the memory deviation. -/
private theorem deriv_bound {P : Params} (hP : P.Admissible) {x : Fin 4 → ℝ}
    (hx : IsEndemicEquilibrium P x) {η : ℝ} (hq1 : P.q₁ ≤ η) (hq2 : P.q₂ ≤ η)
    (hηM : 4 * (η * mC P) ≤ kap P / 2) {r : ℝ} (hr4 : r ≤ 1 / 4) (hrI : r ≤ x 3 / 32)
    (v : Fin 4 → ℝ) (m : ℝ)
    (hn : |v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)| ≤ r) (h1 : |v 1 - x 1| ≤ r)
    (h2 : |v 2 - x 2| ≤ r) (h3 : |v 3 - x 3| ≤ r) (hz : |m - x 3| ≤ r) :
    (v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)) *
        (field P m v 0 + field P m v 1 + field P m v 2 + field P m v 3) +
      P.γ / (P.β * x 3) * (v 3 - x 3) * field P m v 3 + kOne P * (v 1 - x 1) * field P m v 1 +
      kTwo P * (v 2 - x 2) * field P m v 2 ≤
    -(kap P / 2) * ((v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)) ^ 2 + (v 1 - x 1) ^ 2 +
      (v 2 - x 2) ^ 2 + (v 3 - x 3) ^ 2) + 3 * (η * mC P) * (m - x 3) ^ 2 := by
  obtain ⟨hpos, f0, f1, f2, g3⟩ := eq_facts hP hx
  obtain ⟨hS, hB, hQ, -, -⟩ := eq_bounds hP hx hq1 hq2
  have hβ := hP.β_pos; have hμ := hP.μ_pos; have hγ := hP.γ_pos; have hρ := hP.ρ_pos
  have hlam := hP.lam_pos; have hσ := hP.σ_nonneg; have hσ1 := hP.σ_lt_one
  have hδ := hP.δ_pos; have hα := hP.α_pos; have hq1p := hP.q₁_pos; have hq2p := hP.q₂_pos
  have hx3 := hpos 3
  have hb := hP.b_pos
  have hr0 : 0 ≤ r := (abs_nonneg _).trans h1
  have hm0 : 0 ≤ m := by linarith [(abs_le.1 hz).1]
  have hv3 : 0 ≤ v 3 := by linarith [(abs_le.1 h3).1]
  have hw : P.γ / (P.β * x 3) * P.β * x 3 = P.γ := by field_simp
  have hF0 : field P m v 0 = P.b - P.β * v 0 * v 3 - P.q₁ * m * v 0 - P.q₂ * m * v 0 -
      P.μ * v 0 + P.δ / (1 + P.α * m) * v 2 + P.ρ * v 1 := rfl
  have hF1 : field P m v 1 = P.q₂ * m * v 0 + P.lam * v 2 - (P.ρ + P.μ) * v 1 := rfl
  have hF2 : field P m v 2 = P.q₁ * m * v 0 - P.δ / (1 + P.α * m) * v 2 -
      P.σ * P.β * v 2 * v 3 - (P.lam + P.μ) * v 2 := rfl
  have hF3 : field P m v 3 = P.β * v 0 * v 3 + P.σ * P.β * v 2 * v 3 - (P.γ + P.μ) * v 3 := rfl
  rw [hF0, hF1, hF2, hF3]
  have key := dexpr_identity (v0 := v 0) (v1 := v 1) (v2 := v 2) (v3 := v 3) (m := m)
    (hm := P.δ / (1 + P.α * m)) (K1 := kOne P) (K2 := kTwo P) f0 f1 f2 g3 hw rfl rfl rfl rfl
    rfl
  have hK1 : kOne P * (P.ρ + P.μ) = 6 * P.γ := by unfold kOne; field_simp
  have hc : cLam P * (2 * (P.ρ + P.μ)) = kOne P * P.lam ^ 2 := by unfold cLam; field_simp
  have hK2 : kTwo P * (P.lam + P.μ) = 3 * P.γ + cLam P := by unfold kTwo; field_simp
  have hK10 : 0 ≤ kOne P := by unfold kOne; positivity
  have hcL : 0 ≤ cLam P := by unfold cLam; positivity
  have hK20 : 0 ≤ kTwo P := by unfold kTwo; positivity
  have hwb : P.γ / (P.β * x 3) * P.β = P.γ / x 3 := by field_simp
  have hwr : P.γ / (P.β * x 3) * P.β * (4 * r) ≤ P.γ / 8 := by
    rw [hwb, div_mul_eq_mul_div, div_le_iff₀ hx3]
    have := mul_le_mul_of_nonneg_left hrI hγ.le
    linarith
  have hext : 0 ≤ P.δ / (1 + P.α * m) + P.σ * P.β * v 3 := by positivity
  have lin := lin_le hγ (by linarith : 0 < P.ρ + P.μ) hσ hσ1.le (by positivity) hwr hK1 hK10
    hc hK2 hK20 hext hn h1 h2 h3
  have hy0 : |v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3) - (v 1 - x 1) - (v 2 - x 2) -
      (v 3 - x 3)| ≤ 1 := by
    have e : v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3) - (v 1 - x 1) - (v 2 - x 2) -
        (v 3 - x 3) = (v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)) - (v 1 - x 1) -
        (v 2 - x 2) - (v 3 - x 3) := rfl
    have ha := abs_sub (v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3) - (v 1 - x 1) -
      (v 2 - x 2)) (v 3 - x 3)
    have hb := abs_sub (v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3) - (v 1 - x 1))
      (v 2 - x 2)
    have hc' := abs_sub (v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)) (v 1 - x 1)
    linarith
  have hqC : 0 ≤ qC P := by unfold qC bMax sZero; positivity
  have t7 := t7_le (K1 := kOne P) (K2 := kTwo P) (S0 := sZero P) (B := bMax P)
    (hm := P.δ / (1 + P.α * m)) (hs := P.δ / (1 + P.α * x 3)) (dα := P.δ * P.α)
    (sb := P.σ * P.β) (z := m - x 3) hK10 hK20 hq1p.le hq1 hq2p.le hq2 (hpos 0).le hS
    hx3.le hB (hpos 2).le hQ hqC (abs_ret_sub_le hδ hα hm0 hx3.le) (by positivity)
    (by positivity) hy0
  have hmC : mC P = (kOne P + kTwo P) * (sZero P + 1 + bMax P) + kTwo P * (P.δ * P.α) * qC P +
      kTwo P * (P.σ * P.β) * qC P := rfl
  rw [← hmC] at t7
  have hE : 0 ≤ (v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)) ^ 2 + (v 1 - x 1) ^ 2 +
      (v 2 - x 2) ^ 2 + (v 3 - x 3) ^ 2 := by positivity
  have hkap : kap P = min P.μ (P.γ / 2) := rfl
  rw [← hkap] at lin
  have := mul_le_mul_of_nonneg_right hηM hE
  linarith

/-- The squared deviation `E` of a state from `x`, in the coordinates `N, V, Q, I`. -/
private noncomputable def devSq (x v : Fin 4 → ℝ) : ℝ :=
  (v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)) ^ 2 + (v 1 - x 1) ^ 2 + (v 2 - x 2) ^ 2 +
    (v 3 - x 3) ^ 2

/-- The Lyapunov function at an endemic equilibrium `x`. -/
private noncomputable def lyapE (P : Params) (x v : Fin 4 → ℝ) : ℝ :=
  (v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)) ^ 2 / 2 +
    P.γ / (P.β * x 3) * (v 3 - x 3) ^ 2 / 2 + kOne P * (v 1 - x 1) ^ 2 / 2 +
    kTwo P * (v 2 - x 2) ^ 2 / 2

/-- The derivative of the Lyapunov function along the field with memory `m`. -/
private noncomputable def lyapD (P : Params) (x v : Fin 4 → ℝ) (m : ℝ) : ℝ :=
  (v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)) *
      (field P m v 0 + field P m v 1 + field P m v 2 + field P m v 3) +
    P.γ / (P.β * x 3) * (v 3 - x 3) * field P m v 3 + kOne P * (v 1 - x 1) * field P m v 1 +
    kTwo P * (v 2 - x 2) * field P m v 2

private theorem sq_le_devSq (x v : Fin 4 → ℝ) (i : Fin 4) :
    (v i - x i) ^ 2 ≤ 4 * devSq x v := by
  unfold devSq
  have h1 := sq_nonneg (v 1 - x 1)
  have h2 := sq_nonneg (v 2 - x 2)
  have h3 := sq_nonneg (v 3 - x 3)
  have hn := sq_nonneg (v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3))
  fin_cases i
  · change (v 0 - x 0) ^ 2 ≤ _
    have e : v 0 - x 0 = (v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)) - (v 1 - x 1) -
        (v 2 - x 2) - (v 3 - x 3) := by ring
    rw [e]
    linarith [sq_nonneg ((v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)) + (v 1 - x 1)),
      sq_nonneg ((v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)) + (v 2 - x 2)),
      sq_nonneg ((v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)) + (v 3 - x 3)),
      sq_nonneg ((v 1 - x 1) - (v 2 - x 2)), sq_nonneg ((v 1 - x 1) - (v 3 - x 3)),
      sq_nonneg ((v 2 - x 2) - (v 3 - x 3))]
  · change (v 1 - x 1) ^ 2 ≤ _
    linarith
  · change (v 2 - x 2) ^ 2 ≤ _
    linarith
  · change (v 3 - x 3) ^ 2 ≤ _
    linarith

private theorem devSq_le {x v : Fin 4 → ℝ} {δ : ℝ} (h : ∀ i, |v i - x i| ≤ δ) :
    devSq x v ≤ 19 * δ ^ 2 := by
  unfold devSq
  have hs : ∀ i, (v i - x i) ^ 2 ≤ δ ^ 2 := fun i =>
    sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2
  have hn : (v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)) ^ 2 ≤ (4 * δ) ^ 2 := by
    have e : v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3) =
        (v 0 - x 0) + (v 1 - x 1) + (v 2 - x 2) + (v 3 - x 3) := by ring
    rw [e]
    have a0 := abs_le.1 (h 0); have a1 := abs_le.1 (h 1)
    have a2 := abs_le.1 (h 2); have a3 := abs_le.1 (h 3)
    exact sq_le_sq' (by linarith) (by linarith)
  linarith [hs 1, hs 2, hs 3]

private theorem lyapE_bounds {P : Params} (hP : P.Admissible) (hR : P.μ * sZero P < P.b)
    {x : Fin 4 → ℝ} (hlo : P.γ / (P.β * bMax P) ≤ P.γ / (P.β * x 3))
    (hhi : P.γ / (P.β * x 3) ≤ P.γ / (P.β * iLo P)) (v : Fin 4 → ℝ) :
    cLo P * devSq x v ≤ lyapE P x v ∧ lyapE P x v ≤ cHi P * devSq x v := by
  obtain ⟨-, hbm, -, hk1, -, hk2, -, -, -, hilo, -, -, -⟩ := consts_pos hP hR
  have hβ := hP.β_pos; have hγ := hP.γ_pos
  have hG : 0 ≤ P.γ / (P.β * bMax P) := by positivity
  have hGi : 0 ≤ P.γ / (P.β * iLo P) := by positivity
  unfold devSq lyapE
  set A := (v 0 + v 1 + v 2 + v 3 - (x 0 + x 1 + x 2 + x 3)) ^ 2
  set B1 := (v 1 - x 1) ^ 2
  set B2 := (v 2 - x 2) ^ 2
  set B3 := (v 3 - x 3) ^ 2
  have hA : 0 ≤ A := sq_nonneg _
  have hB1 : 0 ≤ B1 := sq_nonneg _
  have hB2 : 0 ≤ B2 := sq_nonneg _
  have hB3 : 0 ≤ B3 := sq_nonneg _
  have c1 : cLo P ≤ 1 / 2 := by
    unfold cLo
    linarith [(min_le_left (min 1 (kOne P)) (min (kTwo P) (P.γ / (P.β * bMax P)))).trans
      (min_le_left 1 (kOne P))]
  have c2 : cLo P ≤ kOne P / 2 := by
    unfold cLo
    linarith [(min_le_left (min 1 (kOne P)) (min (kTwo P) (P.γ / (P.β * bMax P)))).trans
      (min_le_right 1 (kOne P))]
  have c3 : cLo P ≤ kTwo P / 2 := by
    unfold cLo
    linarith [(min_le_right (min 1 (kOne P)) (min (kTwo P) (P.γ / (P.β * bMax P)))).trans
      (min_le_left (kTwo P) (P.γ / (P.β * bMax P)))]
  have c4 : cLo P ≤ P.γ / (P.β * x 3) / 2 := by
    unfold cLo
    linarith [(min_le_right (min 1 (kOne P)) (min (kTwo P) (P.γ / (P.β * bMax P)))).trans
      (min_le_right (kTwo P) (P.γ / (P.β * bMax P)))]
  have d1 : 1 / 2 ≤ cHi P := by unfold cHi; linarith
  have d2 : kOne P / 2 ≤ cHi P := by unfold cHi; linarith
  have d3 : kTwo P / 2 ≤ cHi P := by unfold cHi; linarith
  have d4 : P.γ / (P.β * x 3) / 2 ≤ cHi P := by unfold cHi; linarith
  constructor
  · have := mul_le_mul_of_nonneg_right c1 hA
    have := mul_le_mul_of_nonneg_right c2 hB1
    have := mul_le_mul_of_nonneg_right c3 hB2
    have := mul_le_mul_of_nonneg_right c4 hB3
    linarith
  · have := mul_le_mul_of_nonneg_right d1 hA
    have := mul_le_mul_of_nonneg_right d2 hB1
    have := mul_le_mul_of_nonneg_right d3 hB2
    have := mul_le_mul_of_nonneg_right d4 hB3
    linarith

private theorem lyapE_hasDerivWithinAt {P : Params} {f : ℝ → ℝ} {τ : ℝ}
    {u : ℝ → Fin 4 → ℝ} (hu : IsSolution P f τ u) (x : Fin 4 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => lyapE P x (u s))
      (lyapD P x (u t) (memory f τ (fun s => u s 3) t)) (Ici t) t := by
  have h0 := hu.hasDerivWithinAt_apply 0 ht
  have h1 := hu.hasDerivWithinAt_apply 1 ht
  have h2 := hu.hasDerivWithinAt_apply 2 ht
  have h3 := hu.hasDerivWithinAt_apply 3 ht
  have hN := (((h0.add h1).add h2).add h3).sub_const (x 0 + x 1 + x 2 + x 3)
  have hA := (hN.pow 2).div_const 2
  have hB := (((h3.sub_const (x 3)).pow 2).const_mul (P.γ / (P.β * x 3))).div_const 2
  have hC := (((h1.sub_const (x 1)).pow 2).const_mul (kOne P)).div_const 2
  have hD := (((h2.sub_const (x 2)).pow 2).const_mul (kTwo P)).div_const 2
  refine (((hA.add hB).add hC).add hD).congr_deriv ?_
  simp only [lyapD, Pi.add_apply]
  ring

private theorem lyapE_continuousOn {P : Params} {f : ℝ → ℝ} {τ : ℝ} {u : ℝ → Fin 4 → ℝ}
    (hu : IsSolution P f τ u) (x : Fin 4 → ℝ) :
    ContinuousOn (fun s => lyapE P x (u s)) (Ici (-τ)) := by
  have h0 := hu.continuousOn_apply 0
  have h1 := hu.continuousOn_apply 1
  have h2 := hu.continuousOn_apply 2
  have h3 := hu.continuousOn_apply 3
  exact (((((((h0.add h1).add h2).add h3).sub continuousOn_const).pow 2).div_const 2).add
    ((((h3.sub continuousOn_const).pow 2).const_smul (P.γ / (P.β * x 3))).div_const 2)).add
    ((((h1.sub continuousOn_const).pow 2).const_smul (kOne P)).div_const 2) |>.add
    ((((h2.sub continuousOn_const).pow 2).const_smul (kTwo P)).div_const 2)

/-- **Local asymptotic stability for small sensitivities.** For admissible parameters with
`μ S⁰ < b`, sensitivities at most `etaB P` and a memory kernel, every endemic equilibrium is
locally asymptotically stable: the Lyapunov function decays exponentially by the Halanay
comparison. -/
private theorem las {P : Params} (hP : P.Admissible) (hR : P.μ * sZero P < P.b)
    {f : ℝ → ℝ} {τ : ℝ} (hf : IsMemoryKernel f τ) (hq1 : P.q₁ ≤ etaB P)
    (hq2 : P.q₂ ≤ etaB P) {x : Fin 4 → ℝ} (hx : IsEndemicEquilibrium P x) :
    IsLocallyAsymptoticallyStable (IsSolution P f τ) x := by
  obtain ⟨hηpos, -, hηZ, -, hηM, hηH⟩ := etaB_facts hP hR
  obtain ⟨-, hbm, -, -, -, -, hkap, hmc, -, hilo, -, hclo, hchi⟩ := consts_pos hP hR
  obtain ⟨hpos, -, -, -, -⟩ := eq_facts hP hx
  obtain ⟨hS, hB, -, hμVQ, hsum⟩ := eq_bounds hP hx hq1 hq2
  have hτ := hf.pos
  have hβ := hP.β_pos; have hγ := hP.γ_pos; have hμ := hP.μ_pos
  have hx3 := hpos 3
  have hIlo : iLo P ≤ x 3 := by
    unfold iLo
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hS hμ.le]
  have hw3lo : P.γ / (P.β * bMax P) ≤ P.γ / (P.β * x 3) :=
    div_le_div_of_nonneg_left hγ.le (by positivity) (mul_le_mul_of_nonneg_left hB hβ.le)
  have hw3hi : P.γ / (P.β * x 3) ≤ P.γ / (P.β * iLo P) :=
    div_le_div_of_nonneg_left hγ.le (by positivity) (mul_le_mul_of_nonneg_left hIlo hβ.le)
  have hWE := lyapE_bounds hP hR hw3lo hw3hi
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (1 / 4) (x 3 / 32) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_min (by norm_num) (by positivity)
  have hr4 : r ≤ 1 / 4 := by rw [hr]; exact min_le_left _ _
  have hrI : r ≤ x 3 / 32 := by rw [hr]; exact min_le_right _ _
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = cLo P * r ^ 2 := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = kap P / (2 * cHi P) := ⟨_, rfl⟩
  obtain ⟨bH, hbH⟩ : ∃ bH : ℝ, bH = 3 * (etaB P * mC P) / cLo P := ⟨_, rfl⟩
  obtain ⟨γH, hγH⟩ : ∃ γH : ℝ, γH = min (a / 4) (1 / (2 * τ)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hbH0 : 0 ≤ bH := by rw [hbH]; positivity
  have hγH0 : 0 < γH := by rw [hγH]; exact lt_min (by positivity) (by positivity)
  have haC : a * cHi P = kap P / 2 := by rw [ha]; field_simp
  have hexp : Real.exp (γH * τ) < 2 := by
    have h1 : γH * τ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right
        (show γH ≤ 1 / (2 * τ) from hγH ▸ min_le_right _ _) hτ.le
      rwa [show 1 / (2 * τ) * τ = 1 / 2 by field_simp] at this
    have h2 : 0 < γH * τ := by positivity
    have h3 := Real.exp_bound_div_one_sub_of_interval' h2 (by linarith)
    have h4 : 1 / (1 - γH * τ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hhal : 2 * bH * Real.exp (γH * τ) < a - γH := by
    have h1 : 2 * bH * Real.exp (γH * τ) ≤ 4 * bH := by nlinarith
    have h2 : 4 * bH ≤ a / 2 := by
      rw [hbH, ha, show 4 * (3 * (etaB P * mC P) / cLo P) = 12 * (etaB P * mC P) / cLo P by ring,
        show kap P / (2 * cHi P) / 2 = kap P / (4 * cHi P) by ring,
        div_le_div_iff₀ hclo (by positivity)]
      linarith
    have h3 : γH ≤ a / 4 := hγH ▸ min_le_left _ _
    linarith
  have decay : ∀ u : ℝ → Fin 4 → ℝ, IsSolution P f τ u → ∀ M, 0 ≤ M → 2 * M < L →
      (∀ s ∈ Icc (-τ) 0, lyapE P x (u s) ≤ M) →
      ∀ t, 0 ≤ t → lyapE P x (u t) ≤ M * Real.exp (-γH * t) := by
    intro u hu M hM hML hhist
    refine halanay (L := L) (w' := fun t => lyapD P x (u t) (memory f τ (fun s => u s 3) t))
      hτ.le hγH0
      hbH0 hhal hM ?_ (lyapE_continuousOn hu x) (fun t ht => lyapE_hasDerivWithinAt hu x ht) ?_
      hhist
    · have := mul_le_mul_of_nonneg_left hexp.le hM
      linarith
    intro t ht K hKL hK
    have hEs : ∀ s ∈ Icc (t - τ) t, devSq x (u s) ≤ K / cLo P := fun s hs => by
      rw [le_div_iff₀ hclo]
      linarith [(hWE (u s)).1, hK s hs]
    have hKr : K / cLo P ≤ r ^ 2 := by
      rw [div_le_iff₀ hclo]
      linarith
    have hEt := (hEs t ⟨by linarith, le_rfl⟩).trans hKr
    have habs : ∀ c : ℝ, c ^ 2 ≤ devSq x (u t) → |c| ≤ r := fun c hc =>
      abs_le_of_sq_le_sq (hc.trans hEt) hr0.le
    have hn := habs (u t 0 + u t 1 + u t 2 + u t 3 - (x 0 + x 1 + x 2 + x 3)) (by
      unfold devSq
      linarith [sq_nonneg (u t 1 - x 1), sq_nonneg (u t 2 - x 2), sq_nonneg (u t 3 - x 3)])
    have h1 := habs (u t 1 - x 1) (by
      unfold devSq
      linarith [sq_nonneg (u t 0 + u t 1 + u t 2 + u t 3 - (x 0 + x 1 + x 2 + x 3)),
        sq_nonneg (u t 2 - x 2), sq_nonneg (u t 3 - x 3)])
    have h2 := habs (u t 2 - x 2) (by
      unfold devSq
      linarith [sq_nonneg (u t 0 + u t 1 + u t 2 + u t 3 - (x 0 + x 1 + x 2 + x 3)),
        sq_nonneg (u t 1 - x 1), sq_nonneg (u t 3 - x 3)])
    have h3 := habs (u t 3 - x 3) (by
      unfold devSq
      linarith [sq_nonneg (u t 0 + u t 1 + u t 2 + u t 3 - (x 0 + x 1 + x 2 + x 3)),
        sq_nonneg (u t 1 - x 1), sq_nonneg (u t 2 - x 2)])
    have hcont : ContinuousOn (fun s => u s 3) (Icc (t - τ) t) :=
      (hu.continuousOn_apply 3).mono fun s hs => by
        simp only [mem_Ici]
        linarith [hs.1]
    have hz2 : (memory f τ (fun s => u s 3) t - x 3) ^ 2 ≤ K / cLo P :=
      memory_sub_sq_le hf hcont fun s hs => by
        have h := hEs s hs
        unfold devSq at h
        linarith [sq_nonneg (u s 0 + u s 1 + u s 2 + u s 3 - (x 0 + x 1 + x 2 + x 3)),
          sq_nonneg (u s 1 - x 1), sq_nonneg (u s 2 - x 2)]
    have hz := abs_le_of_sq_le_sq (hz2.trans hKr) hr0.le
    have hD := deriv_bound hP hx hq1 hq2 hηM hr4 hrI (u t) _ hn h1 h2 h3 hz
    change lyapD P x (u t) (memory f τ (fun s => u s 3) t) ≤ -a * lyapE P x (u t) + bH * K
    have hD' : lyapD P x (u t) (memory f τ (fun s => u s 3) t) ≤
        -(kap P / 2) * devSq x (u t) +
          3 * (etaB P * mC P) * (memory f τ (fun s => u s 3) t - x 3) ^ 2 := hD
    have k1 : a * lyapE P x (u t) ≤ kap P / 2 * devSq x (u t) := by
      have := mul_le_mul_of_nonneg_left (hWE (u t)).2 ha0.le
      rw [← mul_assoc, haC] at this
      exact this
    have k2 : 3 * (etaB P * mC P) * (memory f τ (fun s => u s 3) t - x 3) ^ 2 ≤ bH * K := by
      have e : bH * K = 3 * (etaB P * mC P) * (K / cLo P) := by rw [hbH]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hz2 (by positivity)
    linarith
  have hist : ∀ u : ℝ → Fin 4 → ℝ, ∀ δ, 0 < δ → (∀ s ≤ 0, dist (u s) x < δ) →
      ∀ s ∈ Icc (-τ) 0, lyapE P x (u s) ≤ 19 * cHi P * δ ^ 2 := by
    intro u δ hδ hd s hs
    have hi : ∀ i, |u s i - x i| ≤ δ := fun i => by
      have := (dist_pi_lt_iff hδ).1 (hd s hs.2) i
      rw [Real.dist_eq] at this
      exact this.le
    have := mul_le_mul_of_nonneg_left (devSq_le hi) hchi.le
    linarith [(hWE (u s)).2]
  have bound : ∀ u : ℝ → Fin 4 → ℝ, ∀ M t, lyapE P x (u t) ≤ M → ∀ i,
      cLo P * (u t i - x i) ^ 2 ≤ 4 * M := fun u M t hW i => by
    have := mul_le_mul_of_nonneg_left (sq_le_devSq x (u t) i) hclo.le
    linarith [(hWE (u t)).1]
  have hA0 : 0 < 19 * cHi P := by positivity
  refine ⟨fun ε hε => ?_, ?_⟩
  · obtain ⟨δ, hδ⟩ : ∃ δ : ℝ,
        δ = min 1 (min (L / (4 * (19 * cHi P))) (ε ^ 2 * cLo P / (8 * (19 * cHi P)))) :=
      ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
    have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
    have hδ2 : δ * (4 * (19 * cHi P)) ≤ L := by
      rw [← le_div_iff₀ (by positivity), hδ]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hδ3 : δ * (8 * (19 * cHi P)) ≤ ε ^ 2 * cLo P := by
      rw [← le_div_iff₀ (by positivity), hδ]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hsq : δ ^ 2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_right hδ0.le hδ1
    have hM0 : 0 ≤ 19 * cHi P * δ ^ 2 := by positivity
    have hMδ : 19 * cHi P * δ ^ 2 ≤ 19 * cHi P * δ := mul_le_mul_of_nonneg_left hsq hA0.le
    refine ⟨δ, hδ0, fun u hu hd t ht => ?_⟩
    have hdec := decay u hu _ hM0 (by linarith) (hist u δ hδ0 hd) t ht
    have he : Real.exp (-γH * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_nonneg hγH0.le ht; linarith)
    have hW : lyapE P x (u t) ≤ 19 * cHi P * δ ^ 2 := by
      have := mul_le_mul_of_nonneg_left he hM0
      linarith
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    refine abs_lt_of_sq_lt_sq ?_ hε.le
    have hb := bound u _ t hW i
    have hεc : 0 < ε ^ 2 * cLo P := by positivity
    have : cLo P * (u t i - x i) ^ 2 < cLo P * ε ^ 2 := by linarith
    exact lt_of_mul_lt_mul_left this hclo.le
  · obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 (L / (4 * (19 * cHi P))) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; exact lt_min one_pos (by positivity)
    have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
    have hδ2 : δ * (4 * (19 * cHi P)) ≤ L := by
      rw [← le_div_iff₀ (by positivity), hδ]
      exact min_le_right _ _
    have hsq : δ ^ 2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_right hδ0.le hδ1
    have hM0 : 0 ≤ 19 * cHi P * δ ^ 2 := by positivity
    have hMδ : 19 * cHi P * δ ^ 2 ≤ 19 * cHi P * δ := mul_le_mul_of_nonneg_left hsq hA0.le
    refine ⟨δ, hδ0, fun u hu hd => ?_⟩
    rw [tendsto_pi_nhds]
    intro i
    set M := 19 * cHi P * δ ^ 2 with hM
    have hbd : ∀ t, 0 ≤ t → (u t i - x i) ^ 2 ≤ 4 * M / cLo P * Real.exp (-γH * t) := by
      intro t ht
      have hdec := decay u hu M hM0 (by linarith) (hist u δ hδ0 hd) t ht
      have hb := bound u _ t hdec i
      rw [div_mul_eq_mul_div, le_div_iff₀ hclo]
      linarith
    have hlim : Tendsto (fun t => 4 * M / cLo P * Real.exp (-γH * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -γH * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (4 * M / cLo P)
      simpa using h2
    have hsq0 : Tendsto (fun t => (u t i - x i) ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _)
        (eventually_atTop.2 ⟨0, hbd⟩) hlim
    have habs : Tendsto (fun t => ‖u t i - x i‖) atTop (𝓝 0) := by
      have := hsq0.sqrt
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using this
    exact tendsto_iff_norm_sub_tendsto_zero.2 habs

/-- **Stability of the endemic equilibrium for small behavioral sensitivities.** For admissible
parameters with `R₀ > 1` and a memory kernel `f` with window `τ`, there is `η > 0` such that for
all `q₁, q₂ ∈ (0, η)` the model with these sensitivities has exactly one endemic equilibrium,
and it is locally asymptotically stable for the solutions of that model.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 5, Proposition 5. -/
public theorem exists_isLocallyAsymptoticallyStable_endemic {P : Params} (hP : P.Admissible)
    (hR : 1 < reproductionNumber P) {f : ℝ → ℝ} {τ : ℝ} (hf : IsMemoryKernel f τ) :
    ∃ η > 0, ∀ q₁ q₂ : ℝ, 0 < q₁ → q₁ < η → 0 < q₂ → q₂ < η →
      ∃ x, {y | IsEndemicEquilibrium { P with q₁ := q₁, q₂ := q₂ } y} = {x} ∧
        IsLocallyAsymptoticallyStable (IsSolution { P with q₁ := q₁, q₂ := q₂ } f τ) x
    := by
  have hβ := hP.β_pos
  have hR' : P.μ * sZero P < P.b := by
    have hμγ : 0 < P.μ * (P.γ + P.μ) := by have := hP.μ_pos; have := hP.γ_pos; positivity
    unfold reproductionNumber at hR
    rw [one_lt_div hμγ] at hR
    unfold sZero
    rw [mul_div_assoc', div_lt_iff₀ hβ]
    linarith
  obtain ⟨hηpos, hη1, -, hηU, -, -⟩ := etaB_facts hP hR'
  refine ⟨etaB P, hηpos, fun q₁ q₂ hq1 hq1η hq2 hq2η => ?_⟩
  have hP' : ({ P with q₁ := q₁, q₂ := q₂ } : Params).Admissible :=
    ⟨hP.b_pos, hP.β_pos, hP.μ_pos, hP.γ_pos, hP.ρ_pos, hP.lam_pos, hP.σ_nonneg, hP.σ_lt_one,
      hq1, hq2, hP.δ_pos, hP.α_pos⟩
  have hRq : 1 < reproductionNumber ({ P with q₁ := q₁, q₂ := q₂ } : Params) := hR
  obtain ⟨x, hx⟩ := exists_isEndemicEquilibrium_of_one_lt hP' hRq
  have hq1' : ({ P with q₁ := q₁, q₂ := q₂ } : Params).q₁ ≤
      etaB ({ P with q₁ := q₁, q₂ := q₂ } : Params) := hq1η.le
  have hq2' : ({ P with q₁ := q₁, q₂ := q₂ } : Params).q₂ ≤
      etaB ({ P with q₁ := q₁, q₂ := q₂ } : Params) := hq2η.le
  refine ⟨x, ?_, las hP' hR' hf hq1' hq2' hx⟩
  ext y
  constructor
  · intro hy
    have h1 := eq3_le hP' hη1 hq1' hq2' hηU hx hy
    have h2 := eq3_le hP' hη1 hq1' hq2' hηU hy hx
    have h3 : y 3 = x 3 := le_antisymm h2 h1
    rw [mem_singleton_iff, eq_endemicState hP' hy.1 hy.2, eq_endemicState hP' hx.1 hx.2, h3]
  · rintro rfl
    exact hx

end WantedExt.Biology.Epidemiology.MemoryDrivenSVQIWanted
