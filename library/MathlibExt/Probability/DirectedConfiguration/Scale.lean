/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.DirectedConfiguration.Matching
public import Mathlib.Analysis.Real.Sqrt

/-!
# Degree statistics for stationary meeting times

All the quantities below are deterministic functions of the two prescribed degree sequences;
they do not depend on a sampled matching or require any degree-distribution limit.

Source: Avena, Capannoli, Hazra and Quattropani, arXiv:2308.01832v2, (2.20)–(2.21),
(3.1)–(3.3) and (3.6). The meeting-time scale is used for nonempty graphs with minimum
out-degree at least two and uniformly bounded degrees.
-/

@[expose] public section

namespace DirectedConfiguration.Degrees

variable {n : ℕ} (d : Degrees n)

/-- Number of directed edges. -/
def edges : ℕ := ∑ x, d.outDeg x

/-- Mean degree. -/
noncomputable def delta : ℝ := (d.edges : ℝ) / n

/-- In-degree second moment divided by the mean degree. -/
noncomputable def beta : ℝ := (∑ x, (d.inDeg x : ℝ) ^ 2) / d.edges

/-- Mean reciprocal out-degree seen from a uniform in-stub. -/
noncomputable def rho : ℝ := (∑ x, (d.inDeg x : ℝ) / d.outDeg x) / d.edges

/-- Mean in/out-degree ratio seen from a uniform in-stub. -/
noncomputable def gamma : ℝ := (∑ x, (d.inDeg x : ℝ) ^ 2 / d.outDeg x) / d.edges

/-- The deterministic factor for the rescaled stationary diagonal mass is
`p = ((γ − ρ) / (1 − ρ) + β − 1) / δ`, in terms of the prescribed degree statistics
(Avena et al., (3.1)). -/
noncomputable def diagonalFactor : ℝ :=
  ((d.gamma - d.rho) / (1 - d.rho) + d.beta - 1) / d.delta

/-- The inhomogeneity parameter of the prescribed degrees is
`q = (γ − ρ) / (γ − ρ + (β − 1)(1 − ρ))` (Avena et al., (3.2)). -/
noncomputable def q : ℝ :=
  (d.gamma - d.rho) / (d.gamma - d.rho + (d.beta - 1) * (1 - d.rho))

/-- The deterministic factor for short returns to the diagonal is
`r = ρ / (ρ − q(1 − √(1 − ρ)))`, where `q` is the inhomogeneity parameter
(Avena et al., (3.3)). -/
noncomputable def returnFactor : ℝ := d.rho / (d.rho - d.q * (1 - √(1 - d.rho)))

/-- The coefficient `ϑₙ` of (3.6); it may vary with `n`. -/
noncomputable def theta : ℝ := d.returnFactor / d.diagonalFactor

/-- The common time scale for meeting, coalescence and consensus in Theorem 3.1 and
Corollary 3.2: one half of the vertex count times `ϑₙ`. -/
noncomputable def timeScale : ℝ := d.theta * n / 2

private theorem sum_in_real : ∑ x, (d.inDeg x : ℝ) = d.edges := by
  exact_mod_cast d.balance.symm

private theorem edges_pos [NeZero n] : 0 < (d.edges : ℝ) := by
  exact_mod_cast Finset.sum_pos (fun x _ => d.out_pos x) Finset.univ_nonempty

/-- The size-biased in-degree mean is at least the mean degree. -/
theorem delta_le_beta [NeZero n] : d.delta ≤ d.beta := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hm := d.edges_pos
  have hmean : (n : ℝ) * d.delta = d.edges := by unfold delta; field_simp
  have hv := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n)))
    (fun x _ => sq_nonneg ((d.inDeg x : ℝ) - d.delta))
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_in_real, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hv
  apply (le_div_iff₀ hm).2
  nlinarith [congrArg (· * d.delta) hmean]

private theorem two_le_delta [NeZero n] (hmin : ∀ x, 2 ≤ d.outDeg x) : 2 ≤ d.delta := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  apply (le_div_iff₀ hn).2
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun x _ => hmin x)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [mul_comm]; exact_mod_cast h

/-- The in-stub weighted degree ratio is at least one. Clearing its denominator gives
the sum of `(in-out)²/out` over the vertices, since the two degree sums are equal. -/
theorem one_le_gamma [NeZero n] : 1 ≤ d.gamma := by
  have h := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n)))
    (fun x _ => div_nonneg (sq_nonneg ((d.inDeg x : ℝ) - d.outDeg x))
      (Nat.cast_nonneg (d.outDeg x)))
  have hterm (x : Fin n) : ((d.inDeg x : ℝ) - d.outDeg x) ^ 2 / d.outDeg x =
      (d.inDeg x : ℝ) ^ 2 / d.outDeg x - 2 * d.inDeg x + d.outDeg x := by
    have := Nat.cast_ne_zero (R := ℝ) |>.mpr (d.out_pos x).ne'
    field_simp; ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Nat.cast_sum, ← d.balance] at h
  apply (le_div_iff₀ d.edges_pos).2
  change 0 ≤ _ - 2 * (d.edges : ℝ) + d.edges at h
  linarith

/-- With at least two out-stubs per vertex, the inverse out-degree averaged over in-stubs
belongs to `(0,1/2]`, even when some in-degrees vanish. -/
theorem rho_bounds [NeZero n] (hmin : ∀ x, 2 ≤ d.outDeg x) : 0 < d.rho ∧ d.rho ≤ 1 / 2 := by
  have hm := d.edges_pos
  have hex : ∃ x, 0 < d.inDeg x := by
    by_contra! hz
    have hzero (x : Fin n) : d.inDeg x = 0 := Nat.eq_zero_of_le_zero (hz x)
    have he : d.edges = 0 := by rw [edges, d.balance]; simp [hzero]
    simp [he] at hm
  obtain ⟨x, hx⟩ := hex
  constructor
  · apply div_pos _ hm
    apply Finset.sum_pos' (fun _ _ => by positivity)
    exact ⟨x, Finset.mem_univ _, div_pos (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr (d.out_pos x))⟩
  · apply (div_le_iff₀ hm).2
    calc
      _ ≤ ∑ i, (d.inDeg i : ℝ) / 2 := by
        apply Finset.sum_le_sum; intro i _
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hmin i)
      _ = _ := by rw [← Finset.sum_div, sum_in_real]; ring

/-- Under the DCM lower bound the normalizing time is strictly positive: all the divisions
in (3.1)–(3.6) are on their intended domains. -/
theorem timeScale_pos [NeZero n] (hmin : ∀ x, 2 ≤ d.outDeg x) : 0 < d.timeScale := by
  obtain ⟨hρ, hhalf⟩ := d.rho_bounds hmin
  have hδ := d.two_le_delta hmin
  have hβ := d.delta_le_beta
  have hγ := d.one_le_gamma
  have hdiff : 0 < d.gamma - d.rho := by linarith
  have hr : 0 < 1 - d.rho := by linarith
  have hb : 0 < d.beta - 1 := by linarith
  have ht := mul_pos hb hr
  have hden := add_pos hdiff ht
  have hq0 : 0 < d.q := div_pos hdiff hden
  have hq1 : d.q ≤ 1 := (div_le_one hden).2 (by linarith)
  have hpp : 0 < d.diagonalFactor := by
    apply div_pos _ (by linarith)
    linarith [div_pos hdiff hr]
  have hs := Real.sq_sqrt hr.le
  have hs0 := Real.sqrt_pos.mpr hr
  have hs1 : √(1 - d.rho) < 1 := by nlinarith
  have hsl : 1 - √(1 - d.rho) < d.rho := by nlinarith [mul_pos hs0 (sub_pos.mpr hs1)]
  have hqr := mul_le_mul_of_nonneg_right hq1 (sub_nonneg.mpr hs1.le)
  have hrr : 0 < d.returnFactor := div_pos hρ (by linarith)
  have hθ := div_pos hrr hpp
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  exact div_pos (mul_pos hθ hn) (by norm_num)

private theorem out_regular_stats [NeZero n] {k : ℕ} (h : ∀ x, d.outDeg x = k) :
    d.delta = k ∧ d.rho = 1 / k ∧ d.gamma = d.beta / k := by
  have hm := d.edges_pos
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have he : d.edges = n * k := by simp [edges, h]
  refine ⟨?_, ?_, ?_⟩
  · simp [delta, he, hn]
  · simp only [rho, h, ← Finset.sum_div, sum_in_real]
    field_simp
  · simp only [gamma, h, ← Finset.sum_div, beta]; ring

private theorem sqrt_ratio {a : ℝ} (ha : 1 < a) :
    √(a / (a - 1)) = 1 / √(1 - 1 / a) := by
  have h : a / (a - 1) = (1 - 1 / a)⁻¹ := by field_simp
  rw [h, Real.sqrt_inv]; simp only [one_div]

/-- On a nonempty vertex set with balanced degree sums, if every out-degree equals `k ≥ 2`,
then `ϑ = √(k(k − 1)) / (β − 1)` and `0 < ϑ ≤ √(k / (k − 1))`. Here `β` is the sum of
squared in-degrees divided by the number of edges (Avena et al., Corollary 3.4). -/
theorem theta_out_regular [NeZero n] {k : ℕ} (hk : 2 ≤ k) (hout : ∀ x, d.outDeg x = k) :
    d.theta = √((k : ℝ) * (k - 1)) / (d.beta - 1) ∧
      0 < d.theta ∧ d.theta ≤ √((k : ℝ) / (k - 1)) := by
  obtain ⟨hδ, hρ, hγ⟩ := d.out_regular_stats hout
  have ha : 1 < (k : ℝ) := by exact_mod_cast hk
  have hkβ : (k : ℝ) ≤ d.beta := hδ ▸ d.delta_le_beta
  have hb : 0 < d.beta - 1 := by linarith
  have hc : 0 < 1 - 1 / (k : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; exact ha
  have hp : d.diagonalFactor = (d.beta - 1) / (k - 1) := by
    rw [diagonalFactor, hδ, hρ, hγ]; field_simp; ring
  have hq : d.q = 1 / k := by
    rw [q, hρ, hγ]
    have hden : 0 < d.beta / k - 1 / k + (d.beta - 1) * (1 - 1 / k) := by
      rw [← sub_div]; positivity
    field_simp; ring
  have hs := Real.sqrt_pos.mpr hc
  have hr : d.returnFactor = 1 / √(1 - 1 / (k : ℝ)) := by
    rw [returnFactor, hρ, hq]
    have hden : 1 / (k : ℝ) - 1 / k * (1 - √(1 - 1 / (k : ℝ))) =
        (1 / k) * √(1 - 1 / (k : ℝ)) := by ring
    rw [hden]; field_simp
  have ht : d.theta = √((k : ℝ) / (k - 1)) * ((k - 1) / (d.beta - 1)) := by
    rw [theta, hr, hp, sqrt_ratio ha, div_div_eq_mul_div, mul_div_assoc]
  have hprod : √((k : ℝ) / (k - 1)) * (k - 1) = √((k : ℝ) * (k - 1)) := by
    have hk1 : 0 < (k : ℝ) - 1 := by linarith
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), div_mul_eq_mul_div]
    have hs1 := Real.sqrt_pos.mpr hk1
    apply (div_eq_iff hs1.ne').2
    rw [mul_assoc, Real.mul_self_sqrt hk1.le]
  rw [ht, ← mul_div_assoc, hprod]
  refine ⟨rfl, by positivity, ?_⟩
  rw [← hprod, mul_div_assoc]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) ((div_le_one hb).2 (by linarith))

/-- On a nonempty vertex set, if every in-degree and every out-degree equals the same
integer `k ≥ 2`, then `ϑ = √(k / (k − 1))` and `1 < ϑ ≤ √2` (Avena et al., Corollary 3.3). -/
theorem theta_regular [NeZero n] {k : ℕ} (hk : 2 ≤ k) (hout : ∀ x, d.outDeg x = k)
    (hin : ∀ x, d.inDeg x = k) :
    d.theta = √((k : ℝ) / (k - 1)) ∧ 1 < d.theta ∧ d.theta ≤ √2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have ha : 1 < (k : ℝ) := by exact_mod_cast hk
  have he : d.edges = n * k := by simp [edges, hout]
  have hβ : d.beta = k := by simp [beta, hin, he]; field_simp
  have ht := (d.theta_out_regular hk hout).1
  rw [hβ, Real.sqrt_mul (by positivity)] at ht
  have hk1 : 0 < (k : ℝ) - 1 := by linarith
  have hs := Real.sqrt_pos.mpr hk1
  have hval : d.theta = √((k : ℝ) / (k - 1)) := by
    rw [ht, Real.sqrt_div (by positivity)]
    field_simp; exact Real.sq_sqrt hk1.le
  rw [hval]
  refine ⟨rfl, ?_, Real.sqrt_le_sqrt ((div_le_iff₀ hk1).2 ?_)⟩
  · calc
      (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ < _ := Real.sqrt_lt_sqrt (by norm_num) ((lt_div_iff₀ hk1).2 (by linarith))
  · have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith

/-- On a nonempty vertex set, if the in-degree equals the out-degree at every vertex
and every out-degree is at least two, then `ϑ = (β / δ − 1 + √(1 − 1 / δ))⁻¹`. Here `δ` is
the mean degree and `β` is the sum of squared in-degrees divided by the number of edges
(Avena et al., Corollary 3.6). -/
theorem theta_eulerian [NeZero n] (hmin : ∀ x, 2 ≤ d.outDeg x)
    (he : ∀ x, d.inDeg x = d.outDeg x) :
    d.theta = (d.beta / d.delta - 1 + √(1 - 1 / d.delta))⁻¹ := by
  have hm := d.edges_pos
  have hdeg : ∀ x, (d.outDeg x : ℝ) ≠ 0 := fun x => Nat.cast_ne_zero.mpr (d.out_pos x).ne'
  have hδ := d.two_le_delta hmin
  have hρ : d.rho = 1 / d.delta := by simp [rho, he, hdeg, delta]
  have hγ : d.gamma = 1 := by
    simpa [gamma, he, sq, hdeg, ← Nat.cast_sum, edges] using
      (by exact_mod_cast hm.ne' : (∑ x, d.outDeg x) ≠ 0)
  have hb := d.delta_le_beta
  have hbpos : 0 < d.beta := by linarith
  have hdpos : 0 < d.delta := by linarith
  have hc : 0 < 1 - 1 / d.delta := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hs := Real.sqrt_pos.mpr hc
  have hp : d.diagonalFactor = d.beta / d.delta := by
    rw [diagonalFactor, hρ, hγ, div_self hc.ne']; ring
  have hq : d.q = 1 / d.beta := by
    rw [q, hρ, hγ]
    have hf : 1 - 1 / d.delta + (d.beta - 1) * (1 - 1 / d.delta) =
        d.beta * (1 - 1 / d.delta) := by ring
    rw [hf, mul_comm d.beta, div_mul_eq_div_div, div_self hc.ne']
  have hratio : 1 ≤ d.beta / d.delta := (one_le_div (by linarith)).2 hb
  have hden : 0 < d.beta / d.delta - 1 + √(1 - 1 / d.delta) := by linarith
  rw [theta, hp, returnFactor, hq, hρ]
  have haux : 1 / d.delta - 1 / d.beta * (1 - √(1 - 1 / d.delta)) =
      (d.beta / d.delta - 1 + √(1 - 1 / d.delta)) / d.beta := by field_simp; ring
  rw [haux]
  generalize (d.beta / d.delta - 1 + √(1 - 1 / d.delta)) = z at hden ⊢
  field_simp

end DirectedConfiguration.Degrees
