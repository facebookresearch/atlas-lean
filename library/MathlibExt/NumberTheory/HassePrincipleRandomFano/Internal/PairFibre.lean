/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Minors

/-!
# Norms of monomial vectors and fibres of evaluation at two points
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open Finset MvPolynomial MeasureTheory
open MathlibExt.AlgebraicGeometry.Bezout (linearForm)

variable {d n : ℕ}

/-- The degree-`d` coefficient vector of a real monomial of coefficient one has norm at most one. -/
lemma norm_cvec_monomial (μ : Fin (n + 1) →₀ ℕ) : ‖cvec (d := d) (monomial μ (1 : ℝ))‖ ≤ 1 := by
  classical
  rw [EuclideanSpace.norm_eq]
  by_cases hμ : μ.degree = d
  · have : ∑ m : Mon d n, ‖(cvec (d := d) (monomial μ (1 : ℝ))) m‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨μ, hμ⟩]
      · simp [cvec]
      · intro m _ hm
        simp only [cvec, PiLp.toLp_apply, coeff_monomial]
        rw [ite_eq_right]; · simp
        intro e; exact hm (Subtype.ext e.symm)
      · simp
    rw [this, Real.sqrt_one]
  · have : ∑ m : Mon d n, ‖(cvec (d := d) (monomial μ (1 : ℝ))) m‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      simp only [cvec, PiLp.toLp_apply, coeff_monomial]
      rw [ite_eq_right]; · simp
      intro e; exact hμ (e ▸ m.2)
    rw [this, Real.sqrt_zero]; exact zero_le_one

/-- The absolute value of each coordinate of an integer vector is at most its Euclidean length. -/
lemma abs_le_pnorm (c : Fin (n + 1) → ℤ) (i : Fin (n + 1)) : |(c i : ℝ)| ≤ pnorm n c := by
  simpa [pnorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using
    PiLp.norm_apply_le (WithLp.toLp 2 fun j => (c j : ℝ)) i

/-- The degree-`d` coefficient norm of the product of two integer linear forms and a monomial is at
most `(n+1)²` times the product of the norms of the linear coefficient vectors. -/
private lemma norm_prod_le (c c' : Fin (n + 1) → ℤ) (μ : Fin (n + 1) →₀ ℕ) :
    ‖toE (cvecZ (d := d) (linZ c * linZ c' * monomial μ 1))‖ ≤
      (n + 1) ^ 2 * (pnorm n c * pnorm n c') := by
  classical
  rw [toE_cvecZ, map_prod]
  have hexp : linearForm (fun i => (c i : ℝ)) * linearForm (fun i => (c' i : ℝ)) *
      monomial μ (1 : ℝ) = ∑ i, ∑ j, C ((c i : ℝ) * c' j) * (X i * X j * monomial μ 1) := by
    rw [linearForm, linearForm, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  have hmono : ∀ i j, X i * X j * monomial μ (1 : ℝ) =
      monomial (μ + Finsupp.single i 1 + Finsupp.single j 1) 1 := by
    intro i j
    rw [X, X, monomial_mul_monomial, monomial_mul_monomial]
    simp only [mul_one]
    congr 1; abel
  rw [hexp]
  have hlin : ∀ (P : MvPolynomial (Fin (n + 1)) ℝ) (r : ℝ), cvec (d := d) (C r * P) =
      r • cvec P := fun P r => cvec_C_mul r P
  have hsum : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ),
      cvec (d := d) (∑ i ∈ s, f i) = ∑ i ∈ s, cvec (f i) := fun s f =>
    map_sum (cvecL (d := d) (n := n)) f s
  rw [hsum]
  calc ‖∑ i, cvec (d := d) (∑ j, C ((c i : ℝ) * c' j) * (X i * X j * monomial μ 1))‖
      ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), pnorm n c * pnorm n c' := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [hsum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [hlin, norm_smul, Real.norm_eq_abs, abs_mul, hmono]
        calc |(c i : ℝ)| * |(c' j : ℝ)| * ‖cvec (d := d) (monomial (μ + Finsupp.single i 1 +
              Finsupp.single j 1) (1 : ℝ))‖ ≤ |(c i : ℝ)| * |(c' j : ℝ)| * 1 := by
              gcongr; exact norm_cvec_monomial _
          _ ≤ pnorm n c * pnorm n c' := by
              rw [mul_one]
              exact mul_le_mul (abs_le_pnorm c i) (abs_le_pnorm c' j) (abs_nonneg _)
                (Real.sqrt_nonneg _)
    _ = (n + 1) ^ 2 * (pnorm n c * pnorm n c') := by simp; ring

/-- The pure power monomial. -/
noncomputable def powMon (k : Fin (n + 1)) : Mon d n :=
  ⟨Finsupp.single k d, by simp [Finsupp.degree_single]⟩

/-- The monomial `X_k^(d-1) X_j` for `d ≥ 1`. -/
noncomputable def mixMon (hd : 1 ≤ d) (k j : Fin (n + 1)) : Mon d n :=
  ⟨Finsupp.single k (d - 1) + Finsupp.single j 1, by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega⟩

private lemma prod_single_pow (x : Fin (n + 1) → ℤ) (k : Fin (n + 1)) (e : ℕ) :
    ∏ i, x i ^ (Finsupp.single k e i) = x k ^ e := by
  classical
  rw [Finset.prod_eq_single k]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

/-- The pure power coordinate of `nu x` at index `k` is `x k ^ d`. -/
lemma nu_powMon (x : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    nu x (powMon (d := d) (n := n) k) = x k ^ d :=
  prod_single_pow x k d

/-- For `d ≥ 1`, the mixed coordinate of `nu x` at `k,j` is `x k ^ (d - 1) * x j`. -/
lemma nu_mixMon (hd : 1 ≤ d) (x : Fin (n + 1) → ℤ) (k j : Fin (n + 1)) :
    nu x (mixMon (n := n) hd k j) = x k ^ (d - 1) * x j := by
  simp only [nu, mixMon, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, prod_single_pow,
    pow_one]

private lemma gram_eq_zero_of {x y : Fin (n + 1) → ℤ} {k : Fin (n + 1)} (hk : y k ≠ 0)
    (h : ∀ j, x k * y j = x j * y k) : gram x y = 0 := by
  have hk' : (y k : ℝ) ≠ 0 := by exact_mod_cast hk
  set c : ℝ := x k / y k
  have hc : ∀ j, (x j : ℝ) = c * y j := by
    intro j
    have := h j
    have e : (x k : ℝ) * y j = x j * y k := by exact_mod_cast this
    simp only [c]; field_simp; linarith
  have h1 : ∑ j, (x j : ℝ) ^ 2 = c ^ 2 * ∑ j, (y j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [hc j]; ring
  have h2 : ∑ j, (x j : ℝ) * y j = c * ∑ j, (y j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [hc j]; ring
  rw [gram, h1, h2]; ring

/-- For `d ≥ 1`, `y ≠ 0` and `gram x y ≠ 0`, the gcd of monomial minors is nonzero. -/
lemma vgcd_ne_zero (hd : 1 ≤ d) {x y : Fin (n + 1) → ℤ} (hy : y ≠ 0) (hg : gram x y ≠ 0) :
    vgcd (d := d) x y ≠ 0 := by
  intro h0
  have hall : ∀ p, vminor (d := d) x y p = 0 := fun p =>
    Finset.gcd_eq_zero_iff.mp h0 p (Finset.mem_univ p)
  obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  by_cases hxk : x k = 0
  · obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
      by_contra h; push Not at h
      apply hg; refine gram_eq_zero_of hk fun j => ?_
      simp [h]
    have := hall (powMon l, powMon k)
    simp only [vminor, nu_powMon, hxk, zero_pow (by omega : d ≠ 0), zero_mul, sub_zero] at this
    exact pow_ne_zero _ hl (by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ hk))
  · apply hg
    refine gram_eq_zero_of hk fun j => ?_
    by_cases hjk : j = k
    · subst hjk; ring
    have := hall (powMon k, mixMon hd k j)
    simp only [vminor, nu_powMon, nu_mixMon hd x k j, nu_mixMon hd y k j] at this
    have hfac : x k ^ d * (y k ^ (d - 1) * y j) - x k ^ (d - 1) * x j * y k ^ d =
        (x k * y k) ^ (d - 1) * (x k * y j - x j * y k) := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    rw [hfac] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (pow_ne_zero _ (mul_ne_zero hxk hk))
    · linarith

/-- The value pair for `toE g` consists of the two integer evaluations cast to `ℝ`. -/
lemma vals_toE (x y : Fin (n + 1) → ℤ) (g : Vec d n) :
    vals x y (toE g) = ![(ev d n g x : ℝ), (ev d n g y : ℝ)] := by
  ext i; fin_cases i <;> simp [vals, ev_eq_inner]

/-- A nonzero gcd of monomial minors implies surjectivity of the real evaluation pair. -/
lemma vals_surjective {x y : Fin (n + 1) → ℤ} (hv : vgcd (d := d) x y ≠ 0) :
    Function.Surjective (vals (d := d) x y) := by
  obtain ⟨g₁, h₁x, h₁y⟩ := exists_preimage (d := d) (x := x) (y := y)
    (dvd_refl (vgcd (d := d) x y)) (dvd_zero _)
  obtain ⟨g₂, h₂x, h₂y⟩ := exists_preimage (d := d) (x := x) (y := y)
    (dvd_zero (vgcd (d := d) x y)) (dvd_refl _)
  have hv' : (vgcd (d := d) x y : ℝ) ≠ 0 := by exact_mod_cast hv
  intro v
  refine ⟨(v 0 / vgcd (d := d) x y) • toE g₁ + (v 1 / vgcd (d := d) x y) • toE g₂, ?_⟩
  rw [map_add, map_smul, map_smul, vals_toE, vals_toE, h₁x, h₁y, h₂x, h₂y]
  ext i; fin_cases i <;> simp [hv']

private lemma finrank_ker_vals {x y : Fin (n + 1) → ℤ} (hv : vgcd (d := d) x y ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (vals (d := d) x y)) = Fintype.card (Mon d n) - 2 := by
  have := LinearMap.finrank_range_add_finrank_ker (vals (d := d) x y)
  rw [LinearMap.range_eq_top.mpr (vals_surjective hv), finrank_top, Module.finrank_fin_fun,
    finrank_euclideanSpace] at this
  omega

/-- For `d ≥ 2` and two nonzero, non-proportional `K`-balanced points with `K ≥ 0`, an upper bound
for fibres realised by `g` at radius `A > 0`, and a lower bound when `A > ρ + ‖u‖`, where `u` has
the same values as `g` and `ρ = (#Mon - 2)(n + 1)²K²`. -/
theorem pair_fibre (hd : 2 ≤ d) {x y : Fin (n + 1) → ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hg : gram x y ≠ 0) {K : ℝ} (hK : 0 ≤ K) (hbx : Bal n K x) (hby : Bal n K y) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (A : ℝ) (g : Vec d n) (u : Sp d n),
      vals x y u = vals x y (toE g) → 0 < A →
      cnt (forms d n A) x y (ev d n g x) (ev d n g y) ≤
          κ * (A + ((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K)) + ‖u‖) ^
            (Fintype.card (Mon d n) - 2) ∧
      (0 < A - ((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K)) - ‖u‖ →
        κ * (A - ((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K)) - ‖u‖) ^
            (Fintype.card (Mon d n) - 2) ≤
          cnt (forms d n A) x y (ev d n g x) (ev d n g y)) := by
  classical
  obtain ⟨ℓ, hℓ, hℓx⟩ := hbx
  obtain ⟨ℓ', hℓ', hℓy⟩ := hby
  have hspan := span_Spair hd hx hy hg hℓ (fun j => (hℓx j).1) hℓ' (fun j => (hℓy j).1)
  have hSZ : Spair (d := d) ℓ ℓ' ⊆ Zint d n := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  have hD : ∀ v ∈ Spair (d := d) ℓ ℓ', ‖v‖ ≤ (n + 1) ^ 2 * (K * K) := by
    rintro _ ⟨⟨i, j, μ⟩, rfl⟩
    refine (norm_prod_le _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hℓx i).2 (hℓy j).2 (Real.sqrt_nonneg _) hK)
      (by positivity)
  obtain ⟨r, Φ, hinj, hrange, hint, hρ, hr⟩ := exists_param _ _ hspan hSZ hD
  rw [finrank_ker_vals (vgcd_ne_zero (by omega) hy hg)] at hr
  rw [← hr]
  set ρ : ℝ := (r : ℝ) * ((n + 1) ^ 2 * (K * K))
  have hρ0 : 0 ≤ ρ := by positivity
  have hFfin : {t : Fin r → ℝ | Φ t ∈ Zint d n ∧ ∀ i, 0 ≤ t i ∧ t i < 1}.Finite := by
    refine Set.Finite.of_finite_image ?_ hinj.injOn
    refine (zint_finite (d := d) (n := n) ρ).subset ?_
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    exact ⟨ht, hρ t ht'⟩
  set F := hFfin.toFinset
  have hF : ∀ t, t ∈ F ↔ Φ t ∈ Zint d n ∧ ∀ i, 0 ≤ t i ∧ t i < 1 := fun t => by
    simp [F]
  have hcard : 1 ≤ F.card := Finset.card_pos.mpr ⟨0, (hF 0).mpr ⟨by simp [(Zint d n).zero_mem],
    fun i => by simp⟩⟩
  have hfin := zint_finite (d := d) (n := n)
  have hker : ∀ (g : Vec d n) (u : Sp d n), vals x y u = vals x y (toE g) →
      u - toE g ∈ LinearMap.range Φ := by
    intro g u h
    rw [hrange, LinearMap.mem_ker, map_sub, h, sub_self]
  have hgZ : ∀ g : Vec d n, toE g ∈ Zint d n := fun g => ⟨g, rfl⟩
  have hω : MeasureTheory.volume {t : Fin r → ℝ | ‖Φ t‖ ≤ 1} ≠ ⊤ := by
    intro htop
    have h0 : (0 : Sp d n) - toE 0 ∈ LinearMap.range Φ := by
      rw [show toE (0 : Vec d n) = (0 : Sp d n) by ext m; simp [toE], sub_zero]
      exact Submodule.zero_mem _
    have h := FanoCount.le_fibre (Zint d n) Φ hinj hint F hF hfin hρ (hgZ 0) h0 (ρ + 1)
      (by simp)
    rw [show ρ + 1 - ρ - ‖(0 : Sp d n)‖ = 1 by simp] at h
    simp only [one_pow, ENNReal.ofReal_one, one_mul] at h
    rw [htop, ENNReal.mul_top (by exact_mod_cast (show F.card ≠ 0 by omega))] at h
    exact ENNReal.natCast_ne_top _ (top_le_iff.mp h)
  refine ⟨F.card * (MeasureTheory.volume {t : Fin r → ℝ | ‖Φ t‖ ≤ 1}).toReal, by positivity,
    fun A g u hu hA => ⟨?_, fun hA' => ?_⟩⟩
  · rw [cnt_eq, ← hrange]
    have h := FanoCount.fibre_le (Zint d n) Φ hinj hint F hF hfin hρ
      (hgZ g) (hker g u hu) A (by positivity)
    have hne : (F.card : ENNReal) * (ENNReal.ofReal ((A + ρ + ‖u‖) ^ r) *
        MeasureTheory.volume {t : Fin r → ℝ | ‖Φ t‖ ≤ 1}) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω)
    have := ENNReal.toReal_mono hne h
    rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  · rw [cnt_eq, ← hrange]
    have h := FanoCount.le_fibre (Zint d n) Φ hinj hint F hF hfin hρ (hgZ g) (hker g u hu) A hA'
    have hne : (({u' : Sp d n | u' ∈ Zint d n ∧ u' - toE g ∈ LinearMap.range Φ ∧
        ‖u'‖ ≤ A}.ncard : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have := ENNReal.toReal_mono hne h
    rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at this
    linarith

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
