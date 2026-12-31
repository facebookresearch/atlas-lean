/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.MvPolynomial.BinarySexticSignFibers
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-!
# Tests for `MvPolynomial.binarySexticSignFibers`

Includes:
- A concrete example satisfying all hypotheses of the theorem:
  `f₂ = x^2 + y^2`, `f₃ = x^3`, `f₄ = (1/4) (2 x^4 + x^2 y^2 + 2 y^4)`,
  `ξ = x^2 + y^2`, `η = y^3`, with `D = (x^2 + y^2)^3 + y^6` proved squarefree.
- Hypothesis-sharpness check using `f₂ = x^2` (dropping both `Squarefree D` and the nonsquare
  hypothesis, with `η = 0`), where the fiber collapses to cardinality `2`.
-/

open MvPolynomial

namespace MathlibExtTest.Algebra.MvPolynomial.BinarySexticSignFibersTests

private noncomputable def x : MvPolynomial (Fin 2) ℝ := X 0
private noncomputable def y : MvPolynomial (Fin 2) ℝ := X 1

private lemma x_hom : x.IsHomogeneous 1 := isHomogeneous_X ℝ (0 : Fin 2)
private lemma y_hom : y.IsHomogeneous 1 := isHomogeneous_X ℝ (1 : Fin 2)

private lemma f₂_hom : (x ^ 2 + y ^ 2).IsHomogeneous 2 :=
  (x_hom.pow 2).add (y_hom.pow 2)

private lemma f₂_nonneg (p : Fin 2 → ℝ) : 0 ≤ (x ^ 2 + y ^ 2).eval p := by
  simp [x, y]
  positivity

private lemma weight_one_fin2 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

private lemma f₂_not_sq :
    ¬ ∃ l : MvPolynomial (Fin 2) ℝ, l.IsHomogeneous 1 ∧ x ^ 2 + y ^ 2 = l ^ 2 := by
  rintro ⟨l, hlhom, hl⟩
  have h1 := congrArg (MvPolynomial.eval ![1, (0 : ℝ)]) hl
  have h2 := congrArg (MvPolynomial.eval ![0, (1 : ℝ)]) hl
  have h3 := congrArg (MvPolynomial.eval ![1, (1 : ℝ)]) hl
  have hlin : l.eval ![1, 1] = l.eval ![1, 0] + l.eval ![0, 1] := by
    have hneq : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := by
      intro h; have := DFunLike.congr_fun h 0; simp at this
    have heq : l = C (l.coeff (Finsupp.single 0 1)) * x + C (l.coeff (Finsupp.single 1 1)) * y := by
      ext m
      by_cases hm0 : m = Finsupp.single 0 1
      · subst hm0; simp [x, y, coeff_X, hneq.symm]
      · by_cases hm1 : m = Finsupp.single 1 1
        · subst hm1; simp [x, y, coeff_X, hneq]
        · have hcoeff : l.coeff m = 0 := by
            by_contra hc
            have hdeg := hlhom hc
            rw [weight_one_fin2] at hdeg
            have hcases : (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
            rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · exact hm0 (by ext i; fin_cases i <;> simp [h0, h1])
            · exact hm1 (by ext i; fin_cases i <;> simp [h0, h1])
          rw [hcoeff]
          simp [x, y, coeff_X, Ne.symm hm0, Ne.symm hm1]
    rw [heq]
    simp [x, y]
  simp [x, y] at h1 h2 h3
  have hmul : l.eval ![1, 0] * l.eval ![0, 1] = 0 := by rw [hlin] at h3; linarith
  rcases mul_eq_zero.mp hmul with h | h
  · rw [h] at h1; norm_num at h1
  · rw [h] at h2; norm_num at h2

private lemma f₂_ndvd_x3 : ¬ (x ^ 2 + y ^ 2) ∣ x ^ 3 := by
  rintro ⟨q, hq⟩
  let φ : MvPolynomial (Fin 2) ℝ →+* ℂ :=
    MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) ![1, Complex.I]
  have h := congrArg φ hq
  simp [φ, x, y, Complex.I_sq] at h

private lemma ev1_separable :
    Polynomial.Separable ((Polynomial.X ^ 2 + 1 : Polynomial ℝ) ^ 3 + 1) := by
  set p : Polynomial ℝ := (Polynomial.X ^ 2 + 1) ^ 3 + 1
  have hp_deriv : p.derivative =
      Polynomial.C (6 : ℝ) * Polynomial.X * (Polynomial.X ^ 2 + 1) ^ 2 := by
    simp only [p, Polynomial.derivative_add, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, add_zero, mul_one,
      map_ofNat]
    norm_num [Polynomial.C_ofNat]
    ring
  rw [Polynomial.Separable, hp_deriv]
  have hcopX : IsCoprime p Polynomial.X := by
    refine ⟨Polynomial.C (1 / 2 : ℝ),
      Polynomial.C (-1 / 2 : ℝ) * (Polynomial.X ^ 5 + 3 * Polynomial.X ^ 3 + 3 * Polynomial.X),
      ?_⟩
    have hc : Polynomial.C (1 / 2 : ℝ) * 2 = (1 : Polynomial ℝ) := by
      rw [show (2 : Polynomial ℝ) = Polynomial.C (2 : ℝ) from (map_ofNat Polynomial.C 2).symm,
        ← map_mul]
      norm_num
    have hneg : Polynomial.C (-1 / 2 : ℝ) = -Polynomial.C (1 / 2 : ℝ) := by
      rw [← map_neg]; norm_num
    rw [hneg]
    simp only [p]
    linear_combination hc
  have hcopQ : IsCoprime p (Polynomial.X ^ 2 + 1) := by
    refine ⟨1, -(Polynomial.X ^ 2 + 1) ^ 2, ?_⟩
    simp only [p]; ring
  have hcop6 : IsCoprime p (Polynomial.C (6 : ℝ)) :=
    ⟨0, Polynomial.C (1 / 6 : ℝ), by rw [zero_mul, zero_add, ← map_mul]; norm_num⟩
  exact (hcop6.mul_right hcopX).mul_right hcopQ.pow_right

private lemma isHomogeneous_of_dvd {D g : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hD : D.IsHomogeneous d) (hD0 : D ≠ 0) (hdvd : g ∣ D) :
    ∃ k, g.IsHomogeneous k := by
  rcases hdvd with ⟨h, rfl⟩
  have hg0 : g ≠ 0 := fun hg => hD0 (by simp [hg])
  have hh0 : h ≠ 0 := fun hh => hD0 (by simp [hh])
  have hgne : g.support.Nonempty := support_nonempty.mpr hg0
  have hhne : h.support.Nonempty := support_nonempty.mpr hh0
  let deg : (Fin 2 →₀ ℕ) → ℕ := fun m => Finsupp.degree m
  have hdeg_add : ∀ m₁ m₂ : Fin 2 →₀ ℕ,
      deg (m₁ + m₂) = deg m₁ + deg m₂ := fun m₁ m₂ =>
    map_add Finsupp.degree m₁ m₂
  have hdeg_eq_weight : ∀ m : Fin 2 →₀ ℕ, Finsupp.weight 1 m = deg m := fun m => by
    change Finsupp.weight (fun _ : Fin 2 => 1) m = Finsupp.degree m
    rw [Finsupp.degree_eq_weight_one]
  have hcomp_mul : ∀ r : ℕ, homogeneousComponent r (g * h) =
      ∑ p ∈ g.support ×ˢ h.support,
        if deg p.1 + deg p.2 = r then monomial (p.1 + p.2) (g.coeff p.1 * h.coeff p.2) else 0 := by
    intro r
    rw [show g * h = ∑ p ∈ g.support ×ˢ h.support,
        monomial (p.1 + p.2) (g.coeff p.1 * h.coeff p.2) by
      conv_lhs => rw [g.as_sum, h.as_sum]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, monomial_mul_monomial, Finset.sum_product]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h2 : deg p.1 + deg p.2 = r
    · rw [ite_eq_left h2]
      ext m
      rw [coeff_homogeneousComponent]
      split_ifs with h1
      · rfl
      · rw [coeff_monomial, ite_eq_right]
        intro hm; subst hm
        exact h1 (by rw [map_add Finsupp.degree]; exact h2)
    · rw [ite_eq_right h2]
      ext m
      rw [coeff_homogeneousComponent]
      by_cases h1 : Finsupp.degree m = r
      · rw [ite_eq_left h1, coeff_monomial, ite_eq_right]
        · simp
        · intro hm; subst hm; exact h2 (by rw [← map_add Finsupp.degree]; exact h1)
      · rw [ite_eq_right h1]; simp
  let a := g.support.inf' hgne deg
  let b := g.support.sup' hgne deg
  let c := h.support.inf' hhne deg
  let e := h.support.sup' hhne deg
  have hcomp_D_eq : ∀ {r : ℕ}, r ≠ d → homogeneousComponent r (g * h) = 0 := by
    intro r hr
    ext m
    rw [coeff_homogeneousComponent]
    split_ifs with hm
    · by_contra hc
      have := hD hc
      rw [hdeg_eq_weight] at this
      exact hr (hm.symm.trans this)
    · rfl
  have hcomp_ne : ∀ {r : ℕ} {p : MvPolynomial (Fin 2) ℝ} {m : Fin 2 →₀ ℕ},
      m ∈ p.support → deg m = r → homogeneousComponent r p ≠ 0 := by
    intro r p m hm hmr h0
    have := congrArg (fun q => q.coeff m) h0
    rw [coeff_homogeneousComponent, ite_eq_left hmr] at this
    exact mem_support_iff.mp hm (by simpa using this)
  obtain ⟨m₁, hm₁, hdeg₁⟩ := Finset.exists_mem_eq_inf' hgne deg
  obtain ⟨m₂, hm₂, hdeg₂⟩ := Finset.exists_mem_eq_sup' hgne deg
  obtain ⟨n₁, hn₁, hdegn₁⟩ := Finset.exists_mem_eq_inf' hhne deg
  obtain ⟨n₂, hn₂, hdegn₂⟩ := Finset.exists_mem_eq_sup' hhne deg
  have hmin_eq : homogeneousComponent (a + c) (g * h) =
      homogeneousComponent a g * homogeneousComponent c h := by
    rw [hcomp_mul (a + c)]
    conv_rhs => rw [(homogeneousComponent a g).as_sum, (homogeneousComponent c h).as_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, monomial_mul_monomial]
    rw [← Finset.sum_product' (f := fun x y =>
      monomial (x + y) ((homogeneousComponent a g).coeff x * (homogeneousComponent c h).coeff y))]
    have hsub : (homogeneousComponent a g).support ×ˢ (homogeneousComponent c h).support ⊆
        g.support ×ˢ h.support := by
      refine Finset.product_subset_product ?_ ?_
      · intro m hm
        rw [mem_support_iff, coeff_homogeneousComponent] at hm
        split_ifs at hm with h'
        · exact mem_support_iff.mpr hm
        · exact (hm rfl).elim
      · intro m hm
        rw [mem_support_iff, coeff_homogeneousComponent] at hm
        split_ifs at hm with h'
        · exact mem_support_iff.mpr hm
        · exact (hm rfl).elim
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_product] at hp
      have hpa : Finsupp.degree p.1 = a := by
        have h1 := hp.1
        rw [mem_support_iff, coeff_homogeneousComponent] at h1
        split_ifs at h1 with h'
        · exact h'
        · exact (h1 rfl).elim
      have hpc : Finsupp.degree p.2 = c := by
        have h2 := hp.2
        rw [mem_support_iff, coeff_homogeneousComponent] at h2
        split_ifs at h2 with h'
        · exact h'
        · exact (h2 rfl).elim
      rw [ite_eq_left (by change Finsupp.degree p.1 + Finsupp.degree p.2 = a + c; omega)]
      simp only [coeff_homogeneousComponent]
      rw [ite_eq_left hpa, ite_eq_left hpc]
    · intro p hp hnp
      rw [Finset.mem_product] at hp
      have hge1 : a ≤ deg p.1 := Finset.inf'_le deg hp.1
      have hge2 : c ≤ deg p.2 := Finset.inf'_le deg hp.2
      rw [ite_eq_right]
      intro hsum
      apply hnp
      rw [Finset.mem_product, mem_support_iff, mem_support_iff,
        coeff_homogeneousComponent, coeff_homogeneousComponent,
        ite_eq_left (by change deg p.1 = a; omega), ite_eq_left (by change deg p.2 = c; omega)]
      exact ⟨mem_support_iff.mp hp.1, mem_support_iff.mp hp.2⟩
  have hmax_eq : homogeneousComponent (b + e) (g * h) =
      homogeneousComponent b g * homogeneousComponent e h := by
    rw [hcomp_mul (b + e)]
    conv_rhs => rw [(homogeneousComponent b g).as_sum, (homogeneousComponent e h).as_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, monomial_mul_monomial]
    rw [← Finset.sum_product' (f := fun x y =>
      monomial (x + y) ((homogeneousComponent b g).coeff x * (homogeneousComponent e h).coeff y))]
    have hsub : (homogeneousComponent b g).support ×ˢ (homogeneousComponent e h).support ⊆
        g.support ×ˢ h.support := by
      refine Finset.product_subset_product ?_ ?_
      · intro m hm
        rw [mem_support_iff, coeff_homogeneousComponent] at hm
        split_ifs at hm with h'
        · exact mem_support_iff.mpr hm
        · exact (hm rfl).elim
      · intro m hm
        rw [mem_support_iff, coeff_homogeneousComponent] at hm
        split_ifs at hm with h'
        · exact mem_support_iff.mpr hm
        · exact (hm rfl).elim
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_product] at hp
      have hpb : Finsupp.degree p.1 = b := by
        have h1 := hp.1
        rw [mem_support_iff, coeff_homogeneousComponent] at h1
        split_ifs at h1 with h'
        · exact h'
        · exact (h1 rfl).elim
      have hpe : Finsupp.degree p.2 = e := by
        have h2 := hp.2
        rw [mem_support_iff, coeff_homogeneousComponent] at h2
        split_ifs at h2 with h'
        · exact h'
        · exact (h2 rfl).elim
      rw [ite_eq_left (by change Finsupp.degree p.1 + Finsupp.degree p.2 = b + e; omega)]
      simp only [coeff_homogeneousComponent]
      rw [ite_eq_left hpb, ite_eq_left hpe]
    · intro p hp hnp
      rw [Finset.mem_product] at hp
      have hle1 : deg p.1 ≤ b := Finset.le_sup' deg hp.1
      have hle2 : deg p.2 ≤ e := Finset.le_sup' deg hp.2
      rw [ite_eq_right]
      intro hsum
      apply hnp
      rw [Finset.mem_product, mem_support_iff, mem_support_iff,
        coeff_homogeneousComponent, coeff_homogeneousComponent,
        ite_eq_left (by change deg p.1 = b; omega), ite_eq_left (by change deg p.2 = e; omega)]
      exact ⟨mem_support_iff.mp hp.1, mem_support_iff.mp hp.2⟩
  have hmul_min : homogeneousComponent (a + c) (g * h) ≠ 0 := by
    rw [hmin_eq]
    exact mul_ne_zero (hcomp_ne hm₁ hdeg₁.symm) (hcomp_ne hn₁ hdegn₁.symm)
  have hmul_max : homogeneousComponent (b + e) (g * h) ≠ 0 := by
    rw [hmax_eq]
    exact mul_ne_zero (hcomp_ne hm₂ hdeg₂.symm) (hcomp_ne hn₂ hdegn₂.symm)
  have hac : a + c = d := by by_contra hne; exact hmul_min (hcomp_D_eq hne)
  have hbe : b + e = d := by by_contra hne; exact hmul_max (hcomp_D_eq hne)
  have hab : a ≤ b := (Finset.inf'_le deg hm₂).trans_eq hdeg₂.symm
  have hce : c ≤ e := (Finset.inf'_le deg hn₂).trans_eq hdegn₂.symm
  refine ⟨a, fun {m} hm => ?_⟩
  have hle : a ≤ deg m := Finset.inf'_le deg (mem_support_iff.mpr hm)
  have hge : deg m ≤ b := Finset.le_sup' deg (mem_support_iff.mpr hm)
  rw [hdeg_eq_weight]
  omega

private lemma D_squarefree :
    Squarefree ((x ^ 2 + y ^ 2) ^ 3 + y ^ 6 : MvPolynomial (Fin 2) ℝ) := by
  set D : MvPolynomial (Fin 2) ℝ := (x ^ 2 + y ^ 2) ^ 3 + y ^ 6
  have hD_hom : D.IsHomogeneous 6 := (f₂_hom.pow 3).add (y_hom.pow 6)
  have hD_ne : D ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval ![1, (0 : ℝ)]) h
    simp [D, x, y] at this
  let ev1 : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1]
  have hev1_D : ev1 D = (Polynomial.X ^ 2 + 1) ^ 3 + 1 := by
    simp [ev1, D, x, y]
  have hsep : Squarefree (ev1 D) := hev1_D ▸ ev1_separable.squarefree
  intro g hg
  have hg_dvd : g ∣ D := (dvd_mul_right g g).trans hg
  obtain ⟨k, hgk⟩ := isHomogeneous_of_dvd hD_hom hD_ne hg_dvd
  have hsq : ev1 g * ev1 g ∣ ev1 D := by
    simpa [map_mul] using map_dvd ev1 hg
  have hunit : IsUnit (ev1 g) := hsep (ev1 g) hsq
  have hdeg0 : (ev1 g).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hk0 : k = 0 := by
    by_contra hk
    have hcoeff_y : ∀ m ∈ g.support, m 0 = 0 := by
      intro m hm
      by_contra hm0
      have hinj : ∀ m₁ ∈ g.support, ∀ m₂ ∈ g.support,
          m₁ 0 = m₂ 0 → m₁ = m₂ := by
        intro m₁ hm₁ m₂ hm₂ h0
        have h1 := hgk (mem_support_iff.mp hm₁)
        have h2 := hgk (mem_support_iff.mp hm₂)
        rw [weight_one_fin2] at h1 h2
        ext i; fin_cases i
        · exact h0
        · simp only [Fin.mk_one]; omega
      have hce : (ev1 g).coeff (m 0) = g.coeff m := by
        conv_lhs => rw [g.as_sum]
        rw [map_sum, show (∑ s ∈ g.support, ev1 (monomial s (g.coeff s))).coeff (m 0) =
            ∑ s ∈ g.support, (ev1 (monomial s (g.coeff s))).coeff (m 0) from
          map_sum (Polynomial.lcoeff ℝ (m 0)) _ _]
        rw [Finset.sum_eq_single m]
        · simp [ev1, eval₂Hom_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _),
            Fin.prod_univ_two]
        · intro b hb hbm
          have hne : b 0 ≠ m 0 := fun heq => hbm (hinj b hb m hm heq)
          simp [ev1, eval₂Hom_monomial,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _),
            Fin.prod_univ_two, Ne.symm hne]
        · intro hnm; exact (hnm hm).elim
      have hne0 : (ev1 g).coeff (m 0) ≠ 0 := by
        rw [hce]; exact mem_support_iff.mp hm
      have hpos : 0 < (ev1 g).natDegree :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero hm0) (Polynomial.le_natDegree_of_ne_zero hne0)
      omega
    have hy_dvd : y ∣ g := by
      rw [y]
      refine ⟨∑ m ∈ g.support, monomial (m - Finsupp.single 1 1) (g.coeff m), ?_⟩
      rw [Finset.mul_sum]
      conv_lhs => rw [g.as_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [X, monomial_mul_monomial, one_mul]
      have h1 := hgk (mem_support_iff.mp hm)
      rw [weight_one_fin2] at h1
      have hm0 := hcoeff_y m hm
      have hmeq :
          (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) + (m - Finsupp.single 1 1) = m := by
        refine Finsupp.ext fun i => ?_
        fin_cases i
        · simp [hm0]
        · simp only [Fin.mk_one, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
      rw [hmeq]
    have hy2_dvd : y ^ 2 ∣ D := by
      have : y * y ∣ g * g := mul_dvd_mul hy_dvd hy_dvd
      simpa [sq] using this.trans hg
    rcases hy2_dvd with ⟨r, hr⟩
    have hval := congrArg (MvPolynomial.eval ![1, (0 : ℝ)]) hr
    simp [D, x, y] at hval
  have hgc : g = C (g.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [coeff_C, ite_eq_right (Ne.symm hm)]
      by_contra hc
      have h1 := hgk hc
      rw [hk0, weight_one_fin2] at h1
      apply hm; refine Finsupp.ext fun i => ?_
      fin_cases i
      · change m 0 = 0; omega
      · change m 1 = 0; omega
  rw [hgc, MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  refine ⟨g.coeff 0, isUnit_iff_ne_zero.mpr ?_, rfl⟩
  intro hc0
  have hzero : g = 0 := by simpa [hc0] using hgc
  rw [hzero, zero_mul, zero_dvd_iff] at hg
  exact hD_ne hg

/-- Concrete non-vacuous application of `MvPolynomial.binarySexticSignFibers`. -/
example :
    let f₂ : MvPolynomial (Fin 2) ℝ := x ^ 2 + y ^ 2
    let f₃ : MvPolynomial (Fin 2) ℝ := x ^ 3
    let f₄ : MvPolynomial (Fin 2) ℝ := C (1 / 4 : ℝ) * (2 * x ^ 4 + x ^ 2 * y ^ 2 + 2 * y ^ 4)
    let ξ : MvPolynomial (Fin 2) ℝ := x ^ 2 + y ^ 2
    let η : MvPolynomial (Fin 2) ℝ := y ^ 3
    let fiber := {q : MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ |
      q.1.IsHomogeneous 2 ∧ q.2.IsHomogeneous 3 ∧
      q.2 ^ 2 + f₂ * q.1 ^ 2 = 4 * f₂ * f₄ - f₃ ^ 2 ∧
      q.1 ^ 2 = ξ ^ 2 ∧ q.2 ^ 2 = η ^ 2}
    fiber = {(ξ, η), (ξ, -η), (-ξ, η), (-ξ, -η)} ∧ fiber.ncard = 4 := by
  intro f₂ f₃ f₄ ξ η
  have hD : 4 * f₂ * f₄ - f₃ ^ 2 = (x ^ 2 + y ^ 2) ^ 3 + y ^ 6 := by
    have h4 : (4 : MvPolynomial (Fin 2) ℝ) * C (1 / 4 : ℝ) = 1 := by
      rw [show (4 : MvPolynomial (Fin 2) ℝ) = C (4 : ℝ) from (map_ofNat C 4).symm, ← map_mul]
      norm_num
    simp only [f₂, f₃, f₄]
    linear_combination (x ^ 2 + y ^ 2) * (2 * x ^ 4 + x ^ 2 * y ^ 2 + 2 * y ^ 4) * h4
  have hsol : η ^ 2 + f₂ * ξ ^ 2 = 4 * f₂ * f₄ - f₃ ^ 2 := by
    rw [hD]; simp only [f₂, ξ, η]; ring
  have hf₃ : f₃.IsHomogeneous 3 := x_hom.pow 3
  have hf₄ : f₄.IsHomogeneous 4 := by
    refine IsHomogeneous.C_mul ?_ _
    refine (((x_hom.pow 4).C_mul 2).add ?_).add ((y_hom.pow 4).C_mul 2)
    simpa using (x_hom.pow 2).mul (y_hom.pow 2)
  have hnonneg : ∀ (p : Fin 2 → ℝ) (z : ℝ),
      0 ≤ f₂.eval p * z ^ 2 + f₃.eval p * z + f₄.eval p := by
    intro p z
    have h2 : 0 ≤ f₂.eval p := f₂_nonneg p
    have hdisc : f₃.eval p ^ 2 ≤ 4 * f₂.eval p * f₄.eval p := by
      have hev := congrArg (MvPolynomial.eval p) hsol
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hev
      nlinarith [sq_nonneg (η.eval p), sq_nonneg (ξ.eval p)]
    by_cases h0 : f₂.eval p = 0
    · have hp0 : p 0 = 0 ∧ p 1 = 0 := by
        simp [f₂, x, y] at h0
        exact ⟨by nlinarith, by nlinarith⟩
      simp [f₂, f₃, f₄, x, y, hp0.1, hp0.2]
    · have hpos : 0 < f₂.eval p := lt_of_le_of_ne h2 (Ne.symm h0)
      nlinarith [sq_nonneg (2 * f₂.eval p * z + f₃.eval p)]
  exact MvPolynomial.binarySexticSignFibers f₂ f₃ f₄ f₂_hom hf₃ hf₄ hnonneg
    f₂_not_sq f₂_ndvd_x3 (hD ▸ D_squarefree) ξ η f₂_hom (y_hom.pow 3) hsol

/-- Hypothesis sharpness: dropping `Squarefree D` (and `hnonsq`) allows `η = 0`, where the
fiber collapses to cardinality `2`. -/
example :
    let f₂ : MvPolynomial (Fin 2) ℝ := x ^ 2
    let f₃ : MvPolynomial (Fin 2) ℝ := x * y ^ 2
    let f₄ : MvPolynomial (Fin 2) ℝ := C (1 / 2 : ℝ) * y ^ 4
    let ξ : MvPolynomial (Fin 2) ℝ := y ^ 2
    let η : MvPolynomial (Fin 2) ℝ := 0
    let fiber := {q : MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ |
      q.1.IsHomogeneous 2 ∧ q.2.IsHomogeneous 3 ∧
      q.2 ^ 2 + f₂ * q.1 ^ 2 = 4 * f₂ * f₄ - f₃ ^ 2 ∧
      q.1 ^ 2 = ξ ^ 2 ∧ q.2 ^ 2 = η ^ 2}
    f₂.IsHomogeneous 2 ∧ f₃.IsHomogeneous 3 ∧ f₄.IsHomogeneous 4 ∧
    (∀ (p : Fin 2 → ℝ) (z : ℝ),
      0 ≤ f₂.eval p * z ^ 2 + f₃.eval p * z + f₄.eval p) ∧
    ¬ f₂ ∣ f₃ ∧ ξ.IsHomogeneous 2 ∧ η.IsHomogeneous 3 ∧
    η ^ 2 + f₂ * ξ ^ 2 = 4 * f₂ * f₄ - f₃ ^ 2 ∧ fiber.ncard = 2 := by
  intro f₂ f₃ f₄ ξ η fiber
  have hsol : η ^ 2 + f₂ * ξ ^ 2 = 4 * f₂ * f₄ - f₃ ^ 2 := by
    have h4 : (4 : MvPolynomial (Fin 2) ℝ) * C (1 / 2 : ℝ) = 2 := by
      rw [show (4 : MvPolynomial (Fin 2) ℝ) = C (4 : ℝ) from (map_ofNat C 4).symm, ← map_mul]
      rw [show (4 : ℝ) * (1 / 2) = 2 by norm_num, map_ofNat]
    simp only [f₂, f₃, f₄, ξ, η]
    linear_combination -x ^ 2 * y ^ 4 * h4
  have hndvd : ¬ f₂ ∣ f₃ := by
    rintro ⟨q, hq⟩
    have hc := congrArg (fun p => p.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) hq
    have hL : f₃.coeff (Finsupp.single 0 1 + Finsupp.single 1 2) = 1 := by
      simp only [f₃, x, y, pow_two, coeff_X_mul', add_tsub_cancel_left]
      have hsub : Finsupp.single (1 : Fin 2) 2 - Finsupp.single 1 1 = Finsupp.single 1 1 := by
        ext i; fin_cases i <;> simp
      simp [coeff_X, hsub]
    have hR : (f₂ * q).coeff (Finsupp.single 0 1 + Finsupp.single 1 2) = 0 := by
      rw [show f₂ = x ^ 2 from rfl, x, pow_two, mul_assoc, coeff_X_mul', ite_eq_left]
      · rw [coeff_X_mul', ite_eq_right]
        intro h
        simp at h
      · simp [Finsupp.mem_support_iff]
    linarith
  have hfiber : fiber = {(ξ, 0), (-ξ, 0)} := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨_, _, _, ha, hb⟩
      have hb0 : b = 0 := (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp (by simpa [η] using hb)
      subst hb0
      rw [sq_eq_sq_iff_eq_or_eq_neg] at ha
      rcases ha with rfl | rfl <;> simp
    · rintro (h | h) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact ⟨y_hom.pow 2, isHomogeneous_zero _ _ 3, hsol, rfl, rfl⟩
      · exact ⟨(y_hom.pow 2).neg, isHomogeneous_zero _ _ 3,
          by simpa [η] using hsol, neg_sq ξ, rfl⟩
  have hξ_ne : ξ ≠ -ξ := by
    intro h
    have hev := congrArg (MvPolynomial.eval ![0, (1 : ℝ)]) h
    simp [ξ, y] at hev
    norm_num at hev
  have hcard : fiber.ncard = 2 := by
    rw [hfiber, Set.ncard_pair]
    intro h
    exact hξ_ne (Prod.mk.inj h).1
  refine ⟨x_hom.pow 2, by simpa using x_hom.mul (y_hom.pow 2),
    (y_hom.pow 4).C_mul _, ?_, hndvd, y_hom.pow 2, isHomogeneous_zero _ _ 3, hsol, hcard⟩
  intro p z
  simp only [f₂, f₃, f₄, x, y, map_mul, map_pow, eval_X, eval_C]
  nlinarith [sq_nonneg (p 0 * z + p 1 ^ 2 / 2), sq_nonneg (p 1 ^ 2)]

end MathlibExtTest.Algebra.MvPolynomial.BinarySexticSignFibersTests
