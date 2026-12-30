/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.RealRooted

/-!
# Critical values and number of roots of polynomials with real level sets

If a monic polynomial `P` of positive degree, real on the real axis, takes the values `2` and `-2`
only at real points, then `|P| ≥ 2` at its real critical points. The growth of `|P|` above a real
point is bounded in terms of the number of roots near that point.
-/

@[expose] public section

open Filter Topology Complex Set Polynomial

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/- Near a critical point which is not a root, `|P|` is smaller than at the critical point. -/
private theorem norm_eval_lt_of_critical {P : ℂ[X]} (hP : P.Monic) (hr : ∀ r ∈ P.roots, r.im = 0)
    (hdeg : P.natDegree ≠ 0) {e : ℝ} (he : P.eval (e : ℂ) ≠ 0)
    (hd : P.derivative.eval (e : ℂ) = 0) {h : ℝ} (hh : 0 < h)
    (hhr : ∀ r ∈ P.roots, h < |e - r.re|) :
    ‖P.eval ((e + h : ℝ) : ℂ)‖ < ‖P.eval (e : ℂ)‖ := by
  have hfac : ∀ r : ℂ, r.im = 0 → h < |e - r.re| →
      ‖((e + h : ℝ) : ℂ) - r‖ < ‖(e : ℂ) - r‖ * Real.exp (h * (1 / (e - r.re))) := by
    intro r hr1 hr2
    have h1 : ∀ x : ℝ, ‖(x : ℂ) - r‖ = |x - r.re| := by
      intro x
      have : (x : ℂ) - r = ((x - r.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hr1]
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < |e - r.re| := hh.trans hr2
    have hne : e - r.re ≠ 0 := abs_pos.mp hpos
    rw [h1, h1]
    have h2 : e + h - r.re = (e - r.re) * (1 + h * (1 / (e - r.re))) := by field_simp; ring
    have h3 : |h * (1 / (e - r.re))| < 1 := by
      rw [abs_mul, abs_div, abs_one, abs_of_pos hh, mul_one_div, div_lt_one hpos]
      exact hr2
    have h4 : 0 < 1 + h * (1 / (e - r.re)) := by linarith [(abs_lt.mp h3).1]
    rw [h2, abs_mul, abs_of_pos h4]
    gcongr
    rw [add_comm]
    exact Real.add_one_lt_exp (mul_ne_zero hh.ne' (one_div_ne_zero hne))
  have key : ∀ t : Multiset ℂ, (∀ r ∈ t, r.im = 0) → (∀ r ∈ t, h < |e - r.re|) →
      0 ≤ (t.map fun r ↦ ‖((e + h : ℝ) : ℂ) - r‖).prod ∧
      0 < (t.map fun r ↦ ‖(e : ℂ) - r‖).prod ∧
      (t.map fun r ↦ ‖((e + h : ℝ) : ℂ) - r‖).prod ≤
        (t.map fun r ↦ ‖(e : ℂ) - r‖).prod *
          Real.exp (h * (t.map fun r ↦ 1 / (e - r.re)).sum) := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _ _; simp
    | cons a t ih =>
      intro h1 h2
      obtain ⟨i1, i2, i3⟩ := ih (fun r hr ↦ h1 r (Multiset.mem_cons_of_mem hr))
        fun r hr ↦ h2 r (Multiset.mem_cons_of_mem hr)
      have ha1 := h1 a (Multiset.mem_cons_self a t)
      have ha2 := h2 a (Multiset.mem_cons_self a t)
      have hapos : 0 < ‖(e : ℂ) - a‖ := by
        rw [norm_pos_iff]
        intro h0
        have h3 : e - a.re = 0 := by simpa using congrArg Complex.re h0
        rw [h3, abs_zero] at ha2
        linarith
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      refine ⟨by positivity, by positivity, ?_⟩
      rw [mul_add, Real.exp_add]
      calc _ ≤ (‖(e : ℂ) - a‖ * Real.exp (h * (1 / (e - a.re)))) *
            ((t.map fun r ↦ ‖(e : ℂ) - r‖).prod *
              Real.exp (h * (t.map fun r ↦ 1 / (e - r.re)).sum)) :=
            mul_le_mul (hfac a ha1 ha2).le i3 i1 (by positivity)
        _ = _ := by ring
  -- the logarithmic derivative vanishes
  have hlog : (P.roots.map fun r ↦ 1 / (e - r.re)).sum = 0 := by
    have h1 := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero he
    rw [hd, zero_div] at h1
    have h2 : ∀ t : Multiset ℂ, (∀ r ∈ t, r.im = 0) →
        (((t.map fun r ↦ 1 / (e - r.re)).sum : ℝ) : ℂ) = (t.map fun r ↦ 1 / ((e : ℂ) - r)).sum := by
      intro t
      induction t using Multiset.induction_on with
      | empty => intro _; simp
      | cons a t ih =>
        intro h3
        have ha := h3 a (Multiset.mem_cons_self a t)
        have ha' : a = (a.re : ℂ) := by apply Complex.ext <;> simp [ha]
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
          Complex.ofReal_add, ih fun r hr ↦ h3 r (Multiset.mem_cons_of_mem hr)]
        congr 1
        conv_rhs => rw [ha']
        push_cast
        rfl
    have h3 := h2 P.roots hr
    rw [← h1] at h3
    exact_mod_cast h3
  -- split off one root
  have hcard : Multiset.card P.roots ≠ 0 := by rw [card_roots_eq]; exact hdeg
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (fun h0 ↦ hcard (by rw [h0]; simp) :
    P.roots ≠ 0)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  rw [norm_eval_eq_prod hP, norm_eval_eq_prod hP]
  rw [ht] at hr hhr hlog ⊢
  obtain ⟨i1, i2, i3⟩ := key t (fun r hr' ↦ hr r (Multiset.mem_cons_of_mem hr'))
    fun r hr' ↦ hhr r (Multiset.mem_cons_of_mem hr')
  have h1 := hfac a (hr a (Multiset.mem_cons_self a t)) (hhr a (Multiset.mem_cons_self a t))
  rw [Multiset.map_cons, Multiset.sum_cons] at hlog
  rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
  have hexp : Real.exp (h * (1 / (e - a.re))) * Real.exp (h * (t.map fun r ↦ 1 / (e - r.re)).sum) =
      1 := by
    rw [← Real.exp_add, ← mul_add, hlog, mul_zero, Real.exp_zero]
  calc _ ≤ ‖((e + h : ℝ) : ℂ) - a‖ * ((t.map fun r ↦ ‖(e : ℂ) - r‖).prod *
        Real.exp (h * (t.map fun r ↦ 1 / (e - r.re)).sum)) := by gcongr
    _ < (‖(e : ℂ) - a‖ * Real.exp (h * (1 / (e - a.re)))) * ((t.map fun r ↦ ‖(e : ℂ) - r‖).prod *
        Real.exp (h * (t.map fun r ↦ 1 / (e - r.re)).sum)) := by gcongr
    _ = ‖(e : ℂ) - a‖ * (t.map fun r ↦ ‖(e : ℂ) - r‖).prod *
        (Real.exp (h * (1 / (e - a.re))) *
          Real.exp (h * (t.map fun r ↦ 1 / (e - r.re)).sum)) := by ring
    _ = _ := by rw [hexp, mul_one]

/- A positive number smaller than the distance of `e` to the roots, when `e` is not a root. -/
private theorem exists_small_step {P : ℂ[X]} (hr : ∀ r ∈ P.roots, r.im = 0) {e : ℝ}
    (he : P.eval (e : ℂ) ≠ 0) : ∃ h₀ > 0, ∀ h : ℝ, h < h₀ → ∀ r ∈ P.roots, h < |e - r.re| := by
  have hfin : ∀ r ∈ P.roots, 0 < |e - r.re| := by
    intro r hr'
    rw [abs_pos]
    intro h0
    apply he
    have : (e : ℂ) = r := by
      apply Complex.ext
      · simpa using sub_eq_zero.mp h0
      · simp [hr r hr']
    rw [this]
    exact (mem_roots'.mp hr').2
  have key : ∀ t : Multiset ℂ, (∀ r ∈ t, 0 < |e - r.re|) →
      ∃ h₀ > 0, ∀ h : ℝ, h < h₀ → ∀ r ∈ t, h < |e - r.re| := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _; exact ⟨1, one_pos, fun h _ r hr ↦ absurd hr (Multiset.notMem_zero r)⟩
    | cons a t ih =>
      intro h1
      obtain ⟨h₀, h2, h3⟩ := ih fun r hr ↦ h1 r (Multiset.mem_cons_of_mem hr)
      refine ⟨min h₀ |e - a.re|, lt_min h2 (h1 a (Multiset.mem_cons_self a t)), fun h h4 r hr ↦ ?_⟩
      rcases Multiset.mem_cons.mp hr with rfl | hr
      · exact h4.trans_le (min_le_right _ _)
      · exact h3 h (h4.trans_le (min_le_left _ _)) r hr
  exact key P.roots hfin

/-- **Critical values.** Let `P` be a monic complex polynomial of positive degree which is real on
the real axis and takes the values `2` and `-2` only at real points. Then `|P e| ≥ 2` at every real
`e` with `P' e = 0`. -/
theorem two_le_abs_of_critical {P : ℂ[X]} (hP : P.Monic) (hdeg : P.natDegree ≠ 0) {t : ℝ → ℝ}
    (ht : ∀ x : ℝ, P.eval (x : ℂ) = (t x : ℂ))
    (h2 : ∀ z : ℂ, P.eval z = ((2 : ℝ) : ℂ) → z.im = 0)
    (h2' : ∀ z : ℂ, P.eval z = ((-2 : ℝ) : ℂ) → z.im = 0) {e : ℝ}
    (hd : P.derivative.eval (e : ℂ) = 0) : 2 ≤ |t e| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hlt1, hlt2⟩ := abs_lt.mp hcon
  have key : ∀ c : ℝ, (∀ z : ℂ, P.eval z = (c : ℂ) → z.im = 0) → t e ≠ c →
      ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h < h₀ → |t (e + h) - c| < |t e - c| := by
    intro c hc hne
    have hPc : (P - C (c : ℂ)).Monic :=
      hP.sub_of_left (by
        rw [degree_eq_natDegree hP.ne_zero]
        exact degree_C_le.trans_lt (by exact_mod_cast Nat.pos_of_ne_zero hdeg))
    have hPcdeg : (P - C (c : ℂ)).natDegree = P.natDegree := natDegree_sub_C
    have hev : ∀ x : ℝ, (P - C (c : ℂ)).eval (x : ℂ) = ((t x - c : ℝ) : ℂ) := by
      intro x; rw [eval_sub, eval_C, ht]; push_cast; rfl
    have hroots : ∀ r ∈ (P - C (c : ℂ)).roots, r.im = 0 := by
      intro r hr
      have h3 := (mem_roots'.mp hr).2
      rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero] at h3
      exact hc r h3
    have hne' : (P - C (c : ℂ)).eval (e : ℂ) ≠ 0 := by
      rw [hev]
      exact_mod_cast sub_ne_zero.mpr hne
    obtain ⟨h₀, h3, h4⟩ := exists_small_step hroots hne'
    refine ⟨h₀, h3, fun h hh hhh ↦ ?_⟩
    have h5 := norm_eval_lt_of_critical hPc hroots (by rw [hPcdeg]; exact hdeg) hne'
      (by rw [derivative_sub, derivative_C, sub_zero]; exact hd) hh (h4 h hhh)
    rwa [hev, hev, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h5
  obtain ⟨a, ha, ha'⟩ := key 2 h2 (by linarith)
  obtain ⟨b, hb, hb'⟩ := key (-2) h2' (by linarith)
  have hh : 0 < min a b / 2 := by positivity
  have h3 := ha' (min a b / 2) hh (by linarith [min_le_left a b])
  have h4 := hb' (min a b / 2) hh (by linarith [min_le_right a b])
  rw [abs_of_neg (by linarith : t e - 2 < 0)] at h3
  rw [abs_of_pos (by linarith : 0 < t e - -2)] at h4
  have h5 := (abs_lt.mp h3).1
  have h6 := (abs_lt.mp h4).2
  linarith

/-- Let `P` be a monic complex polynomial all of whose roots are real, let `E` be real and let
`ε, R > 0`. Then `‖P (E + 2 i ε)‖ ≤ 2 ^ N * exp (deg P * (3 / 2 * ε ^ 2 / R ^ 2)) * ‖P (E + i ε)‖`,
where `N` is the number of roots `r` of `P`, counted with multiplicity, with `|r - E| < R`. -/
theorem norm_eval_two_mul_le {P : ℂ[X]} (hP : P.Monic) (hr : ∀ r ∈ P.roots, r.im = 0) {E ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R) :
    ‖P.eval ((E : ℂ) + (2 * ε : ℝ) * I)‖ ≤
      2 ^ (Multiset.card (P.roots.filter fun r ↦ |r.re - E| < R)) *
        Real.exp (P.natDegree * (3 / 2 * ε ^ 2 / R ^ 2)) * ‖P.eval ((E : ℂ) + ε * I)‖ := by
  classical
  rw [norm_eval_eq_prod hP, norm_eval_eq_prod hP, ← card_roots_eq]
  have key : ∀ t : Multiset ℂ, (∀ r ∈ t, r.im = 0) →
      (t.map fun r ↦ ‖(E : ℂ) + (2 * ε : ℝ) * I - r‖).prod ≤
        2 ^ (Multiset.card (t.filter fun r ↦ |r.re - E| < R)) *
          Real.exp (Multiset.card t * (3 / 2 * ε ^ 2 / R ^ 2)) *
          (t.map fun r ↦ ‖(E : ℂ) + ε * I - r‖).prod := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _; simp
    | cons a t ih =>
      intro h1
      have i1 := ih fun r hr ↦ h1 r (Multiset.mem_cons_of_mem hr)
      have ha := h1 a (Multiset.mem_cons_self a t)
      have hsq : ∀ s : ℝ, ‖(E : ℂ) + (s : ℝ) * I - a‖ ^ 2 = (a.re - E) ^ 2 + s ^ 2 := by
        intro s
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [ha]
        ring
      have hnn : 0 ≤ (t.map fun r ↦ ‖(E : ℂ) + (2 * ε : ℝ) * I - r‖).prod :=
        Multiset.prod_nonneg fun x hx ↦ by
          obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
          exact norm_nonneg _
      set Q := (t.map fun r ↦ ‖(E : ℂ) + ε * I - r‖).prod with hQ
      set N := Multiset.card (t.filter fun r ↦ |r.re - E| < R) with hN
      set s : ℝ := 3 / 2 * ε ^ 2 / R ^ 2 with hs
      have hs0 : 0 ≤ s := by positivity
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.filter_cons]
      have hexp : Real.exp (((Multiset.card t + 1 : ℕ) : ℝ) * s) =
          Real.exp s * Real.exp (Multiset.card t * s) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp]
      by_cases hin : |a.re - E| < R
      · have h2 : ‖(E : ℂ) + (2 * ε : ℝ) * I - a‖ ≤ 2 * ‖(E : ℂ) + ε * I - a‖ := by
          have h3 : ‖(E : ℂ) + (2 * ε : ℝ) * I - a‖ ^ 2 ≤ (2 * ‖(E : ℂ) + ε * I - a‖) ^ 2 := by
            rw [mul_pow, hsq, hsq]
            nlinarith [sq_nonneg (a.re - E)]
          exact le_of_sq_le_sq h3 (by positivity)
        rw [ite_eq_left hin, Multiset.card_add, Multiset.card_singleton, pow_add, pow_one]
        calc _ ≤ (2 * ‖(E : ℂ) + ε * I - a‖) *
              (2 ^ N * Real.exp (Multiset.card t * s) * Q) :=
              mul_le_mul h2 i1 hnn (by positivity)
          _ = 1 * (2 * 2 ^ N * Real.exp (Multiset.card t * s) * (‖(E : ℂ) + ε * I - a‖ * Q)) := by
              ring
          _ ≤ Real.exp s *
              (2 * 2 ^ N * Real.exp (Multiset.card t * s) * (‖(E : ℂ) + ε * I - a‖ * Q)) := by
              have hQ0 : 0 ≤ Q := by
                rw [hQ]
                exact Multiset.prod_nonneg fun x hx ↦ by
                  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
                  exact norm_nonneg _
              gcongr
              exact Real.one_le_exp hs0
          _ = _ := by ring
      · push Not at hin
        have h2 : ‖(E : ℂ) + (2 * ε : ℝ) * I - a‖ ≤ Real.exp s * ‖(E : ℂ) + ε * I - a‖ := by
          have h3 : ‖(E : ℂ) + (2 * ε : ℝ) * I - a‖ ^ 2 ≤
              (Real.exp s * ‖(E : ℂ) + ε * I - a‖) ^ 2 := by
            rw [mul_pow, hsq, hsq, ← Real.exp_nat_mul]
            have h4 : 1 + 2 * s ≤ Real.exp ((2 : ℕ) * s) := by
              push_cast
              linarith [Real.add_one_le_exp (2 * s)]
            have h5 : R ^ 2 ≤ (a.re - E) ^ 2 := by rw [← sq_abs (a.re - E)]; gcongr
            have h6 : 3 * ε ^ 2 ≤ 2 * s * (a.re - E) ^ 2 := by
              rw [hs]
              calc 3 * ε ^ 2 = 2 * (3 / 2 * ε ^ 2 / R ^ 2) * R ^ 2 := by field_simp
                _ ≤ _ := by gcongr
            calc (a.re - E) ^ 2 + (2 * ε) ^ 2 ≤ (1 + 2 * s) * ((a.re - E) ^ 2 + ε ^ 2) := by
                  nlinarith [mul_nonneg hs0 (sq_nonneg ε)]
              _ ≤ _ := by gcongr
          exact le_of_sq_le_sq h3 (by positivity)
        rw [ite_eq_right (not_lt.mpr hin), zero_add]
        calc _ ≤ (Real.exp s * ‖(E : ℂ) + ε * I - a‖) *
              (2 ^ N * Real.exp (Multiset.card t * s) * Q) :=
              mul_le_mul h2 i1 hnn (by positivity)
          _ = _ := by ring
  exact key _ hr

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
