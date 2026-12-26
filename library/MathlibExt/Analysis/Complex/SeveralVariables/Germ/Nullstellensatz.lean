/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.Specialization

import Mathlib.RingTheory.AdjoinRoot

/-!
# The analytic Nullstellensatz

For an ideal `𝔞` of the ring `𝒪ₙ = holomorphicGerms n` of convergent germs at the origin of `ℂⁿ`,
the germs vanishing on the zero set germ `Z(𝔞)` form the radical of `𝔞`:
`I(Z(𝔞)) = √𝔞` (`holomorphicGerms.vanishingIdeal_zeroSet_eq_radical`).

By the reduction to prime ideals proved earlier, it suffices to show `I(Z(𝔭)) ⊆ 𝔭` for a prime
`𝔭`. This is done by induction on `n`. A nonzero prime `𝔭` of `𝒪ₙ₊₁` contains a germ regular in
`z₁` after a linear change of coordinates, hence a Weierstrass polynomial `W = P(z₁)`. Let
`f ∈ I(Z(𝔭))`; dividing by `W` reduces to `f = r(z₁)` with `r ∈ 𝒪ₙ[X]`. Write `𝔭̂ ⊆ 𝒪ₙ[X]` and
`J ⊆ 𝒪ₙ` for the primes of polynomials, respectively germs in `w`, lying in `𝔭`. Since `P ∈ 𝔭̂` is
monic, `r` is integral over `𝒪ₙ` modulo `𝔭̂`: take a monic `μ` of least degree with `μ(r) ∈ 𝔭̂`. By
the fibre lemma, over each small `w ∈ Z(J)` lies a point `(ξ, w)` of `Z(𝔭)`; there `r` and `μ(r)`
vanish, so the constant coefficient of `μ` vanishes at `w`. By the induction hypothesis it lies in
`J`, so `r · μ₁(r) ∈ 𝔭̂` with `μ = X μ₁ + μ(0)`. Minimality of `μ` forces `r ∈ 𝔭̂`, so `f ∈ 𝔭`.

## Main declarations

* `MathlibExt.SeveralComplexVariables.holomorphicGerms.vanishingIdeal_zeroSet_le_of_isRegularInZ1`:
  the induction step.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.vanishingIdeal_zeroSet_of_isPrime`:
  `I(Z(𝔭)) = 𝔭` for prime `𝔭`.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.vanishingIdeal_zeroSet_eq_radical`:
  the analytic Nullstellensatz.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.exists_pow_mem_of_vanishesOn`: if `g`
  vanishes on `Z(𝔞)`, then `gᵐ ∈ 𝔞` for some `m`.

This is also known as Rückert's Nullstellensatz.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Section 1.1.
* H. Grauert and R. Remmert, *Coherent Analytic Sheaves*.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public noncomputable section

open Filter Topology Polynomial

namespace MathlibExt.SeveralComplexVariables

/-- If an ideal `𝔭` of a polynomial ring `A[X]` contains a monic polynomial, then every `r ∈ A[X]`
satisfies `μ(r) ∈ 𝔭` for some monic `μ ∈ A[X]`. -/
theorem exists_monic_comp_mem {A : Type*} [CommRing A] {𝔭 : Ideal A[X]}
    {P : A[X]} (hP : P.Monic) (hP𝔭 : P ∈ 𝔭) (r : A[X]) :
    ∃ μ : A[X], μ.Monic ∧ μ.comp r ∈ 𝔭 := by
  have hint : IsIntegral A (AdjoinRoot.mk P r) :=
    (AdjoinRoot.isIntegral_of_monic hP).isIntegral _
  obtain ⟨μ, hμ, hμr⟩ := hint
  refine ⟨μ, hμ, ?_⟩
  have h0 : AdjoinRoot.mk P (μ.comp r) = 0 := by
    rw [comp, hom_eval₂, ← hμr]
    rfl
  obtain ⟨c, hc⟩ := AdjoinRoot.mk_eq_zero.1 h0
  rw [hc]
  exact Ideal.mul_mem_right _ _ hP𝔭

namespace holomorphicGerms

variable {n : ℕ}

/-- **The induction step of the analytic Nullstellensatz.** Suppose `I(Z(𝔮)) ⊆ 𝔮` for every prime
`𝔮` of `𝒪ₙ`. If a prime `𝔭` of `𝒪ₙ₊₁` contains a germ regular in `z₁`, then `I(Z(𝔭)) ⊆ 𝔭`. -/
theorem vanishingIdeal_zeroSet_le_of_isRegularInZ1
    (IH : ∀ 𝔮 : Ideal (holomorphicGerms n), 𝔮.IsPrime → vanishingIdeal (zeroSet 𝔮) ≤ 𝔮)
    {𝔭 : Ideal (holomorphicGerms (n + 1))} (h𝔭 : 𝔭.IsPrime) {g : holomorphicGerms (n + 1)}
    {k : ℕ} (hg : IsRegularInZ1 g k) (hg𝔭 : g ∈ 𝔭) : vanishingIdeal (zeroSet 𝔭) ≤ 𝔭 := by
  classical
  -- a Weierstrass polynomial `W = P(z₁)` in `𝔭`
  obtain ⟨u, P, hu, hP, hgu⟩ := exists_weierstrass_preparation hg
  set W := polyEmbed P with hWdef
  have hW𝔭 : W ∈ 𝔭 := by
    have : W = (↑hu.unit⁻¹ : holomorphicGerms (n + 1)) * g := by
      rw [hgu, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
    rw [this]
    exact 𝔭.mul_mem_left _ hg𝔭
  have hWreg : IsRegularInZ1 W k := hP.isRegularInZ1
  -- the primes of polynomials and of germs in `w` lying in `𝔭`
  set 𝔭' := 𝔭.comap (polyEmbed (n := n)) with h𝔭'
  set J := 𝔭.comap (tailMap (n := n)) with hJ
  have h𝔭'prime : 𝔭'.IsPrime := Ideal.comap_isPrime _ _
  have hJprime : J.IsPrime := Ideal.comap_isPrime _ _
  have hP𝔭' : P ∈ 𝔭' := hW𝔭
  have hCJ : ∀ a, C a ∈ 𝔭' ↔ a ∈ J := fun a => by
    rw [h𝔭', hJ, Ideal.mem_comap, Ideal.mem_comap, polyEmbed_C]
  have hk : k ≠ 0 := by
    rintro rfl
    have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hP.monic hP.natDegree_eq
    refine h𝔭.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [← map_one (polyEmbed (n := n)), ← hP1]
    exact hW𝔭
  -- division of every germ by `W`
  choose q R hRdeg hsR using fun s => exists_weierstrass_division_polyEmbed hWreg s
  have hR𝔭' : ∀ s ∈ 𝔭, R s ∈ 𝔭' := fun s hs => by
    change polyEmbed (R s) ∈ 𝔭
    have h := hsR s
    have : polyEmbed (R s) = s - q s * W := by
      linear_combination (-1 : holomorphicGerms (n + 1)) * h
    rw [this]
    exact 𝔭.sub_mem hs (𝔭.mul_mem_left _ hW𝔭)
  -- the remainders of the generators of `𝔭`, and their resultants with `P`
  set S := generators 𝔭
  set Rf : Fin S.card → Polynomial (holomorphicGerms n) := fun i => R (S.equivFin.symm i)
  have hRf𝔭' : ∀ i, Rf i ∈ 𝔭' := fun i =>
    hR𝔭' _ ((span_generators 𝔭) ▸ Ideal.subset_span (Finset.mem_coe.2 (S.equivFin.symm i).2))
  have hRfdeg : ∀ i, (Rf i).natDegree ≤ k := fun i => natDegree_le_of_degree_le (hRdeg _).le
  have hres : ∀ t : ℕ,
      P.resultant (∑ i : Fin S.card, C ((t : holomorphicGerms n) ^ (i : ℕ)) * Rf i) k k ∈ J := by
    intro t
    set Rt := ∑ i : Fin S.card, C ((t : holomorphicGerms n) ^ (i : ℕ)) * Rf i
    have hRt : Rt ∈ 𝔭' := Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hRf𝔭' i)
    have hRtdeg : Rt.natDegree ≤ k := natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (hRfdeg i)
    obtain ⟨p, p', -, -, hpq⟩ :=
      exists_mul_add_mul_eq_C_resultant P Rt hP.natDegree_eq.le hRtdeg (Or.inl hk)
    rw [← hCJ, ← hpq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hP𝔭') (Ideal.mul_mem_right _ _ hRt)
  -- reduce to a polynomial `r(z₁)`
  intro f hf
  obtain ⟨qf, r, -, hfr⟩ := exists_weierstrass_division_polyEmbed hWreg f
  have hrZ : polyEmbed r ∈ vanishingIdeal (zeroSet 𝔭) := by
    have : polyEmbed r = f - qf * W := by linear_combination (-1 : holomorphicGerms (n + 1)) * hfr
    rw [this]
    exact Ideal.sub_mem _ hf (Ideal.mul_mem_left _ _ (le_vanishingIdeal_zeroSet 𝔭 hW𝔭))
  suffices hr : r ∈ 𝔭' by
    rw [hfr]
    exact 𝔭.add_mem (𝔭.mul_mem_left _ hW𝔭) hr
  -- a monic `μ` of least degree with `μ(r) ∈ 𝔭'`
  have hex : ∃ d, ∃ μ : Polynomial (holomorphicGerms n), μ.Monic ∧ μ.natDegree = d ∧
      μ.comp r ∈ 𝔭' := by
    obtain ⟨μ, hμ, hμr⟩ := exists_monic_comp_mem hP.monic hP𝔭' r
    exact ⟨_, μ, hμ, rfl, hμr⟩
  obtain ⟨μ, hμ, hμd, hμr⟩ := Nat.find_spec hex
  -- the constant coefficient of `μ` vanishes on `Z(J)`, so by the induction hypothesis it lies
  -- in `J`
  have hμ0 : μ.coeff 0 ∈ J := by
    by_cases h0 : μ.coeff 0 = 0
    · rw [h0]
      exact J.zero_mem
    refine IH J hJprime ?_
    have h6 : ∀ s ∈ S, ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), analyticRep s z =
        analyticRep (q s) z * analyticRep W z + (specAt (R s) (Fin.tail z)).eval (z 0) :=
      fun s _ => by
        filter_upwards [EventuallyEq.of_eq (congrArg analyticRep (hsR s)),
          analyticRep_add_eventuallyEq (q s * W) (polyEmbed (R s)),
          analyticRep_mul_eventuallyEq (q s) W, eventually_analyticRep_polyEmbed (R s)]
          with z h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, Pi.mul_apply, h4]
    have hV : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ),
        (z ∈ zeroSet 𝔭 → analyticRep (polyEmbed r) z = 0) ∧
        (z ∈ zeroSet 𝔭 → analyticRep (polyEmbed (μ.comp r)) z = 0) ∧
        analyticRep (polyEmbed r) z = (specAt r (Fin.tail z)).eval (z 0) ∧
        analyticRep (polyEmbed (μ.comp r)) z = (specAt (μ.comp r) (Fin.tail z)).eval (z 0) ∧
        analyticRep W z = (specAt P (Fin.tail z)).eval (z 0) ∧
        ∀ s ∈ S, analyticRep s z =
          analyticRep (q s) z * analyticRep W z + (specAt (R s) (Fin.tail z)).eval (z 0) := by
      filter_upwards [(hrZ : VanishesOn _ _),
        (le_vanishingIdeal_zeroSet 𝔭 hμr : VanishesOn _ _),
        eventually_analyticRep_polyEmbed r, eventually_analyticRep_polyEmbed (μ.comp r),
        eventually_analyticRep_polyEmbed P, (Finset.eventually_all _).2 h6]
        with z a b c d e f
      exact ⟨a, b, c, d, e, f⟩
    obtain ⟨ε', hε'pos, hball⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [exists_fiber_point hP Rf hRfdeg hres hε'pos,
      Metric.ball_mem_nhds (0 : Fin n → ℂ) hε'pos, eventually_specAt_comp μ r]
      with w hw hwε hcomp hwJ
    obtain ⟨ξ, hξε, hPξ, hRξ⟩ := hw hwJ
    have hz : (Fin.cons ξ w : Fin (n + 1) → ℂ) ∈ Metric.ball 0 ε' := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hε'pos]
      intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rw [Fin.cons_zero]
        exact hξε
      · rw [Fin.cons_succ]
        exact (norm_le_pi_norm w i).trans_lt (mem_ball_zero_iff.1 hwε)
    obtain ⟨a, b, c, d, e, f'⟩ := hball hz
    simp only [Fin.tail_cons, Fin.cons_zero] at c d e f'
    have hzZ : (Fin.cons ξ w : Fin (n + 1) → ℂ) ∈ zeroSet 𝔭 := by
      intro s hs
      rw [f' s hs, e, hPξ, mul_zero, zero_add]
      simpa [Rf] using hRξ (S.equivFin ⟨s, hs⟩)
    have hr0 : (specAt r w).eval ξ = 0 := by
      rw [← c]
      exact a hzZ
    have hμw : (specAt (μ.comp r) w).eval ξ = 0 := by
      rw [← d]
      exact b hzZ
    rw [hcomp, eval_comp, hr0, ← coeff_zero_eq_eval_zero, coeff_specAt, coeff_liftPoly,
      ite_eq_left (mem_support_iff.2 h0)] at hμw
    exact hμw
  -- conclude by minimality of `μ`
  have hdecomp : μ.comp r = r * μ.divX.comp r + C (μ.coeff 0) := by
    conv_lhs => rw [← X_mul_divX_add μ]
    rw [add_comp, mul_comp, X_comp, C_comp]
  have hprod : r * μ.divX.comp r ∈ 𝔭' := by
    have := 𝔭'.sub_mem hμr ((hCJ _).2 hμ0)
    rwa [hdecomp, add_sub_cancel_right] at this
  rcases h𝔭'prime.mem_or_mem hprod with h | h
  · exact h
  · exfalso
    have hd : μ.natDegree ≠ 0 := by
      intro hd0
      have hμ1 : μ = 1 := eq_one_of_monic_natDegree_zero hμ hd0
      rw [hμ1, one_comp] at hμr
      exact h𝔭'prime.ne_top ((Ideal.eq_top_iff_one _).2 hμr)
    have hmon : μ.divX.Monic := by
      change μ.divX.leadingCoeff = 1
      rw [leadingCoeff, natDegree_divX_eq_natDegree_tsub_one, coeff_divX,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hd)]
      exact hμ.coeff_natDegree
    have hmin := Nat.find_min' hex ⟨μ.divX, hmon, rfl, h⟩
    rw [natDegree_divX_eq_natDegree_tsub_one, hμd] at hmin
    omega

private theorem vanishingIdeal_zeroSet_le_of_isPrime_aux :
    ∀ (n : ℕ) (𝔭 : Ideal (holomorphicGerms n)), 𝔭.IsPrime → vanishingIdeal (zeroSet 𝔭) ≤ 𝔭
  | 0, _, h𝔭 => (vanishingIdeal_zeroSet_of_isPrime_of_dim_zero h𝔭).le
  | n + 1, 𝔭, h𝔭 => by
    by_cases hbot : 𝔭 = ⊥
    · rw [hbot, vanishingIdeal_zeroSet_bot]
    obtain ⟨g, hg𝔭, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨A, k, hreg, -⟩ := exists_isRegularInZ1_comapEquiv hg0
    let e : holomorphicGerms (n + 1) ≃+* holomorphicGerms (n + 1) := comapEquiv A
    haveI : 𝔭.IsPrime := h𝔭
    have h𝔭' : (𝔭.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e
    have hg' : e g ∈ 𝔭.map e.toRingHom := Ideal.mem_map_of_mem e.toRingHom hg𝔭
    have hstep : vanishingIdeal (zeroSet (𝔭.map e.toRingHom)) ≤ 𝔭.map e.toRingHom :=
      vanishingIdeal_zeroSet_le_of_isRegularInZ1
        (vanishingIdeal_zeroSet_le_of_isPrime_aux n) h𝔭' hreg hg'
    intro f hf
    have hf' : e f ∈ vanishingIdeal (zeroSet (𝔭.map e.toRingHom)) :=
      (vanishesOn_comapEquiv_zeroSet_map_iff A 𝔭 f).2 hf
    rw [← Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := 𝔭)]
    exact hstep hf'

/-- **The hard inclusion for prime ideals.** `I(Z(𝔭)) ⊆ 𝔭` for every prime `𝔭` of `𝒪ₙ`, by
induction on `n`. -/
theorem vanishingIdeal_zeroSet_le_of_isPrime {𝔭 : Ideal (holomorphicGerms n)} (h𝔭 : 𝔭.IsPrime) :
    vanishingIdeal (zeroSet 𝔭) ≤ 𝔭 :=
  vanishingIdeal_zeroSet_le_of_isPrime_aux n 𝔭 h𝔭

/-- **The analytic Nullstellensatz for prime ideals.** `I(Z(𝔭)) = 𝔭` for every prime `𝔭` of
`𝒪ₙ`. -/
theorem vanishingIdeal_zeroSet_of_isPrime {𝔭 : Ideal (holomorphicGerms n)} (h𝔭 : 𝔭.IsPrime) :
    vanishingIdeal (zeroSet 𝔭) = 𝔭 :=
  le_antisymm (vanishingIdeal_zeroSet_le_of_isPrime h𝔭) (le_vanishingIdeal_zeroSet 𝔭)

/-- **The analytic Nullstellensatz.** For every ideal `𝔞` of `𝒪ₙ`, the germs vanishing on the zero
set germ of `𝔞` form its radical: `I(Z(𝔞)) = √𝔞`. -/
theorem vanishingIdeal_zeroSet_eq_radical (𝔞 : Ideal (holomorphicGerms n)) :
    vanishingIdeal (zeroSet 𝔞) = 𝔞.radical :=
  vanishingIdeal_zeroSet_eq_radical_of_forall_isPrime
    (fun _ h𝔭 => vanishingIdeal_zeroSet_le_of_isPrime h𝔭) 𝔞

/-- If a germ vanishes on the zero set germ of an ideal `𝔞`, a power of it lies in `𝔞`. -/
theorem exists_pow_mem_of_vanishesOn {𝔞 : Ideal (holomorphicGerms n)} {g : holomorphicGerms n}
    (hg : VanishesOn g (zeroSet 𝔞)) : ∃ m : ℕ, g ^ m ∈ 𝔞 := by
  have : g ∈ 𝔞.radical := (vanishingIdeal_zeroSet_eq_radical 𝔞) ▸ hg
  exact this

end holomorphicGerms

end MathlibExt.SeveralComplexVariables
