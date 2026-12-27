/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Partial fractions indexed by the poles of a rational generating function

The factors `1 - z / α` are normalized at the origin. The polynomial part accommodates
numerators of arbitrary degree, including the case of a constant denominator.

## Proof outline

Let `A = D.roots.toFinset` and `m α = D.rootMultiplicity α`. Over `ℂ`, `D` splits as
`C D.leadingCoeff * ∏ α ∈ A, (X - C α) ^ m α`. Analyticity away from `A` follows from
analyticity of polynomials and nonvanishing of `D` outside `A`. At each `α ∈ A`, factoring out
`(X - C α) ^ m α` and using coprimality (`N.eval α ≠ 0`) shows
`meromorphicOrderAt F α = -m α`.
For the partial fraction decomposition, apply Mathlib's
`Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow` to the pairwise coprime monic factors
`X - C α` with exponents `m α`, rewrite `(z - α) ^ (-k) = (-α) ^ (-k) * (1 - z / α) ^ (-k)`,
and evaluate the polynomial identity at `z = α` to show the leading coefficient `c α (m α)` is
nonzero.
-/

@[expose] public section

namespace WantedExt.Combinatorics

open Polynomial

private theorem prod_roots_pow_multiplicity (D : ℂ[X]) :
    C D.leadingCoeff * ∏ α ∈ D.roots.toFinset, (X - C α) ^ D.rootMultiplicity α = D := by
  have hsplit : D.Splits := IsAlgClosed.splits D
  have hprod : D = C D.leadingCoeff * (D.roots.map fun a ↦ X - C a).prod :=
    hsplit.eq_prod_roots
  have hfin : (D.roots.map fun a ↦ X - C a).prod =
      ∏ α ∈ D.roots.toFinset, (X - C α) ^ D.rootMultiplicity α := by
    rw [Finset.prod_multiset_map_count]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [Polynomial.count_roots]
  rw [← hfin, ← hprod]

private theorem isCoprime_X_sub_C_of_ne {α β : ℂ} (h : α ≠ β) :
    IsCoprime (X - C α) (X - C β) := by
  have hne : β - α ≠ 0 := sub_ne_zero.mpr h.symm
  refine ⟨C (β - α)⁻¹, -C (β - α)⁻¹, ?_⟩
  have hsub : (X - C α) - (X - C β) = C (β - α) := by
    rw [sub_sub_sub_cancel_left, ← map_sub]
  calc C (β - α)⁻¹ * (X - C α) + -C (β - α)⁻¹ * (X - C β)
      = C (β - α)⁻¹ * ((X - C α) - (X - C β)) := by ring
    _ = C (β - α)⁻¹ * C (β - α) := by rw [hsub]
    _ = C ((β - α)⁻¹ * (β - α)) := (map_mul C _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

private theorem polynomial_analyticAt (p : ℂ[X]) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ p.eval w) z :=
  AnalyticOnNhd.eval_polynomial p z (Set.mem_univ z)

private theorem eval_ne_zero_of_isCoprime {N D : ℂ[X]} (hcop : IsCoprime N D)
    {α : ℂ} (hα : D.eval α = 0) : N.eval α ≠ 0 := by
  obtain ⟨u, v, huv⟩ := hcop
  intro hN
  have := congrArg (Polynomial.eval α) huv
  simp [hN, hα] at this

/-- Let `N` and `D` be coprime complex polynomials with `D(0) ≠ 0`. Write `A` for the set of
roots of `D`, counted without repetition, and `m α` for the root multiplicity at `α`.
The quotient `F = N / D` is holomorphic off `A`. Each `α ∈ A` is nonzero, has `m α ≥ 1`,
and is a pole of `F` with meromorphic order `-m α`.

There are a polynomial `Q` and complex coefficients `c α j` such that, off `A`, `F(z)` equals
`Q(z)` plus the sum of `c α j * (1 - z / α) ^ (-j)` over `α ∈ A` and `1 ≤ j ≤ m α`.
For each `α ∈ A` the coefficient at `j = m α` is nonzero. The set `A` is empty exactly for
a nonzero constant denominator, in which case `F` agrees with `Q` everywhere. The value Lean
assigns to division by zero is immaterial: orders use punctured neighbourhoods.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§3.1, decomposition preceding Proposition 3.1, pp. 76–77)][pemantle2024acsv] for the normalized
factors and the numerator nonvanishing at each root; [P. Flajolet and R. Sedgewick,
*Analytic Combinatorics* (§IV.5.1, proof of Theorem IV.9, p. 256)][flajolet2009analytic] for the
partial fractions by pole order. The sources do not separately prove the empty-root case or
express pole orders using Lean's signed convention. -/
public theorem rational_pole_decomposition (N D : ℂ[X]) (hcop : IsCoprime N D)
    (hD : D.eval 0 ≠ 0) :
    let F := fun z : ℂ => N.eval z / D.eval z
    let A := D.roots.toFinset
    let m := fun α : ℂ => D.rootMultiplicity α
    (∀ z ∉ A, AnalyticAt ℂ F z) ∧
    (∀ α ∈ A, α ≠ 0 ∧ 1 ≤ m α ∧ MeromorphicAt F α ∧
      meromorphicOrderAt F α = (-(m α : ℤ) : ℤ)) ∧
    (A = ∅ ↔ ∃ d : ℂ, d ≠ 0 ∧ D = C d) ∧
    ∃ (Q : ℂ[X]) (c : ℂ → ℕ → ℂ),
      (∀ α ∈ A, c α (m α) ≠ 0) ∧
      (∀ z ∉ A, F z = Q.eval z +
        ∑ α ∈ A, ∑ j ∈ Finset.Icc 1 (m α), c α j * (1 - z / α) ^ (-(j : ℤ))) ∧
      (A = ∅ → ∀ z, F z = Q.eval z) := by
  intro F A m
  have hD_ne : D ≠ 0 := fun h ↦ hD (by simp [h])
  have hmemA (z : ℂ) : z ∈ A ↔ D.eval z = 0 := by
    simp [A, Polynomial.mem_roots hD_ne, Polynomial.IsRoot]
  have hα_ne : ∀ α ∈ A, α ≠ 0 := fun α hα h0 ↦ hD (h0 ▸ (hmemA α).mp hα)
  have hm_pos : ∀ α ∈ A, 1 ≤ m α := fun α hα ↦
    Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
      ((Polynomial.rootMultiplicity_pos hD_ne).mpr ((hmemA α).mp hα)))
  have hAnalytic : ∀ z ∉ A, AnalyticAt ℂ F z := fun z hz ↦
    (polynomial_analyticAt N z).div (polynomial_analyticAt D z) (mt (hmemA z).mpr hz)
  have hPoles : ∀ α ∈ A, α ≠ 0 ∧ 1 ≤ m α ∧ MeromorphicAt F α ∧
      meromorphicOrderAt F α = (-(m α : ℤ) : ℤ) := by
    intro α hα
    refine ⟨hα_ne α hα, hm_pos α hα, ?_⟩
    obtain ⟨G, hDG, hndvd⟩ :=
      Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD_ne α
    have hGα : G.eval α ≠ 0 := by
      intro h0
      exact hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
    have hNα : N.eval α ≠ 0 := eval_ne_zero_of_isCoprime hcop ((hmemA α).mp hα)
    let g : ℂ → ℂ := fun z ↦ N.eval z / G.eval z
    have hg_an : AnalyticAt ℂ g α :=
      (polynomial_analyticAt N α).div (polynomial_analyticAt G α) hGα
    have hg_ne : g α ≠ 0 := div_ne_zero hNα hGα
    have hEq : ∀ᶠ z in nhdsWithin α {α}ᶜ, F z = (z - α) ^ (-(m α : ℤ)) • g z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hsub : z - α ≠ 0 := sub_ne_zero.mpr hz
      change N.eval z / D.eval z = (z - α) ^ (-(m α : ℤ)) * (N.eval z / G.eval z)
      rw [hDG, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, zpow_neg, zpow_natCast]
      field_simp [hsub]
      rfl
    have hMer : MeromorphicAt F α := by
      have hpow : MeromorphicAt (fun z : ℂ ↦ (z - α) ^ (-(m α : ℤ))) α :=
        ((analyticAt_id.sub analyticAt_const).meromorphicAt).zpow _
      exact (hpow.smul hg_an.meromorphicAt).congr (hEq.mono fun _ h ↦ h.symm)
    have hOrd : meromorphicOrderAt F α = (-(m α : ℤ) : ℤ) :=
      (meromorphicOrderAt_eq_int_iff hMer).mpr ⟨g, hg_an, hg_ne, hEq⟩
    exact ⟨hMer, hOrd⟩
  have hEmpty : A = ∅ ↔ ∃ d : ℂ, d ≠ 0 ∧ D = C d := by
    constructor
    · intro hA
      have hprod := prod_roots_pow_multiplicity D
      change C D.leadingCoeff * ∏ α ∈ A, (X - C α) ^ m α = D at hprod
      rw [hA, Finset.prod_empty, mul_one] at hprod
      exact ⟨D.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hD_ne, hprod.symm⟩
    · rintro ⟨d, hd, rfl⟩
      simp [A, Polynomial.roots_C]
  -- Partial fraction decomposition via Mathlib's `eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow`.
  have hmonic : ∀ α ∈ A, (X - C α : ℂ[X]).Monic := fun α _ ↦ Polynomial.monic_X_sub_C α
  have hpair : Set.Pairwise (↑A : Set ℂ) fun α β ↦ IsCoprime (X - C α) (X - C β) :=
    fun _ _ _ _ hne ↦ isCoprime_X_sub_C_of_ne hne
  obtain ⟨q, r, hdeg, hdecomp⟩ :=
    Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow N hmonic hpair m
  have hr_eq : ∀ α ∈ A, ∀ j : Fin (m α), r α j = C ((r α j).coeff 0) := by
    intro α hα j
    have hd := hdeg α hα j
    rw [Polynomial.degree_X_sub_C] at hd
    have hle : (r α j).degree ≤ 0 := by
      rcases h : (r α j).degree with _ | k
      · exact bot_le
      · rw [h] at hd
        have hk : k < 1 := WithBot.coe_lt_coe.mp hd
        have hk0 : k = 0 := by omega
        subst hk0; exact le_rfl
    exact Polynomial.eq_C_of_degree_le_zero hle
  let d : ℂ := D.leadingCoeff
  have hd_ne : d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD_ne
  let Q : ℂ[X] := C d⁻¹ * q
  let c : ℂ → ℕ → ℂ := fun α k ↦
    if h : 1 ≤ k ∧ k ≤ m α then
      d⁻¹ * (r α ⟨m α - k, by omega⟩).coeff 0 * (-α) ^ (-(k : ℤ))
    else 0
  have hlead : ∀ α ∈ A, c α (m α) ≠ 0 := by
    intro α hα
    have hm1 : 1 ≤ m α := hm_pos α hα
    have hcoeff_ne : (r α ⟨0, by omega⟩).coeff 0 ≠ 0 := by
      have hev := congrArg (Polynomial.eval α) hdecomp
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_prod] at hev
      have hterm1 : ∏ β ∈ A, ((X - C β) ^ m β).eval α = 0 :=
        Finset.prod_eq_zero hα (by
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            sub_self, zero_pow (by omega)])
      rw [hterm1, mul_zero, zero_add, ← Polynomial.coe_evalRingHom, map_sum] at hev
      have hsum_eq : ∑ β ∈ A, Polynomial.evalRingHom α (∑ j : Fin (m β),
          r β j * (X - C β) ^ j.1 * ∏ γ ∈ A.erase β, (X - C γ) ^ m γ) =
          (r α ⟨0, by omega⟩).eval α *
            ∏ γ ∈ A.erase α, ((X - C γ) ^ m γ).eval α := by
        rw [Finset.sum_eq_single α]
        · rw [map_sum, Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [Polynomial.eval_mul, Polynomial.eval_prod]
          · intro j _ hj
            have hjpos : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
            simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow hjpos]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro β hβ hβα
          rw [map_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod]
          have hmem : α ∈ A.erase β := Finset.mem_erase.mpr ⟨hβα.symm, hα⟩
          have hz0 : ∏ γ ∈ A.erase β, ((X - C γ) ^ m γ).eval α = 0 :=
            Finset.prod_eq_zero hmem (by
              rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
                sub_self, zero_pow (by omega)])
          rw [hz0, mul_zero]
        · intro hnot; exact absurd hα hnot
      rw [hsum_eq, hr_eq α hα ⟨0, by omega⟩, Polynomial.eval_C] at hev
      have hNα : N.eval α ≠ 0 := eval_ne_zero_of_isCoprime hcop ((hmemA α).mp hα)
      intro h0
      rw [h0, zero_mul] at hev
      exact hNα hev
    simp only [c, hm1, le_refl, and_self, ↓reduceDIte, Nat.sub_self]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hd_ne) hcoeff_ne)
      (zpow_ne_zero _ (neg_ne_zero.mpr (hα_ne α hα)))
  have hformula : ∀ z ∉ A, F z = Q.eval z +
      ∑ α ∈ A, ∑ j ∈ Finset.Icc 1 (m α), c α j * (1 - z / α) ^ (-(j : ℤ)) := by
    intro z hz
    have hD_fact : D.eval z = d * ∏ α ∈ A, (z - α) ^ m α := by
      have hp := congrArg (Polynomial.eval z) (prod_roots_pow_multiplicity D)
      simpa [d, A, m, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_pow] using hp.symm
    have hz_sub : ∀ α ∈ A, z - α ≠ 0 := fun α hα h0 ↦ hz ((sub_eq_zero.mp h0) ▸ hα)
    have hprod_ne : ∏ α ∈ A, (z - α) ^ m α ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun α hα ↦ pow_ne_zero _ (hz_sub α hα)
    have hN_eval : N.eval z = q.eval z * (∏ α ∈ A, (z - α) ^ m α) +
        ∑ α ∈ A, ∑ j : Fin (m α),
          (r α j).coeff 0 * (z - α) ^ j.1 * ∏ γ ∈ A.erase α, (z - γ) ^ m γ := by
      have hev := congrArg (Polynomial.eval z) hdecomp
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_prod] at hev
      rw [hev]
      congr 1
      · simp [Polynomial.eval_pow]
      · rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Polynomial.coe_evalRingHom]
        rw [hr_eq α hα j]
        simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_prod]
    change N.eval z / D.eval z = _
    rw [hN_eval, hD_fact, add_div, mul_div_mul_right _ _ hprod_ne, Finset.sum_div]
    have hQ : q.eval z / d = Q.eval z := by
      simp [Q, Polynomial.eval_mul, Polynomial.eval_C, div_eq_inv_mul]
    rw [hQ]
    congr 1
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.sum_div]
    have hterm : ∀ j : Fin (m α),
        (r α j).coeff 0 * (z - α) ^ j.1 * (∏ γ ∈ A.erase α, (z - γ) ^ m γ) /
          (d * ∏ γ ∈ A, (z - γ) ^ m γ) =
        c α (m α - j.1) * (1 - z / α) ^ (-(↑(m α - j.1) : ℤ)) := by
      intro j
      have hsplit_prod : ∏ γ ∈ A, (z - γ) ^ m γ =
          (z - α) ^ m α * ∏ γ ∈ A.erase α, (z - γ) ^ m γ :=
        (Finset.mul_prod_erase A (fun γ ↦ (z - γ) ^ m γ) hα).symm
      have herase_ne : ∏ γ ∈ A.erase α, (z - γ) ^ m γ ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun γ hγ ↦
          pow_ne_zero _ (hz_sub γ (Finset.mem_of_mem_erase hγ))
      have hfactor : z - α = (-α) * (1 - z / α) := by
        have hα0 := hα_ne α hα
        field_simp [hα0]
        ring
      have hk_range : 1 ≤ m α - j.1 ∧ m α - j.1 ≤ m α := ⟨by omega, by omega⟩
      have hsub_fin : m α - (m α - j.1) = j.1 := by omega
      have hpow_eq : (z - α) ^ j.1 / (z - α) ^ m α =
          (-α) ^ (-(↑(m α - j.1) : ℤ)) * (1 - z / α) ^ (-(↑(m α - j.1) : ℤ)) := by
        rw [← zpow_natCast (z - α) j.1, ← zpow_natCast (z - α) (m α),
          ← zpow_sub₀ (hz_sub α hα)]
        have hexp : (j.1 : ℤ) - (m α : ℤ) = -(↑(m α - j.1) : ℤ) := by omega
        rw [hexp, hfactor, mul_zpow]
      rw [hsplit_prod]
      have hcancel : (r α j).coeff 0 * (z - α) ^ j.1 *
          (∏ γ ∈ A.erase α, (z - γ) ^ m γ) /
          (d * ((z - α) ^ m α * ∏ γ ∈ A.erase α, (z - γ) ^ m γ)) =
          d⁻¹ * (r α j).coeff 0 * ((z - α) ^ j.1 / (z - α) ^ m α) := by
        field_simp [hd_ne, herase_ne, hz_sub α hα]
      rw [hcancel, hpow_eq]
      simp only [c, hk_range, and_self, ↓reduceDIte]
      have hfin_eq : (⟨m α - (m α - j.1), by omega⟩ : Fin (m α)) = j := Fin.ext hsub_fin
      rw [hfin_eq]
      ring
    simp_rw [hterm]
    refine Finset.sum_bij (fun (j : Fin (m α)) _ ↦ m α - j.1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h; apply Fin.ext; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨⟨m α - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro _ _; rfl
  refine ⟨hAnalytic, hPoles, hEmpty, Q, c, hlead, hformula, ?_⟩
  intro hA z
  have hz : z ∉ A := by simp [hA]
  simpa [hA] using hformula z hz

end WantedExt.Combinatorics
