/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicResidueSection

/-!
# Residues of a totally ramified binomial extension

Let the coefficient copy be trivially valued and the parameter have order five. For generator
values `exp m` with `m = 1, 2` or `-8`, the nonzero summands of a five-term power expansion have
distinct orders. Only the constant term can contribute to an integral element’s residue.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Elliptic WithZero Polynomial

variable {k B K : Type} [Field k] [Field B] [Field K] [Algebra k B] [Algebra k K]
  {v : DV K} {i : B →ₐ[k] K} {j : B[X] →+* K}

/-- If `j` agrees on coefficients with the trivially valued copy `i` and `v (j X) < 1`, then `j p`
is congruent to `i (p.eval 0)`. -/
theorem eval_cong (hi : ConstantCopy v i) (hc : ∀ a : B, j (C a) = i a)
    (hx : v (j X) < 1) (p : B[X]) : v.Cong (j p) (i (p.eval 0)) := by
  have h : v.Cong (j X) 0 := Valuation.cong_zero_iff.mpr hx
  have h' := (h.eval₂ (j.comp C) (fun c => by
    rw [RingHom.comp_apply, hc]; exact hi.le c) (by simp) p).1
  rw [← hom_eval₂ p C j X, eval₂_C_X, eval₂_at_zero, coeff_zero_eq_eval_zero,
    RingHom.comp_apply, hc] at h'
  exact h'

/-- Remove the largest power of the parameter dividing a nonzero polynomial. -/
theorem split_at_zero (p : B[X]) (hp : p ≠ 0) :
    ∃ (n : ℕ) (q : B[X]), q.eval 0 ≠ 0 ∧ p = X ^ n * q := by
  obtain ⟨q, he, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [dvd_iff_isRoot, IsRoot] at hq
  rw [map_zero, sub_zero] at he
  exact ⟨_, q, hq, he⟩

/-- Orders and residues on the rational subfield at a parameter of order five. -/
theorem coefficient_data (hi : ConstantCopy v i) (hc : ∀ a : B, j (C a) = i a)
    (hx : v (j X) = exp (-5)) {z : K} (hz : z ≠ 0) (p q : B[X]) (he : z = j p / j q) :
    (∃ n : ℤ, v z = exp (5*n)) ∧ (v z = 1 → ∃ b, v.Cong z (i b)) := by
  have hp : p ≠ 0 := fun h => hz (by rw [he, h, map_zero, zero_div])
  have hq : q ≠ 0 := fun h => hz (by rw [he, h, map_zero, div_zero])
  have hx' : v (j X) < 1 := by rw [hx, ← exp_zero, exp_lt_exp]; decide
  have hX : j X ≠ 0 := (Valuation.ne_zero_iff v).mp (hx.trans_ne exp_pos.ne')
  obtain ⟨m, a, ha, rfl⟩ := split_at_zero p hp
  obtain ⟨n, b, hb, rfl⟩ := split_at_zero q hq
  have h₁ := eval_cong hi hc hx' a
  have h₂ := eval_cong hi hc hx' b
  have ha' := h₁.eq_of_eq_one (hi _ ha)
  have hb' := h₂.eq_of_eq_one (hi _ hb)
  rw [map_mul, map_pow, map_mul, map_pow] at he
  have hv : v z = exp (5 * ((n : ℤ) - m)) := by
    rw [he, v.map_div, map_mul, map_mul, ha', hb', mul_one, mul_one, map_pow, map_pow, hx,
      ← exp_nsmul, ← exp_nsmul, ← exp_sub, nsmul_eq_mul, nsmul_eq_mul]
    congr 1
    ring
  refine ⟨⟨_, hv⟩, ?_⟩
  intro hu
  rw [hv, ← exp_zero, exp_injective.eq_iff] at hu
  have hmn : m = n := by omega
  subst n
  refine ⟨a.eval 0 / b.eval 0, ?_⟩
  have hq' : j b ≠ 0 := (Valuation.ne_zero_iff v).mp (hb'.trans_ne one_ne_zero)
  have hred : z = j a / j b := by
    rw [he, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hX) hq') hq']
    ring
  rw [hred, map_div₀]
  exact h₁.div h₂ (hi.le _) (hi _ hb)

private theorem terms_le_one {f : Fin 5 → K}
    (hinj : ∀ a b, f a ≠ 0 → v (f a) = v (f b) → a = b)
    (h : v (∑ j, f j) ≤ 1) : ∀ j, v (f j) ≤ 1 := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5))
    (fun j => v (f j)) Finset.univ_nonempty
  suffices h₀ : v (f a) ≤ 1 from fun j => (ha j (Finset.mem_univ _)).trans h₀
  by_contra! hbig
  have hpos := zero_lt_one.trans hbig
  have hne := (Valuation.ne_zero_iff v).mp hpos.ne'
  have hl : v (∑ j ∈ Finset.univ.erase a, f j) < v (f a) := by
    apply v.map_sum_lt' hpos
    intro j hj
    exact lt_of_le_of_ne (ha j (Finset.mem_univ _)) (fun he =>
      (Finset.mem_erase.mp hj).1 (hinj a j hne he.symm).symm)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), v.map_add_eq_of_lt_left hl] at h
  exact hbig.not_ge h

/-- The form of the expansion used for a simple extension of degree five. -/
def PowerExpansion (j : B[X] →+* K) (u : K) := ∀ z : K,
  ∃ p q : Fin 5 → B[X], z = ∑ r, j (p r) / j (q r) * u ^ r.val

/-- If `j` agrees on coefficients with the trivially valued copy `i`, `v (j X) = exp (-5)` and
`v u = exp m` for `m = 1, 2` or `-8`, then `PowerExpansion j u` gives `ResidueSection v i`. -/
theorem section_of_expansion (hi : ConstantCopy v i) (hc : ∀ a : B, j (C a) = i a)
    (hx : v (j X) = exp (-5)) {u : K} {m : ℤ} (hu : v u = exp m)
    (hm : m = 1 ∨ m = 2 ∨ m = -8) (h : PowerExpansion j u) : ResidueSection v i := by
  classical
  refine ⟨hi, ?_⟩
  intro z hz
  obtain ⟨p, q, rfl⟩ := h z
  let c := fun r => j (p r) / j (q r)
  let f := fun r : Fin 5 => c r * u ^ r.val
  change v (∑ r, f r) ≤ 1 at hz
  have hv (r : Fin 5) (hr : f r ≠ 0) : ∃ n : ℤ, v (f r) = exp (5 * n + r.val * m) := by
    have hn : c r ≠ 0 := left_ne_zero_of_mul hr
    obtain ⟨n, he⟩ := (coefficient_data hi hc hx hn (p r) (q r) rfl).1
    refine ⟨n, ?_⟩
    change v (c r * u ^ r.val) = _
    rw [map_mul, he, map_pow, hu, ← exp_nsmul, nsmul_eq_mul, exp_add]
  have hle : ∀ r, v (f r) ≤ 1 := by
    refine terms_le_one ?_ hz
    intro a b ha he
    have hb : f b ≠ 0 := (Valuation.ne_zero_iff v).mp
      (he.symm.trans_ne ((Valuation.ne_zero_iff v).mpr ha))
    obtain ⟨n, hn⟩ := hv a ha
    obtain ⟨l, hl⟩ := hv b hb
    rw [hn, hl, exp_injective.eq_iff] at he
    apply Fin.ext
    rcases hm with rfl | rfl | rfl <;> omega
  have hlt : v (∑ j ∈ Finset.univ.erase (0 : Fin 5), f j) < 1 := by
    apply v.map_sum_lt' zero_lt_one
    intro r hr
    refine lt_of_le_of_ne (hle _) ?_
    intro he
    have hn := (Valuation.ne_zero_iff v).mp (he.trans_ne one_ne_zero)
    obtain ⟨n, hₙ⟩ := hv r hn
    rw [hₙ, ← exp_zero, exp_injective.eq_iff] at he
    apply (Finset.mem_erase.mp hr).1
    apply Fin.ext
    rcases hm with rfl | rfl | rfl <;> omega
  have he : v.Cong (∑ r, f r) (c 0) := by
    rw [Valuation.cong_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5)),
      show f 0 = c 0 by simp [f], add_sub_cancel_left]
    exact hlt
  have h₀ : v (c 0) ≤ 1 := by simpa [f] using hle 0
  rcases h₀.eq_or_lt with h₁ | h₁
  · have hn := (Valuation.ne_zero_iff v).mp (h₁.trans_ne one_ne_zero)
    obtain ⟨b, hb⟩ := (coefficient_data hi hc hx hn (p 0) (q 0) rfl).2 h₁
    exact ⟨b, he.trans hb⟩
  · exact ⟨0, he.trans (by rw [map_zero]; exact Valuation.cong_zero_iff.mpr h₁)⟩

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
