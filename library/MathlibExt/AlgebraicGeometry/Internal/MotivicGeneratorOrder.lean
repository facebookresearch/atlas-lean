/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicCurveResidue

/-!
# Orders in two rational presentations of the same base

At a place trivial on `k` where `t` has order five, factor rational functions of `t` at zero. This
gives the order of any other nonzero generator vanishing there and transfers the order-one
condition at other places.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Elliptic WithZero Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K] {v : DV K} {t p : K}

private theorem const_copy (hv : TrivialOn k v) : ConstantCopy v (Algebra.ofId k K) := hv.eq_one

private theorem rational_data (hv : TrivialOn k v) (ht : v t = exp (-5)) (hp : p ≠ 0)
    (hmem : p ∈ k⟮t⟯) :
    (∃ n : ℤ, v p = exp (5 * n)) ∧ (v p = 1 → ∃ a : k, v.Cong p (algebraMap k K a)) := by
  obtain ⟨a, b, he⟩ := (IntermediateField.mem_adjoin_simple_iff k p).mp hmem
  let j : k[X] →+* K := (aeval t).toRingHom
  have hC (a : k) : j (C a) = Algebra.ofId k K a := aeval_C _ _
  have hx : v (j X) = exp (-5) := by change v (aeval t X) = _; rw [aeval_X]; exact ht
  exact coefficient_data (const_copy hv) hC hx hp a b he

/-- At a place trivial on `k` where `t` has order five, every valuation unit in `k⟮t⟯` has nonzero
scalar residue. -/
theorem scalar_residue (hv : TrivialOn k v) (ht : v t = exp (-5)) (hp : v p = 1)
    (hmem : p ∈ k⟮t⟯) : ∃ a : k, a ≠ 0 ∧ v.Cong p (algebraMap k K a) := by
  have hn := (Valuation.ne_zero_iff v).mp (hp.trans_ne one_ne_zero)
  obtain ⟨a, ha⟩ := (rational_data hv ht hn hmem).2 hp
  refine ⟨a, ?_, ha⟩
  intro h
  rw [h, map_zero, Valuation.cong_iff, sub_zero, hp] at ha
  exact lt_irrefl _ ha

private theorem value_rational (k : Type) [Field k] [Algebra k K] (ht : t ≠ 0)
    (hmem : t ∈ k⟮p⟯) : ∃ r : ℤ, ∀ w : DV K, TrivialOn k w → w p < 1 →
      ∀ n : ℤ, w p = exp n → w t = exp (n * r) := by
  obtain ⟨a, b, he⟩ := (IntermediateField.mem_adjoin_simple_iff k t).mp hmem
  have ha : a ≠ 0 := fun h => ht (he.trans (by rw [h, map_zero, zero_div]))
  have hb : b ≠ 0 := fun h => ht (he.trans (by rw [h, map_zero, div_zero]))
  obtain ⟨i, a', ha', rfl⟩ := split_at_zero a ha
  obtain ⟨j, b', hb', rfl⟩ := split_at_zero b hb
  refine ⟨(i : ℤ) - j, ?_⟩
  intro w hw hp n hn
  let f : k[X] →+* K := (aeval p).toRingHom
  have hC (a : k) : f (C a) = Algebra.ofId k K a := aeval_C _ _
  have hx : w (f X) < 1 := by change w (aeval p X) < 1; rwa [aeval_X]
  have unit (q : k[X]) (hq : q.eval 0 ≠ 0) : w (aeval p q) = 1 :=
    (eval_cong (const_copy hw) hC hx q).eq_of_eq_one (hw.eq_one _ hq)
  rw [he, map_mul, map_pow, aeval_X, map_mul, map_pow, aeval_X, w.map_div,
    map_mul, map_mul, unit _ ha', unit _ hb', mul_one, mul_one, map_pow, map_pow, hn,
    ← exp_nsmul, ← exp_nsmul, ← exp_sub, nsmul_eq_mul, nsmul_eq_mul]
  congr 1
  ring

/-- If `t,p` generate the same subfield over `k`, `p ≠ 0`, and both vanish at a place trivial on
`k` where `t` has order five, then `p` has order five there. At any place trivial on `k` where `p`
has order one, `t` has order one. -/
theorem generator_order (hv : TrivialOn k v) (ht : v t = exp (-5)) (hp : p ≠ 0)
    (hs : v p < 1) (h₁ : p ∈ k⟮t⟯) (h₂ : t ∈ k⟮p⟯) :
    v p = exp (-5) ∧ ∀ w : DV K, TrivialOn k w → w p = exp (-1) → w t = exp (-1) := by
  obtain ⟨m, hm⟩ := (rational_data hv ht hp h₁).1
  have ht' := (Valuation.ne_zero_iff v).mp (ht.trans_ne exp_pos.ne')
  obtain ⟨r, hr⟩ := value_rational k ht' h₂
  have he := hr v hv hs _ hm
  rw [ht, exp_injective.eq_iff, mul_assoc] at he
  rw [hm, ← exp_zero, exp_lt_exp] at hs
  have hmr : m * r = -1 := by omega
  have hmneg : m ≤ -1 := by omega
  have hrpos : 1 ≤ r := by
    by_contra! h
    have h₀ := mul_nonneg_of_nonpos_of_nonpos (by omega : m ≤ 0) (by omega : r ≤ 0)
    omega
  have hle : m * r ≤ m * 1 := mul_le_mul_of_nonpos_left hrpos (by omega)
  have hmn : m = -1 := by omega
  rw [hmn, neg_one_mul] at hmr
  have hr₁ : r = 1 := by omega
  refine ⟨by rw [hm, hmn]; rfl, ?_⟩
  intro w hw hp'
  have hlt : w p < 1 := by rw [hp', ← exp_zero, exp_lt_exp]; decide
  simpa only [hr₁, mul_one] using hr w hw hlt _ hp'

/-- At a place trivial on `k` where `t` has order five, for `p ∈ k⟮t⟯` either `p-c` for some scalar
`c` or `p⁻¹` has value less than one. -/
theorem local_parameter (hv : TrivialOn k v) (ht : v t = exp (-5)) (hmem : p ∈ k⟮t⟯) :
    (∃ a : k, v (p - algebraMap k K a) < 1) ∨ v p⁻¹ < 1 := by
  rcases lt_trichotomy (v p) 1 with h | h | h
  · exact .inl ⟨0, by rwa [map_zero, sub_zero]⟩
  · obtain ⟨a, _, ha⟩ := scalar_residue hv ht h hmem
    exact .inl ⟨a, ha⟩
  · right
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h

/-- If `v x = exp (-1)`, `v y = 1` and `u ≠ 0`, then `v (x * y * u ^ 5)` cannot be the
fifth power of a value of `v`. -/
theorem not_simple_at_branch {x y u : K} (hx : v x = exp (-1)) (hy : v y = 1)
    (he : ∃ d, v (x * y * u ^ 5) = v d ^ 5) (hu : u ≠ 0) : False := by
  obtain ⟨d, hd⟩ := he
  rw [map_mul, map_mul, hx, hy, mul_one, map_pow] at hd
  have hv := (Valuation.ne_zero_iff v).mpr hu
  have hn : v d ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 5 ≠ 0)] at hd
    exact mul_ne_zero exp_pos.ne' (pow_ne_zero 5 hv) hd
  rw [← exp_log hv, ← exp_log hn, ← exp_nsmul, ← exp_nsmul, ← exp_add,
    exp_injective.eq_iff, nsmul_eq_mul, nsmul_eq_mul] at hd
  norm_num at hd
  omega

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
