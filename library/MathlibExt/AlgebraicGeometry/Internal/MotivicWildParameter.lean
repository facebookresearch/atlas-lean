/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicWildLinear

/-!
# Rational changes of parameter in characteristic five

For `Split K`, `2 ≠ 0` and injective evaluation, consider reduced solutions of
`2 A(g) D g = l S(g)` with nonzero denominator and `l,S(g) ≠ 0`. Test constancy when the derivation
preserves the polynomial ring. For `3 ≠ 0` we also use reciprocal charts with stable coefficients
and `A(z) D z = S(z)` to compare fifth-power classes.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

namespace Wild

open Polynomial

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L]

/-- The two nontrivial cube roots of unity split over the coefficient field. -/
def Split (K : Type) [Field K] : Prop :=
  ∃ b c : K, b + c = -1 ∧ b * c = 1 ∧ 1 ≠ b ∧ 1 ≠ c ∧ b ≠ c

/-- A homomorphism of coefficient fields carries the two distinct roots along. -/
theorem Split.map (hs : Split K) (i : K →+* L) : Split L := by
  obtain ⟨b, c, h₁, h₂, h₃, h₄, h₅⟩ := hs
  exact ⟨i b, i c, by rw [← map_add, h₁, map_neg, map_one], by rw [← map_mul, h₂, map_one],
    by simpa only [map_one] using i.injective.ne h₃,
    by simpa only [map_one] using i.injective.ne h₄, i.injective.ne h₅⟩

/-- Over an algebraically closed field of characteristic different from three, `T²+T+1` supplies
two distinct nontrivial cube roots of unity. -/
theorem split_of_closed [IsAlgClosed K] (h₃ : (3 : K) ≠ 0) : Split K := by
  let p : K[X] := X ^ 2 + X + 1
  have hp : p.degree ≠ 0 := by
    intro h
    have hh := congrArg (fun q : K[X] => q.coeff 2) (eq_C_of_degree_le_zero h.le)
    simp [p, coeff_X_pow, coeff_X] at hh
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root p hp
  have he : b ^ 2 + b + 1 = 0 := by simpa [p, IsRoot] using hb
  let c := -1 - b
  have hc : b * c = 1 := by dsimp only [c]; linear_combination -he
  have h₁ : 1 ≠ b := by
    intro h
    apply h₃
    rw [← h] at he
    linear_combination he
  have h₂ : 1 ≠ c := by
    intro h
    rw [← h, mul_one] at hc
    exact h₁ hc.symm
  refine ⟨b, c, by dsimp only [c]; ring, hc, h₁, h₂, ?_⟩
  intro h
  have ht : 2*b + 1 = 0 := by dsimp only [c] at h; linear_combination h
  apply h₃
  linear_combination 4 * he - (2*b+1) * ht

private theorem cubes_ne {j : K[X] →+* L} {p q : K[X]} (hq : j q ≠ 0)
    {D : Derivation k L L} {l : L} (hl : l ≠ 0) (hg : S (j p / j q) ≠ 0)
    (he : 2 * A (j p / j q) * D (j p / j q) = l * S (j p / j q)) : q ^ 3 - p ^ 3 ≠ 0 := by
  intro h
  have hh := congrArg j (sub_eq_zero.mp h)
  rw [map_pow, map_pow] at hh
  rw [A, div_pow, ← hh, div_self (pow_ne_zero _ hq), sub_self, mul_zero, zero_mul] at he
  exact mul_ne_zero hl hg he.symm

/-- Assume `Split K`, `2 ≠ 0`, injective evaluation `j` and `Scaled D j 1`. A reduced fraction
`g = j p / j q` with `q ≠ 0`, `l ≠ 0` and `S g ≠ 0` solving `2 A(g) D g = j (C l) S(g)` lies in the
image of the coefficients. -/
theorem constant_in_free_variable {D : Derivation k L L} {j : K[X] →+* L}
    (hj : Function.Injective j) (hd : Scaled D j 1) (hs : Split K) (h₂ : (2 : K) ≠ 0)
    {p q : K[X]} (hpq : IsCoprime p q) (hq : q ≠ 0) {l : K} (hl : l ≠ 0)
    {g : L} (hg : g = j p / j q) (hne : S g ≠ 0)
    (he : 2 * A g * D g = j (C l) * S g) : ∃ c : K, g = j (C c) := by
  subst g
  obtain ⟨b, c, h₁, h₂', h₃, h₄, h₅⟩ := hs
  have hq' := (map_ne_zero_iff j hj).mpr hq
  have hl' := (map_ne_zero_iff j hj).mpr (C_ne_zero.mpr hl)
  have hne' := cubes_ne hq' hl' hne he
  obtain ⟨hP, hQ, _⟩ := degree_of_solution (n := 0) hj hd one_ne_zero (by simp) hpq hq hl h₂
    hne' he h₁ h₂' h₃ h₄ h₅
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  have hP' := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)
  have hQ' := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)
  change j p / j q = (j.comp C) _
  rw [map_div₀, RingHom.comp_apply, RingHom.comp_apply, ← hP', ← hQ']

private theorem reciprocal {D : Derivation k L L} {z : L} (hz : z ≠ 0)
    (he : A z * D z = S z) : A z⁻¹ * D z⁻¹ = S z⁻¹ := by
  calc
    _ = A z * D z / z ^ 5 := by
      rw [D.leibniz_inv, smul_eq_mul]
      unfold A
      field_simp
      ring
    _ = _ := by rw [he]; unfold S; field_simp; ring

private theorem scaled_poles {D : Derivation k L L} {j : K[X] →+* L}
    (hc : ∀ a : K, ∃ b : K, D (j (C a)) = j (C b))
    (he : A (j X) * D (j X) = S (j X)) : Scaled D j (poles K) := by
  apply scaled_of_generators D j _ hc
  refine ⟨X ^ 4 + X, ?_⟩
  rw [poles, map_sub, map_pow, map_one, map_add, map_pow]
  exact he

private theorem rev_lin {j l : K[X] →+* L} (hc : ∀ a : K, l (C a) = j (C a))
    (hx : l X = (j X)⁻¹) (a b : K) : l (lin b a) = j (lin a b) / j X ∨ j X = 0 := by
  by_cases h : j X = 0
  · exact .inr h
  left
  simp only [lin, map_add, map_mul, hc, hx]
  field_simp
  ring

private theorem determinant {j : K[X] →+* L} (hj : Function.Injective j)
    {a b c d : K} (hq : lin c d ≠ 0)
    (h : ∀ u : K, j (lin a b) / j (lin c d) ≠ j (C u)) : a * d ≠ b * c := by
  intro he
  have hq' := (map_ne_zero_iff j hj).mpr hq
  by_cases hc : c = 0
  · have hd : d ≠ 0 := fun hd => hq (by simp [lin, hc, hd])
    have ha : a = 0 := (mul_eq_zero.mp (he.trans (by rw [hc, mul_zero]))).resolve_right hd
    apply h (b / d)
    change _ = (j.comp C) _
    rw [map_div₀, RingHom.comp_apply, RingHom.comp_apply]
    simp [lin, ha, hc]
  · apply h (a / c)
    change _ = (j.comp C) _
    rw [map_div₀, div_eq_div_iff hq' ((_root_.map_ne_zero _).mpr hc)]
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_mul]
    apply congrArg j
    change (C a * X + C b) * C c = C a * (C c * X + C d)
    rw [mul_add, add_mul, ← map_mul, ← map_mul, he]
    ring

private theorem leading {D : Derivation k L L} {j j' : K[X] →+* L}
    (hj : Function.Injective j) (hj' : Function.Injective j')
    (hc : ∀ a : K, j' (C a) = j (C a)) (hx : j' X = (j X)⁻¹)
    (hd : Scaled D j' (poles K)) {a b c d l : K} (hl : l ≠ 0) (h₂ : (2 : K) ≠ 0)
    (hdet : a * d ≠ b * c) (hq : lin c d ≠ 0)
    (he : let g := j (lin a b) / j (lin c d)
          2 * A g * D g = j (C l) * S g) : c ^ 3 ≠ a ^ 3 := by
  have hz := (map_ne_zero_iff j hj).mpr X_ne_zero
  have hq' : j' (lin d c) ≠ 0 := by
    rw [(rev_lin hc hx c d).resolve_right hz]
    exact div_ne_zero ((map_ne_zero_iff j hj).mpr hq) hz
  have hf : j' (lin b a) / j' (lin d c) = j (lin a b) / j (lin c d) := by
    rw [(rev_lin hc hx a b).resolve_right hz, (rev_lin hc hx c d).resolve_right hz]
    exact div_div_div_cancel_right₀ hz _ _
  apply leading_ne hl h₂ hdet
  apply raw_dvd hj' hd ((map_ne_zero_iff j' hj').mp hq')
  rw [hf, hc]
  exact he

/-- Assume `Split K`, `2,3 ≠ 0` and injective reciprocal charts agreeing on coefficients. If `D`
preserves the coefficients and `A(z) D z = S(z)` for `z = j X`, then a nonconstant reduced solution
of `2 A(g) D g = j (C l) S(g)` with nonzero denominator and `l,S(g) ≠ 0` satisfies `S g = r⁵ * S z`
for some `r`. -/
theorem solution_class {D : Derivation k L L} {j j' : K[X] →+* L}
    (hj : Function.Injective j) (hj' : Function.Injective j')
    (hc : ∀ a : K, j' (C a) = j (C a)) (hx : j' X = (j X)⁻¹)
    (hd : ∀ a : K, ∃ b : K, D (j (C a)) = j (C b))
    (hz : A (j X) * D (j X) = S (j X)) (hs : Split K)
    (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) {p q : K[X]}
    (hpq : IsCoprime p q) (hq : q ≠ 0) {l : K} (hl : l ≠ 0)
    {g : L} (hg : g = j p / j q) (hne : S g ≠ 0) (hnc : ∀ u : K, g ≠ j (C u))
    (he : 2 * A g * D g = j (C l) * S g) : ∃ r : L, S g = r ^ 5 * S (j X) := by
  subst g
  have hX := (map_ne_zero_iff j hj).mpr X_ne_zero
  have hd' : Scaled D j' (poles K) := by
    apply scaled_poles
    · intro a
      obtain ⟨b,hb⟩ := hd a
      exact ⟨b, by rw [hc, hc, hb]⟩
    · rw [hx]; exact reciprocal hX hz
  obtain ⟨s, t, hst, hst', h₁s, h₁t, hne'⟩ := hs
  have hq' := (map_ne_zero_iff j hj).mpr hq
  have hl' := (map_ne_zero_iff j hj).mpr (C_ne_zero.mpr hl)
  have hG := cubes_ne hq' hl' hne he
  have h₀ : poles K ≠ 0 := by
    intro h
    have hh := congrArg (Polynomial.eval 0) h
    simp [poles] at hh
  have hdeg : (poles K).natDegree ≤ 2 * 1 + 1 := by
    apply (natDegree_sub_le ..).trans
    simp
  obtain ⟨hp₁, hq₁, hdiv⟩ := degree_of_solution hj (scaled_poles hd hz) h₀ hdeg hpq hq hl h₂
    hG he hst hst' h₁s h₁t hne'
  obtain ⟨a, b, rfl⟩ : ∃ a b, p = lin a b :=
    ⟨p.coeff 1, p.coeff 0, eq_X_add_C_of_natDegree_le_one hp₁⟩
  obtain ⟨c, d, rfl⟩ : ∃ c d, q = lin c d :=
    ⟨q.coeff 1, q.coeff 0, eq_X_add_C_of_natDegree_le_one hq₁⟩
  have hdet := determinant hj hq hnc
  have ht := leading hj hj' hc hx hd' hl h₂ hdet hq he
  have hshape := shape h₃ hdet ht hdiv
  simpa only [lin, map_add, map_mul, RingHom.comp_apply] using weight_of_shape (j.comp C) hX hshape

end Wild

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
