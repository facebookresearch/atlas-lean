/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicStable

/-!
# Splitting the wild surface by Frobenius

Over algebraically closed `k` of characteristic five, assume `a ≠ 0` and elliptic `model a`. For
`Surface i t u` satisfying `i (w a) = S t ^ m * u ^ 5` with `m = 1` or `2`, split the equation by
Frobenius and use a derivation to detect fifth powers.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

namespace Wild

open Polynomial IntermediateField Elliptic

variable {k B K L : Type} [Field k] [Field B] [Field K] [Field L]

private instance primeFiveSplit : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- If `z` is transcendental over `B`, then `z`, `S z`, `A z` and `2 * z - S z` are nonzero. -/
theorem nonzero_at_transcendental [Algebra B K] {z : K} (ht : Transcendental B z) :
    z ≠ 0 ∧ S z ≠ 0 ∧ A z ≠ 0 ∧ 2 * z - S z ≠ 0 := by
  have h₃ : z ^ 3 ≠ 1 := fun h => ht ⟨X ^ 3 - C 1, X_pow_sub_C_ne_zero (by decide) _, by
    rw [map_sub, map_pow, aeval_X, aeval_C, map_one, h, sub_self]⟩
  have h₃' : z ^ 3 ≠ -1 := fun h => ht ⟨X ^ 3 - C (-1), X_pow_sub_C_ne_zero (by decide) _, by
    rw [map_sub, map_pow, aeval_X, aeval_C, map_neg, map_one, h, sub_self]⟩
  have hz : z ≠ 0 := fun h => ht (by rw [h]; exact isAlgebraic_zero)
  refine ⟨hz, ?_, sub_ne_zero.mpr h₃.symm, ?_⟩
  · rw [S, show z ^ 4 + z = (z ^ 3 + 1) * z by ring]
    exact mul_ne_zero (fun h => h₃' (eq_neg_of_add_eq_zero_left h)) hz
  · rw [S, show 2 * z - (z ^ 4 + z) = (1 - z ^ 3) * z by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h₃.symm) hz

/-- An arbitrary derivation extends to the rational line with prescribed value on `X`. -/
theorem rational_extension [Algebra k B] (d : Derivation k B B) (Y : RatFunc B) :
    ∃ D : Derivation k (RatFunc B) (RatFunc B), (∀ b, D (RatFunc.C b) = RatFunc.C (d b)) ∧
      D RatFunc.X = Y := by
  let i := IsScalarTower.toAlgHom k B (RatFunc B)
  apply extend_rational i d RatFunc.X Y (algebraMap B[X] (RatFunc B))
    (RatFunc.algebraMap_injective _) RatFunc.algebraMap_C RatFunc.algebraMap_X
  intro z
  exact ⟨z.num, z.denom, z.num_div_denom.symm⟩

private theorem powers_killed [Algebra k L] [CharP L 5] (D : Derivation k L L) (z : L) :
    D (z ^ 5) = 0 := by
  rw [D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero L 5, zero_mul]

/-- If `t,u` generate `K` over `B` and `D` kills the images under `g` of all coefficients
from `B` and of `t,u`, then `D` kills the image of `K`. -/
theorem all_killed [Algebra B K] [Algebra k L] {t u : K} (h : Generate B t u)
    (g : K →+* L) (D : Derivation k L L) (hc : ∀ b, D (g (algebraMap B K b)) = 0)
    (ht : D (g t) = 0) (hu : D (g u) = 0) : ∀ z, D (g z) = 0 := by
  let F : IntermediateField B K := {
    carrier := {z | D (g z) = 0}
    zero_mem' := by change D (g 0) = 0; rw [map_zero, map_zero]
    one_mem' := by change D (g 1) = 0; rw [map_one, D.map_one_eq_zero]
    add_mem' := by
      intro x y hx hy
      change D (g (x + y)) = 0
      rw [map_add, map_add, show D (g x) = 0 from hx, show D (g y) = 0 from hy, zero_add]
    mul_mem' := by
      intro x y hx hy
      change D (g (x * y)) = 0
      rw [map_mul, D.leibniz, show D (g x) = 0 from hx, show D (g y) = 0 from hy,
        smul_zero, smul_zero, add_zero]
    inv_mem' := by
      intro x hx
      change D (g x⁻¹) = 0
      rw [map_inv₀, D.leibniz_inv, show D (g x) = 0 from hx, smul_zero]
    algebraMap_mem' := hc }
  have htop := h F ht hu
  exact fun z => show z ∈ F from htop.symm ▸ mem_top

/-- The rational model of the wild twist, with an explicit map on all three generators. -/
private theorem split_map [Algebra B K] [CharP B 5] {t u : K} (ht : Transcendental B t)
    (hgen : Generate B t u) {m : ℕ} (hm : m = 1 ∨ m = 2) {w : B} (hw : w ≠ 0)
    (he : algebraMap B K w = S t ^ m * u ^ 5) :
    ∃ f : K →+* RatFunc B, (∀ b, f (algebraMap B K b) = RatFunc.C (b ^ 5)) ∧
      f t = RatFunc.X ^ 5 ∧ f u = RatFunc.C w / S RatFunc.X ^ m := by
  let M := RatFunc B
  let z : M := RatFunc.X
  let s := (X ^ 4 + X : B[X])
  let F := B⟮t⟯
  let p := AdjoinSimple.gen B t
  let alg := (aeval (R := B) p).toRingHom.toAlgebra
  have hr : IsFractionRing B[X] F := fraction_gen ht
  let j := (frobenius M 5).comp (algebraMap B[X] M)
  have hj : Function.Injective j := (frobenius_inj M 5).comp (RatFunc.algebraMap_injective B)
  let g : F →+* M := IsFractionRing.lift hj
  have hg (q : B[X]) : g (aeval p q) = (algebraMap B[X] M q) ^ 5 :=
    IsFractionRing.lift_algebraMap hj q
  have hgc (b : B) : g (algebraMap B F b) = RatFunc.C (b ^ 5) := by
    rw [← aeval_C p b, hg, RatFunc.algebraMap_C, map_pow]
  have hgp : g p = z ^ 5 := by rw [← aeval_X (R := B) p, hg, RatFunc.algebraMap_X]
  let b := algebraMap B F w / aeval p s ^ m
  have hn (x : F) : x ^ 5 ≠ b := no_twist_root ht (wild_simple B) hw hm x
  have hu : u ^ 5 = algebraMap F K b := by
    have hne : S t ≠ 0 := (nonzero_at_transcendental ht).2.1
    dsimp only [b, F, p]
    rw [map_div₀, map_pow, gen_eval, ← IsScalarTower.algebraMap_apply, he]
    have hs : aeval t s = S t := by unfold s S; rw [map_add, map_pow, aeval_X]
    rw [hs, mul_div_cancel_left₀ _ (pow_ne_zero _ hne)]
  have hv : (RatFunc.C w / S z ^ m) ^ 5 = g b := by
    have hs : aeval p s = S p := by unfold s S; rw [map_add, map_pow, aeval_X]
    unfold b
    rw [map_div₀, map_pow, hgc, hs, div_pow, map_pow, S, S, map_add, map_pow, hgp]
    have hh := S_frob z
    unfold S at hh
    rw [← hh, ← pow_mul, ← pow_mul, Nat.mul_comm m 5]
  obtain ⟨_, f, hf, hfu⟩ := radical_lift hgen.top hn hu g _ hv
  refine ⟨f, ?_, ?_, hfu⟩
  · intro d
    rw [IsScalarTower.algebraMap_apply B F K, hf, hgc]
  · exact (hf p).trans hgp

private theorem zero_ratio [Algebra k L] {D : Derivation k L L} {x y : L}
    (hx : D x = x) (hy' : D y = y) : D (x / y) = 0 := by
  rw [D.leibniz_div, hx, hy', smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_comm y x, sub_self,
    mul_zero]

variable [Algebra k K] [IsAlgClosed k] [CharP k 5] {a : k}

/-- Over algebraically closed `k` of characteristic five, take `a ≠ 0` with elliptic `model a`. For
`Surface i t u` with `i (w a) = S t ^ m * u ^ 5`, `m = 1` or `2`, the Frobenius embedding into the
rational line admits a derivation killing its image and extending the normalised coefficient
derivation. -/
theorem split_with_derivative (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    {i : CubicField a →ₐ[k] K} {t u : K} (hs : Surface i t u) {m : ℕ} (hm : m = 1 ∨ m = 2)
    (he : i (w a) = S t ^ m * u ^ 5) :
    let B := CubicField a
    let M := RatFunc B
    let z := (RatFunc.X : M)
    ∃ (f : K →+* M) (D : Derivation k M M) (d : Derivation k B B),
      (∀ b, f (i b) = RatFunc.C (b ^ 5)) ∧ f t = z ^ 5 ∧ f u = RatFunc.C (w a) / S z ^ m ∧
      (∀ b, D (RatFunc.C b) = RatFunc.C (d b)) ∧ d (w a) = w a ∧
      (∀ y, d y = 0 → ∃ r, r ^ 5 = y) ∧ (m : M) * A z * D z = S z ∧ ∀ y, D (f y) = 0 := by
  intro B M z
  have hb : CharP B 5 := charP_of_injective_ringHom (algebraMap k B).injective 5
  have hw : w a ≠ 0 := fun h => w_not_fifth ha hΔ 0 (by simp [h])
  let alg := i.toRingHom.toAlgebra
  obtain ⟨ht, hg⟩ := hs
  obtain ⟨f, hf, hfz, hfu⟩ := split_map ht hg hm hw he
  obtain ⟨D₀, h₀, h₁⟩ := exists_tangent (model a)
  have htan : Tangent (model a) D₀ := ⟨h₀, h₁⟩
  obtain ⟨v, _, _, _, _, hv, _⟩ := derivative_at_origin ha hΔ htan
  obtain ⟨d, hd, hk⟩ := normal_derivative ha hΔ htan
    ((Valuation.ne_zero_iff v).mp (hv.trans_ne one_ne_zero))
  have hm₀ : (m : M) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff M 5]
    rcases hm with rfl | rfl <;> decide
  obtain ⟨_, hz, hz', _⟩ := nonzero_at_transcendental (RatFunc.transcendental_X (K := B))
  obtain ⟨D, hD, hDz⟩ := rational_extension d (S z / ((m : M) * A z))
  have hd' : (m : M) * A z * D z = S z := by rw [hDz, mul_div_cancel₀ _ (mul_ne_zero hm₀ hz')]
  refine ⟨f, D, d, hf, hfz, hfu, hD, hd, hk, hd', all_killed hg f D ?_ ?_ ?_⟩
  · intro b
    rw [hf, hD, powers_killed, map_zero]
  · rw [hfz]; exact powers_killed D _
  · rw [hfu]
    apply zero_ratio (by rw [hD, hd])
    rw [D.leibniz_pow, derivative_S, nsmul_eq_mul, smul_eq_mul]
    change (m : M) * (S z ^ (m - 1) * (A z * D z)) = S z ^ m
    calc
      _ = S z ^ (m - 1) * ((m : M) * A z * D z) := by ring
      _ = _ := by
        rw [hd', ← pow_succ, Nat.sub_add_cancel (by rcases hm with rfl | rfl <;> decide)]

/-- Over algebraically closed `k` of characteristic five, take `a ≠ 0` with elliptic `model a`. For
`Surface i t u` with `i (w a) = S t ^ m * u ^ 5`, `m = 1` or `2`, the element `i (w a)` is not a
fifth power in the surface field. -/
theorem still_nonpower (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    {i : CubicField a →ₐ[k] K} {t u : K} (hs : Surface i t u) {m : ℕ} (hm : m = 1 ∨ m = 2)
    (he : i (w a) = S t ^ m * u ^ 5) (y : K) : y ^ 5 ≠ i (w a) := by
  obtain ⟨f, D, d, hf, _, _, hD, hd, _, _, hall⟩ := split_with_derivative ha hΔ hs hm he
  intro hy
  have hb : CharP (CubicField a) 5 :=
    charP_of_injective_ringHom (algebraMap k (CubicField a)).injective 5
  have h : f y = RatFunc.C (w a) := by
    apply frobenius_inj _ 5
    change f y ^ 5 = RatFunc.C (w a) ^ 5
    rw [← map_pow, hy, hf, map_pow]
  have hh := hall y
  rw [h, hD, hd] at hh
  have hw : w a ≠ 0 := fun h => w_not_fifth ha hΔ 0 (by simp [h])
  exact ((_root_.map_ne_zero _).mpr hw) hh

end Wild

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
