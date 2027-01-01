/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.RingTheory.GradedAlgebra.Basic

import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel

/-!
# Derived brackets of differential Batalin–Vilkovisky algebras

Let `A` be a `ℤ`-graded algebra over a commutative semiring, with grading `𝒜` (`GradedAlgebra 𝒜`),
graded commutative. A *differential Batalin–Vilkovisky algebra* (dGBV algebra) structure on it is
a differential `d` of degree `+1` that is a graded derivation, and an operator `Δ` of degree `-1`
with `Δ² = 0` and `dΔ + Δd = 0`, subject to the Batalin–Vilkovisky axiom below. The bracket of
`α ∈ 𝒜ᵐ` and `β` is the failure of `Δ` to be a derivation:
`[α, β] = α Δβ + (-1)ᵐ (Δα) β - (-1)ᵐ Δ(α β)`,
extended to all `α` by linearity through the decomposition into homogeneous components
(`MathlibExt.DGBVAlgebra.bracket`); the Batalin–Vilkovisky axiom asks that `[α, -]` be a graded
derivation of the product. This bracket is the negative of the operator `δ_α` of Huybrechts, so
`d + [φ, -] = d - δ_φ`.

From these axioms we prove that the bracket is a graded odd Lie bracket:

* graded antisymmetry, `[α, β] = -(-1)^{(m+1)(n+1)} [β, α]` (`DGBVAlgebra.bracket_antisymm`);
* `Δ` and `d` are derivations of the bracket (`DGBVAlgebra.delta_bracket`,
  `DGBVAlgebra.d_bracket`);
* the graded Jacobi identity, `[α, [β, γ]] = [[α, β], γ] + (-1)^{(m+1)(n+1)} [β, [α, γ]]`
  (`DGBVAlgebra.bracket_bracket`);

and, for `φ` homogeneous of even degree `m`, the identity `2 (d + [φ, -])² = [2 dφ + [φ, φ], -]`
(`DGBVAlgebra.two_smul_deformed_sq`) for the deformed operator `d + [φ, -]`. This operator is odd:
`d` raises degrees by `1` and `[φ, -]` shifts them by `m - 1`, both odd; it is guaranteed to have
degree `+1` when `m = 2`, but not for other even `m` (for `φ = 0` it is `d`, of degree `+1`,
whatever `m`). So when `2` is invertible, the deformed operator squares to zero if and only if the
operator `[dφ + ½ [φ, φ], -]` vanishes (`DGBVAlgebra.deformed_sq_eq_zero_iff`); this holds in
particular when `φ` solves the master equation `dφ + ½ [φ, φ] = 0`, and for `m = 2` it is then a
differential of degree `+1`.

Signs `(-1)ⁿ` are written `n.negOnePow • x`, with `Int.negOnePow n : ℤˣ`.

## Main declarations

* `MathlibExt.DGBVAlgebra`, `MathlibExt.DGBVAlgebra.bracket` and `DGBVAlgebra.bracket_eq`.
* `MathlibExt.DGBVAlgebra.bracket_antisymm`, `DGBVAlgebra.delta_bracket`,
  `DGBVAlgebra.d_bracket` and `DGBVAlgebra.bracket_bracket`.
* `MathlibExt.DGBVAlgebra.two_smul_deformed_sq` and `DGBVAlgebra.deformed_sq_eq_zero_iff`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Appendix 6.A.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

namespace MathlibExt

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- The Batalin–Vilkovisky bracket formula in degree `m`:
`α ↦ β ↦ α Δβ + (-1)ᵐ (Δα) β - (-1)ᵐ Δ(α β)`. It is the bracket of `α` and `β` when `α` has
degree `m`. -/
def bvBracketOfDegree (Δ : A →ₗ[R] A) (m : ℤ) : A →ₗ[R] A →ₗ[R] A :=
  (LinearMap.mul R A).compl₂ Δ + m.negOnePow • (LinearMap.mul R A).comp Δ -
    m.negOnePow • (LinearMap.mul R A).compr₂ Δ

private theorem units_smul_linearMap_apply {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) : (u • f) x = u • f x := by
  rw [Units.smul_def, Units.smul_def, LinearMap.smul_apply]

theorem bvBracketOfDegree_apply (Δ : A →ₗ[R] A) (m : ℤ) (α β : A) :
    bvBracketOfDegree Δ m α β = α * Δ β + m.negOnePow • (Δ α * β) - m.negOnePow • Δ (α * β) := by
  simp only [bvBracketOfDegree, LinearMap.add_apply, LinearMap.sub_apply,
    units_smul_linearMap_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearMap.compr₂_apply, LinearMap.mul_apply']

/-- A **differential Batalin–Vilkovisky algebra** structure on a graded commutative `ℤ`-graded
algebra `A` with grading `𝒜`: a differential `d` of degree `+1` that is a graded derivation, and an
operator `delta` (`Δ`) of degree `-1` with `Δ² = 0` and `dΔ = -Δd`, such that for homogeneous
`α ∈ 𝒜ᵐ` the bracket `[α, -] = α Δ(-) + (-1)ᵐ (Δα) (-) - (-1)ᵐ Δ(α -)` is a graded derivation of
the product of parity `m + 1` (the Batalin–Vilkovisky axiom). Graded commutativity of the product
is part of the structure; for `x` of odd degree it gives only `2 x² = 0` (the usual definition
also asks `x² = 0` when `2` is not invertible, which nothing here needs). -/
structure DGBVAlgebra (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] where
  /-- The differential `d`, of degree `+1`. -/
  d : A →ₗ[R] A
  /-- The operator `Δ`, of degree `-1`. -/
  delta : A →ₗ[R] A
  d_mem : ∀ {n : ℤ} {x : A}, x ∈ 𝒜 n → d x ∈ 𝒜 (n + 1)
  delta_mem : ∀ {n : ℤ} {x : A}, x ∈ 𝒜 n → delta x ∈ 𝒜 (n - 1)
  d_d : ∀ x : A, d (d x) = 0
  delta_delta : ∀ x : A, delta (delta x) = 0
  d_delta : ∀ x : A, d (delta x) = -delta (d x)
  mul_comm_of_mem : ∀ {m n : ℤ} {x y : A}, x ∈ 𝒜 m → y ∈ 𝒜 n → x * y = (m * n).negOnePow • (y * x)
  d_mul : ∀ {m : ℤ} {x : A}, x ∈ 𝒜 m → ∀ y : A, d (x * y) = d x * y + m.negOnePow • (x * d y)
  bv : ∀ {m n : ℤ} {α β : A}, α ∈ 𝒜 m → β ∈ 𝒜 n → ∀ γ : A,
    bvBracketOfDegree delta m α (β * γ) = bvBracketOfDegree delta m α β * γ +
      ((m + 1) * n).negOnePow • (β * bvBracketOfDegree delta m α γ)

namespace DGBVAlgebra

variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] (G : DGBVAlgebra 𝒜)

/-- The bracket of a dGBV algebra: on `α ∈ 𝒜ᵐ`, `[α, β] = α Δβ + (-1)ᵐ (Δα) β - (-1)ᵐ Δ(α β)`
(`DGBVAlgebra.bracket_eq`), extended by linearity through the decomposition of `α` into
homogeneous components. -/
def bracket : A →ₗ[R] A →ₗ[R] A :=
  (DirectSum.toModule R ℤ (A →ₗ[R] A) fun i => (bvBracketOfDegree G.delta i).comp (𝒜 i).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

theorem bracket_eq {m : ℤ} {α : A} (hα : α ∈ 𝒜 m) (β : A) :
    G.bracket α β = α * G.delta β + m.negOnePow • (G.delta α * β) -
      m.negOnePow • G.delta (α * β) := by
  rw [← bvBracketOfDegree_apply, bracket, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝒜 hα, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof, LinearMap.comp_apply, Submodule.subtype_apply]

private theorem units_smul_mul (u : ℤˣ) (x y : A) : (u • x) * y = u • (x * y) := by
  rw [Units.smul_def, Units.smul_def, smul_mul_assoc]

private theorem mul_units_smul (u : ℤˣ) (x y : A) : x * (u • y) = u • (x * y) := by
  rw [Units.smul_def, Units.smul_def, mul_smul_comm]

/-! Distributivity in `A` only (not in the exponents of the signs). -/
private theorem dgbv_sub_mul (x y z : A) : (x - y) * z = x * z - y * z := sub_mul x y z
private theorem dgbv_mul_sub (x y z : A) : x * (y - z) = x * y - x * z := mul_sub x y z

/-- The Batalin–Vilkovisky axiom: for `α ∈ 𝒜ᵐ` and `β ∈ 𝒜ⁿ`,
`[α, β γ] = [α, β] γ + (-1)^{(m+1)n} β [α, γ]`. -/
theorem bracket_mul {m n : ℤ} {α β : A} (hα : α ∈ 𝒜 m) (hβ : β ∈ 𝒜 n) (γ : A) :
    G.bracket α (β * γ) = G.bracket α β * γ + ((m + 1) * n).negOnePow • (β * G.bracket α γ) := by
  simp only [G.bracket_eq hα, ← bvBracketOfDegree_apply]
  exact G.bv hα hβ γ

/-- Graded pieces are closed under negation (automatic from the decomposition, even when `R` is
only a semiring). -/
private theorem neg_mem_of_mem {n : ℤ} {x : A} (hx : x ∈ 𝒜 n) : -x ∈ 𝒜 n := by
  classical
  have h0 : DirectSum.decompose 𝒜 (-x + x) =
      DirectSum.decompose 𝒜 (-x) + DirectSum.decompose 𝒜 x := DirectSum.decompose_add 𝒜 _ _
  rw [neg_add_cancel, DirectSum.decompose_zero] at h0
  have h1 := congrArg (fun z : DirectSum ℤ (fun i => 𝒜 i) => (z n : A)) h0
  simp only [DirectSum.zero_apply, ZeroMemClass.coe_zero, DirectSum.add_apply, Submodule.coe_add,
    DirectSum.decompose_of_mem_same 𝒜 hx] at h1
  rw [← eq_neg_of_add_eq_zero_left h1.symm]
  exact SetLike.coe_mem _

private theorem units_smul_mem {n : ℤ} (u : ℤˣ) {x : A} (hx : x ∈ 𝒜 n) : u • x ∈ 𝒜 n := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hx
  · rw [Units.neg_smul, one_smul]; exact neg_mem_of_mem hx

/-- The bracket of elements of degrees `m` and `n` has degree `m + n - 1`. -/
theorem bracket_mem {m n : ℤ} {α β : A} (hα : α ∈ 𝒜 m) (hβ : β ∈ 𝒜 n) :
    G.bracket α β ∈ 𝒜 (m + n - 1) := by
  rw [G.bracket_eq hα, sub_eq_add_neg (α * G.delta β + _)]
  refine add_mem (add_mem ?_ (units_smul_mem (𝒜 := 𝒜) _ ?_))
    (neg_mem_of_mem (𝒜 := 𝒜) (units_smul_mem (𝒜 := 𝒜) _ ?_))
  · have := SetLike.mul_mem_graded hα (G.delta_mem hβ)
    rwa [show m + (n - 1) = m + n - 1 by abel] at this
  · have := SetLike.mul_mem_graded (G.delta_mem hα) hβ
    rwa [show m - 1 + n = m + n - 1 by abel] at this
  · exact G.delta_mem (SetLike.mul_mem_graded hα hβ)

/-- A sign `n.negOnePow`, evaluated from the parity of `n`. -/
private theorem negOnePow_eq_ite (n : ℤ) : n.negOnePow = if Even n then 1 else -1 := by
  split_ifs with h
  · exact Int.negOnePow_even n h
  · exact Int.negOnePow_odd n (Int.not_even_iff_odd.1 h)

/-- Evaluate the signs `k.negOnePow` from the parities given, then simplify. -/
local macro "dgbv_signs" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [negOnePow_eq_ite, Int.even_mul, Int.even_add_one, Int.even_sub_one, Int.even_add,
    ← Int.not_even_iff_odd, Units.neg_smul, smul_add, smul_neg, smul_sub, $hs,*])

/-- `ΔdΔ = 0`. -/
theorem delta_d_delta (x : A) : G.delta (G.d (G.delta x)) = 0 := by
  have h := G.d_delta (G.delta x)
  rw [G.delta_delta, map_zero, eq_comm, neg_eq_zero] at h
  exact h

/-- **Graded antisymmetry of the bracket.** For `α ∈ 𝒜ᵐ` and `β ∈ 𝒜ⁿ`,
`[α, β] = -(-1)^{(m+1)(n+1)} [β, α]`. -/
theorem bracket_antisymm {m n : ℤ} {α β : A} (hα : α ∈ 𝒜 m) (hβ : β ∈ 𝒜 n) :
    G.bracket α β = -(((m + 1) * (n + 1)).negOnePow • G.bracket β α) := by
  rw [G.bracket_eq hα, G.bracket_eq hβ, G.mul_comm_of_mem hα (G.delta_mem hβ),
    G.mul_comm_of_mem (G.delta_mem hα) hβ, G.mul_comm_of_mem hα hβ]
  by_cases hm : Even m <;> by_cases hn : Even n <;> dgbv_signs [hm, hn] <;> abel

/-- **`Δ` is a derivation of the bracket.** For `α ∈ 𝒜ᵐ`, `Δ[α, x] = [Δα, x] - (-1)ᵐ [α, Δx]`. -/
theorem delta_bracket {m : ℤ} {α : A} (hα : α ∈ 𝒜 m) (x : A) :
    G.delta (G.bracket α x) = G.bracket (G.delta α) x - m.negOnePow • G.bracket α (G.delta x) := by
  rw [G.bracket_eq hα, G.bracket_eq (G.delta_mem hα), G.bracket_eq hα]
  simp only [map_add, map_sub, map_zsmul_unit, G.delta_delta, mul_zero, zero_mul]
  by_cases hm : Even m <;> dgbv_signs [hm] <;> abel

/-- **`d` is a derivation of the bracket.** For `α ∈ 𝒜ᵐ`, `d[α, β] = [dα, β] - (-1)ᵐ [α, dβ]`. -/
theorem d_bracket {m : ℤ} {α : A} (hα : α ∈ 𝒜 m) (β : A) :
    G.d (G.bracket α β) = G.bracket (G.d α) β - m.negOnePow • G.bracket α (G.d β) := by
  rw [G.bracket_eq hα, G.bracket_eq (G.d_mem hα), G.bracket_eq hα]
  simp only [map_add, map_sub, map_zsmul_unit, G.d_mul hα, G.d_mul (G.delta_mem hα), G.d_delta,
    mul_neg, neg_mul]
  by_cases hm : Even m <;> dgbv_signs [hm] <;> abel

/-- **Graded Jacobi identity.** For `α ∈ 𝒜ᵐ` and `β ∈ 𝒜ⁿ`,
`[α, [β, γ]] = [[α, β], γ] + (-1)^{(m+1)(n+1)} [β, [α, γ]]`. -/
theorem bracket_bracket {m n : ℤ} {α β : A} (hα : α ∈ 𝒜 m) (hβ : β ∈ 𝒜 n) (γ : A) :
    G.bracket α (G.bracket β γ) =
      G.bracket (G.bracket α β) γ +
        ((m + 1) * (n + 1)).negOnePow • G.bracket β (G.bracket α γ) := by
  have h3 := G.delta_bracket hα (β * γ)
  rw [G.bracket_mul hα hβ γ, G.bracket_mul (G.delta_mem hα) hβ γ] at h3
  have h6 : G.bracket α (G.delta (β * γ)) = m.negOnePow • (G.bracket (G.delta α) β * γ +
      ((m - 1 + 1) * n).negOnePow • (β * G.bracket (G.delta α) γ) -
      G.delta (G.bracket α β * γ + ((m + 1) * n).negOnePow • (β * G.bracket α γ))) := by
    rw [h3, sub_sub_cancel, smul_smul, Int.units_mul_self, one_smul]
  rw [G.bracket_eq hβ γ, map_sub, map_add, map_zsmul_unit, map_zsmul_unit,
    G.bracket_mul hα hβ (G.delta γ), G.bracket_mul hα (G.delta_mem hβ) γ, h6,
    G.bracket_eq (G.bracket_mem hα hβ) γ, G.delta_bracket hα β, G.bracket_eq hβ (G.bracket α γ),
    G.delta_bracket hα γ]
  simp only [map_add, map_zsmul_unit, dgbv_sub_mul (A := A), dgbv_mul_sub (A := A),
    units_smul_mul (A := A), mul_units_smul (A := A)]
  by_cases hm : Even m <;> by_cases hn : Even n <;> dgbv_signs [hm, hn] <;> abel

/-- For `φ` of even degree, `2 [φ, [φ, x]] = [[φ, φ], x]`. -/
theorem two_smul_bracket_bracket_self {m : ℤ} {φ : A} (hφ : φ ∈ 𝒜 m) (hm : Even m) (x : A) :
    (2 : R) • G.bracket φ (G.bracket φ x) = G.bracket (G.bracket φ φ) x := by
  have hj := G.bracket_bracket hφ hφ x
  rw [Int.negOnePow_mul_self, Int.negOnePow_succ, Int.negOnePow_even _ hm, Units.neg_smul,
    one_smul] at hj
  rw [two_smul]
  conv_lhs => arg 1; rw [hj]
  abel

/-- **The square of the deformed operator.** Let `φ` be homogeneous of even degree `m`. The odd
operator `d + [φ, -]` (guaranteed to have degree `+1` when `m = 2`, not for other even `m`)
satisfies `2 (d + [φ, -])² x = [2 dφ + [φ, φ], x]`. -/
theorem two_smul_deformed_sq {m : ℤ} {φ : A} (hφ : φ ∈ 𝒜 m) (hm : Even m) (x : A) :
    (2 : R) • (G.d + G.bracket φ) ((G.d + G.bracket φ) x) =
      G.bracket ((2 : R) • G.d φ + G.bracket φ φ) x := by
  simp only [LinearMap.add_apply, map_add, G.d_d, zero_add, G.d_bracket hφ,
    Int.negOnePow_even _ hm, one_smul, map_smul, LinearMap.smul_apply, smul_add, smul_sub,
    ← G.two_smul_bracket_bracket_self hφ hm x]
  abel

/-- **The square of the deformed operator**, when `2` is invertible: for `φ` homogeneous of even
degree, the odd operator `d + [φ, -]` satisfies `(d + [φ, -])² x = [dφ + ½ [φ, φ], x]`. -/
theorem deformed_sq [Invertible (2 : R)] {m : ℤ} {φ : A} (hφ : φ ∈ 𝒜 m) (hm : Even m)
    (x : A) :
    (G.d + G.bracket φ) ((G.d + G.bracket φ) x) =
      G.bracket (G.d φ + ⅟(2 : R) • G.bracket φ φ) x := by
  have h := congrArg (⅟(2 : R) • ·) (G.two_smul_deformed_sq hφ hm x)
  simp only [smul_smul, invOf_mul_self, one_smul] at h
  rw [h, ← LinearMap.smul_apply, ← map_smul, smul_add, smul_smul, invOf_mul_self, one_smul]

/-- **The master equation and the deformed operator.** When `2` is invertible and `φ` is homogeneous
of even degree `m`, the odd operator `d + [φ, -]` squares to zero if and only if the operator
`[dφ + ½ [φ, φ], -]` vanishes; for instance when `dφ + ½ [φ, φ] = 0`. For `m = 2` it is then a
differential of degree `+1`. -/
theorem deformed_sq_eq_zero_iff [Invertible (2 : R)] {m : ℤ} {φ : A} (hφ : φ ∈ 𝒜 m)
    (hm : Even m) :
    (∀ x, (G.d + G.bracket φ) ((G.d + G.bracket φ) x) = 0) ↔
      ∀ x, G.bracket (G.d φ + ⅟(2 : R) • G.bracket φ φ) x = 0 := by
  simp only [G.deformed_sq hφ hm]

end DGBVAlgebra

end MathlibExt
