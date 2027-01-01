/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Words of a Lie action by nilpotent operators

Over a field of characteristic zero, when every element of a Lie algebra acts with `n`-th power
zero, a word of `n` or more elements applied to a vector is a linear combination of shorter words
applied to it, and the elements fixing a vector act on the vectors `⁅y, v⁆` with `(n - 1)`-th
power zero.
-/

@[expose] public section

namespace LieAlgebra.BoundedEngel

variable {K L : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

attribute [local instance 100] LieRing.ofAssociativeRing

section Curves

/-- A vector polynomial on a line, with the constant and linear coefficients specified. -/
private inductive Curve (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] :
    (K → L) → L → L → Prop where
  | mono (n : ℕ) (a : L) : Curve K L (fun t => t ^ n • a)
      (if n = 0 then a else 0) (if n = 1 then a else 0)
  | add {f g : K → L} {a b c d : L} : Curve K L f a b → Curve K L g c d →
      Curve K L (fun t => f t + g t) (a + c) (b + d)

variable {f g : K → L} {a b c d : L}

omit [CharZero K] in
private theorem Curve.const (a : L) : Curve K L (fun _ => a) a 0 := by
  simpa using Curve.mono (K := K) 0 a

omit [CharZero K] in
private theorem Curve.line (a b : L) : Curve K L (fun t => a + t • b) a b := by
  simpa using (Curve.const a).add (Curve.mono (K := K) 1 b)

omit [CharZero K] in
private theorem Curve.dual (h : Curve K L f a b) (φ : Module.Dual K L) :
    ∃ p : Polynomial K, (∀ t, p.eval t = φ (f t)) ∧ p.coeff 1 = φ b := by
  induction h with
  | mono n a =>
    refine ⟨Polynomial.C (φ a) * Polynomial.X ^ n, ?_, ?_⟩
    · intro t
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        map_smul, smul_eq_mul, mul_comm]
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> simp_all
  | add _ _ h₁ h₂ =>
    obtain ⟨p, hp, hp'⟩ := h₁
    obtain ⟨q, hq, hq'⟩ := h₂
    exact ⟨p + q, fun t => by simp [hp, hq], by simp [hp', hq']⟩

private theorem Curve.unique (h : Curve K L f a b) (h' : Curve K L f c d) : b = d := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  obtain ⟨p, hp, hp'⟩ := h.dual φ
  obtain ⟨q, hq, hq'⟩ := h'.dual φ
  have he : p = q := Polynomial.funext fun t => (hp t).trans (hq t).symm
  rw [map_sub, ← hp', ← hq', he, sub_self]

end Curves

section FixedVectors

open LieModule

variable {M : Type} [AddCommGroup M] [Module K M]

omit [CharZero K] in
private theorem Curve.mul {f g : K → Module.End K M} {a b c d : Module.End K M}
    (h : Curve K _ f a b) (h' : Curve K _ g c d) :
    Curve K _ (fun t => f t * g t) (a * c) (b * c + a * d) := by
  induction h with
  | add _ _ h₁ h₂ => simpa only [add_mul, add_add_add_comm] using h₁.add h₂
  | mono n a =>
    induction h' with
    | add _ _ h₁ h₂ => simpa only [mul_add, add_add_add_comm] using h₁.add h₂
    | mono m c =>
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
      convert Curve.mono (K := K) (m + n) (a * c) using 1 <;>
        split_ifs <;> first | omega | simp_all only [zero_mul, mul_zero, zero_add, add_zero]

private theorem tangent_power (X Y : Module.End K M) (v : M) (d : ℕ) (hx : X v = 0)
    (h : ∀ t : K, (X + t • Y) ^ (d + 1) = 0) : (X ^ d) (Y v) = 0 := by
  have pow_curve (k : ℕ) : ∃ b, Curve K _ (fun t => (X + t • Y) ^ k) (X ^ k) b := by
    induction k with
    | zero => exact ⟨0, by simp only [pow_zero]; exact Curve.const 1⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      exact ⟨_, by simpa only [pow_succ] using hb.mul (Curve.line X Y)⟩
  obtain ⟨b, hb⟩ := pow_curve d
  have hc : Curve K _ (fun t => (X + t • Y) ^ d * (X + t • Y)) 0 0 := by
    simp_rw [← pow_succ, h]
    exact Curve.const 0
  have he := congrArg (fun T : Module.End K M => T v) ((hb.mul (Curve.line X Y)).unique hc)
  simpa only [LinearMap.add_apply, mul_apply_eq_comp, hx, map_zero, zero_add,
    LinearMap.zero_apply] using he

/- Test the linear coefficient of a power against a functional vanishing on shorter words.
Each interchange of two letters costs just one commutator, hence one less letter. -/
omit [CharZero K] in
private theorem pbw_derivative (ρ : L →ₗ⁅K⁆ Module.End K M) (x y : L) (k : ℕ)
    (A : Module.Dual K (Module.End K M))
    (hs : ∀ zs : List L, zs.length < k + 1 → A (zs.map ρ).prod = 0) :
    ∃ b, Curve K _ (fun t : K => (ρ x + t • ρ y) ^ (k + 1)) (ρ x ^ (k + 1)) b ∧
      A b = (k + 1) • A (ρ y * ρ x ^ k) := by
  induction k generalizing A with
  | zero => exact ⟨ρ y, by simpa using Curve.line (ρ x) (ρ y), by simp⟩
  | succ k ih =>
    obtain ⟨b, hb, he⟩ := ih (A ∘ₗ LinearMap.mulLeft K (ρ x)) (fun zs hz => by
      simpa only [List.map_cons, List.prod_cons, LinearMap.comp_apply, LinearMap.mulLeft_apply]
        using hs (x :: zs) (Nat.succ_lt_succ hz))
    refine ⟨ρ y * ρ x ^ (k + 1) + ρ x * b, ?_, ?_⟩
    · simpa only [pow_succ' _ (k + 1)] using (Curve.line (ρ x) (ρ y)).mul hb
    · have hswap : A (ρ ⁅x, y⁆ * ρ x ^ k) = 0 := by
        simpa only [List.map_cons, List.prod_cons, List.map_replicate, List.prod_replicate]
          using hs (⁅x, y⁆ :: List.replicate k x) (by simp)
      rw [LieHom.map_lie, Ring.lie_def, sub_mul, map_sub, sub_eq_zero, mul_assoc, mul_assoc,
        ← pow_succ'] at hswap
      change A (ρ x * b) = (k + 1) • A (ρ x * (ρ y * ρ x ^ k)) at he
      rw [map_add, he, hswap, add_comm, ← succ_nsmul]

private theorem pbw_word (ρ : L →ₗ⁅K⁆ Module.End K M) (xs : List L)
    (A : Module.Dual K (Module.End K M))
    (hs : ∀ zs : List L, zs.length < xs.length → A (zs.map ρ).prod = 0)
    (hp : ∀ x : L, A (ρ x ^ xs.length) = 0) : A (xs.map ρ).prod = 0 := by
  induction xs generalizing A with
  | nil => simpa using hp 0
  | cons y xs ih =>
    refine ih (A ∘ₗ LinearMap.mulLeft K (ρ y)) ?_ ?_
    · intro zs hz
      simpa only [List.map_cons, List.prod_cons, LinearMap.comp_apply, LinearMap.mulLeft_apply]
        using hs (y :: zs) (Nat.succ_lt_succ hz)
    · intro x
      obtain ⟨b, hb, he⟩ := pbw_derivative ρ x y xs.length A hs
      obtain ⟨p, hp', hc⟩ := hb.dual A
      have hz : p = 0 := by
        apply Polynomial.funext
        intro t
        rw [hp', Polynomial.eval_zero]
        simpa only [List.length_cons, map_add, map_smul] using hp (x + t • y)
      rw [hz, Polynomial.coeff_zero, he, nsmul_eq_mul] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero xs.length)

variable [LieRingModule L M] [LieModule K L M]

/-- If all `n`-th powers act as zero, a word of length `≥ n` on `v` is spanned by shorter ones. -/
theorem pbw_collapse (n : ℕ) (h : ∀ (x : L) (v : M), (toEnd K L M x ^ n) v = 0)
    (v : M) (xs : List L) (hk : n ≤ xs.length) :
    (xs.map (toEnd K L M)).prod v ∈ Submodule.span K {w | ∃ ys : List L,
      ys.length < xs.length ∧ (ys.map (toEnd K L M)).prod v = w} := by
  let J := Submodule.span K {w | ∃ ys : List L,
    ys.length < xs.length ∧ (ys.map (toEnd K L M)).prod v = w}
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  let A : Module.Dual K (Module.End K M) := (φ ∘ₗ J.mkQ) ∘ₗ LinearMap.applyₗ v
  refine pbw_word (toEnd K L M) xs A ?_ ?_
  · intro zs hz
    have hm : (zs.map (toEnd K L M)).prod v ∈ J := Submodule.subset_span ⟨zs, hz, rfl⟩
    change φ (J.mkQ ((zs.map (toEnd K L M)).prod v)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero J).mpr hm, map_zero]
  · intro x
    change φ (J.mkQ ((toEnd K L M x ^ xs.length) v)) = 0
    rw [Module.End.pow_map_zero_of_le hk (h x v), map_zero, map_zero]

/-- The Lie subalgebra of the elements of `L` that kill the vector `v`. -/
def stabilizer (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] {M : Type}
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (v : M) :
    LieSubalgebra K L where
  carrier := {x | ⁅x, v⁆ = 0}
  zero_mem' := zero_lie v
  add_mem' := fun {x y} (hx : ⁅x, v⁆ = 0) (hy : ⁅y, v⁆ = 0) => by
    change ⁅x + y, v⁆ = 0
    rw [add_lie, hx, hy, add_zero]
  smul_mem' := fun t {x} (hx : ⁅x, v⁆ = 0) => by
    change ⁅t • x, v⁆ = 0
    rw [smul_lie, hx, smul_zero]
  lie_mem' := fun {x y} (hx : ⁅x, v⁆ = 0) (hy : ⁅y, v⁆ = 0) => by
    change ⁅⁅x, y⁆, v⁆ = 0
    rw [lie_lie, hx, hy, lie_zero, lie_zero, sub_self]

/-- The vectors `⁅y, v⁆` for `y : L`, as a module over the stabilizer of `v`. -/
def tangent (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] {M : Type}
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (v : M) :
    LieSubmodule K (stabilizer K L v) M where
  carrier := {w | ∃ y : L, ⁅y, v⁆ = w}
  zero_mem' := ⟨0, zero_lie v⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, add_lie x y v⟩
  smul_mem' := by
    rintro t _ ⟨x, rfl⟩
    exact ⟨t • x, smul_lie t x v⟩
  lie_mem := by
    rintro x _ ⟨y, rfl⟩
    refine ⟨⁅x.val, y⁆, ?_⟩
    rw [lie_lie, show ⁅x.val, v⁆ = 0 from x.2, lie_zero, sub_zero]
    rfl

/-- If all `(d + 1)`-th powers act as zero, the stabilizer's `d`-th powers kill `tangent`. -/
theorem tangent_bound (d : ℕ) (h : ∀ (x : L) (v : M), (toEnd K L M x ^ (d + 1)) v = 0)
    (v : M) (x : stabilizer K L v) (w : tangent K L v) :
    (toEnd K (stabilizer K L v) (tangent K L v) x ^ d) w = 0 := by
  have hcoe (j : ℕ) : ((toEnd K (stabilizer K L v) (tangent K L v) x ^ j) w).val =
      (toEnd K L M x.val ^ j) w.val := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [pow_succ', mul_apply_eq_comp, toEnd_apply_apply, LieSubmodule.coe_bracket,
        LieSubalgebra.coe_bracket_of_module, ih]
  apply Subtype.ext
  obtain ⟨y, hy⟩ := w.property
  rw [hcoe, ← hy]
  apply tangent_power (toEnd K L M x.val) (toEnd K L M y) v d x.2
  intro t
  rw [← map_smul, ← map_add]
  exact LinearMap.ext (h _)


end FixedVectors

end LieAlgebra.BoundedEngel
