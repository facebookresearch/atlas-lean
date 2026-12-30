/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Definitions for the perfectoid route to the direct summand theorem

Compatible systems of `p`-power roots, integral perfectoid rings with such a system for `p`,
reduction modulo powers of `p`, and flatness and faithfulness modulo powers of an ideal or of an
element.

Source: cf. B. Bhatt, *On the direct summand conjecture and its derived variant*
(arXiv:1608.08882v2, 2017, §1.4).
-/

open scoped TensorProduct

namespace DirectSummandAux.Internal

universe u

/-- A compatible system of `p`-power roots of `x`: `a 0 = x` and `a (i + 1) ^ p = a i`. -/
public structure Roots {A : Type*} [CommRing A] (p : ℕ) (x : A) (a : ℕ → A) : Prop where
  zero : a 0 = x
  succ : ∀ i, a (i + 1) ^ p = a i

/- `Perfectoid` omits the condition `A = A_*` of Bhatt's definition (arXiv:1608.08882v2, §1.4): that
an element `x` of `A[1/p]` lies in `A` as soon as every `a k * x` does. -/
/-- An integral perfectoid ring with a chosen compatible system `a` of `p`-power roots of `p`. -/
public structure Perfectoid {A : Type*} [CommRing A] (p : ℕ) (a : ℕ → A) : Prop where
  roots : Roots p (p : A) a
  regular : IsRegular (p : A)
  complete : IsAdicComplete (Ideal.span {(p : A)}) A
  surj : ∀ x : A, ∃ y : A, (p : A) ∣ x - y ^ p
  ker : ∀ x : A, (p : A) ∣ x ^ p → a 1 ∣ x

/-- The `k`-th root in a compatible system has `p ^ k`-th power `x`. -/
public theorem roots_pow {A : Type*} [CommRing A] {p : ℕ} {x : A} {a : ℕ → A} (h : Roots p x a)
    (k : ℕ) : a k ^ (p ^ k) = x :=
  (Perfection.coeffMonoidHom_pow_p_pow_self (M := A) (p := p) ⟨a, h.succ⟩ k).trans h.zero

/-- The quotient by `p ^ m`. -/
public abbrev modP (A : Type*) [CommRing A] (p m : ℕ) := A ⧸ Ideal.span {((p : A) ^ m)}

/-- Reduction modulo `p ^ m`. -/
public abbrev red {A : Type*} [CommRing A] (p m : ℕ) :=
  Ideal.Quotient.mk (Ideal.span {((p : A) ^ m)})

/-- The two conditions on Frobenius modulo `p` pass to the `p`-adic completion. -/
public theorem completion_surj_ker {B : Type*} [CommRing B] (p : ℕ) (π : B) (hπ : π ∣ (p : B))
    (hs : ∀ x : B, ∃ y : B, (p : B) ∣ x - y ^ p)
    (hk : ∀ x : B, (p : B) ∣ x ^ p → π ∣ x) :
    let P := AdicCompletion (Ideal.span {(p : B)}) B
    IsAdicComplete (Ideal.span {(p : P)}) P ∧
    (∀ x : P, ∃ y : P, (p : P) ∣ x - y ^ p) ∧
    ∀ x : P, (p : P) ∣ x ^ p → algebraMap B P π ∣ x := by
  let I := Ideal.span {(p : B)}
  let P := AdicCompletion I B
  let f := algebraMap B P
  let e := (AdicCompletion.evalOneₐ I).toRingHom
  have fg : I.FG := Submodule.fg_span_singleton _
  have hmap : I.map f = Ideal.span {(p : P)} := by
    change (Ideal.span {(p : B)}).map f = _
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hdvd (z : P) : (p : P) ∣ z ↔ e z = 0 := by
    rw [← Ideal.mem_span_singleton, ← hmap, ← AdicCompletion.ker_evalOneₐ_eq_map I fg,
      RingHom.mem_ker]
  have approx (x : P) : ∃ b : B, Ideal.Quotient.mk I b = e x ∧ (p : P) ∣ x - f b := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e x)
    refine ⟨b, hb, (hdvd _).mpr ?_⟩
    rw [map_sub, sub_eq_zero]
    exact hb.symm.trans ((AdicCompletion.evalOneₐ I).commutes b).symm
  refine ⟨?_, fun x => ?_, fun x hx => ?_⟩
  · rw [← hmap]
    exact AdicCompletion.isAdicComplete_self I fg
  · obtain ⟨b, _, hb⟩ := approx x
    obtain ⟨y, hy⟩ := hs b
    have h : (p : P) ∣ f b - (f y) ^ p := by simpa using map_dvd f hy
    exact ⟨f y, by simpa using dvd_add hb h⟩
  · obtain ⟨b, he, hb⟩ := approx x
    have h0 : (p : B) ∣ b ^ p := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_pow, he, ← map_pow]
      exact (hdvd _).mp hx
    have hd : f π ∣ (p : P) := by simpa only [map_natCast] using map_dvd f hπ
    exact (dvd_iff_dvd_of_dvd_sub (hd.trans hb)).mpr (map_dvd f (hk b h0))

/-- Tensoring with `M` keeps injections between modules killed by a power of `J` injective. -/
@[expose] public def FlatModIdeal (R : Type u) [CommRing R] (J : Ideal R) (M : Type u)
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ (n : ℕ) (N₁ N₂ : Type u) [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (i : N₁ →ₗ[R] N₂), Function.Injective i → (∀ r ∈ J ^ n, ∀ y : N₂, r • y = 0) →
      Function.Injective (i.lTensor M)

/-- Tensoring with `M` kills no nonzero module that is killed by a power of `J`. -/
@[expose] public def FaithfulModIdeal (R : Type u) [CommRing R] (J : Ideal R) (M : Type u)
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module R N], (∀ r ∈ J ^ n, ∀ y : N, r • y = 0) →
    Subsingleton (M ⊗[R] N) → Subsingleton N

/-- Tensoring with `M` keeps injections between modules killed by a power of `x` injective. -/
@[expose] public def FlatModPow (R : Type u) [CommRing R] (x : R) (M : Type u) [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ (n : ℕ) (N₁ N₂ : Type u) [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (i : N₁ →ₗ[R] N₂), Function.Injective i → (∀ y : N₂, x ^ n • y = 0) →
      Function.Injective (i.lTensor M)

/-- Tensoring with `M` kills no nonzero module that is killed by a power of `x`. -/
@[expose] public def FaithfulModPow (R : Type u) [CommRing R] (x : R) (M : Type u) [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module R N], (∀ y : N, x ^ n • y = 0) →
    Subsingleton (M ⊗[R] N) → Subsingleton N

end DirectSummandAux.Internal
