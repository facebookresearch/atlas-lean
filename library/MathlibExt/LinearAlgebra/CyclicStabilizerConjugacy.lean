/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Conjugacy of cyclic operators in a subspace stabilizer

For a cyclic operator on a finite-dimensional space, an invariant subspace is the kernel
of its restricted minimal polynomial evaluated on the whole space. Thus an invertible
ambient intertwiner must carry one invariant subspace to another whenever the restricted
minimal polynomials agree.
-/

namespace Module.End.CyclicStabilizer

open Polynomial LinearMap Submodule

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private noncomputable def ev (a : End K V) (v : V) : K[X] →ₗ[K] V :=
  (LinearMap.applyₗ (R := K) v).comp (aeval a).toLinearMap

private theorem ev_mul (a : End K V) (v : V) (p q : K[X]) :
    ev a v (p * q) = aeval a p (ev a v q) := by
  change aeval a (p * q) v = _
  rw [map_mul]; rfl

private theorem ev_zero (a : End K V) (v : V) (hv : Function.Surjective (ev a v)) (p : K[X]) :
    ev a v p = 0 ↔ minpoly K a ∣ p := by
  rw [minpoly.dvd_iff]
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨t, rfl⟩ := hv x
    rw [← ev_mul, mul_comm p t, ev_mul, h, map_zero]; rfl
  · intro h
    exact DFunLike.congr_fun h v

/-- Equal annihilators identify the two polynomial models, matching the cyclic generators. -/
private theorem ambient_iso (a b : End K V) (v w : V) (hv : Function.Surjective (ev a v))
    (hw : Function.Surjective (ev b w)) (h : minpoly K a = minpoly K b) :
    ∃ e : V ≃ₗ[K] V, Function.Semiconj e a b := by
  have hk : (ev a v).ker = (ev b w).ker := by
    ext p; change ev a v p = 0 ↔ ev b w p = 0
    rw [ev_zero a v hv, ev_zero b w hw, h]
  let e := (((ev a v).quotKerEquivOfSurjective hv).symm.trans
    (Submodule.quotEquivOfEq _ _ hk)).trans ((ev b w).quotKerEquivOfSurjective hw)
  have he (p : K[X]) : e (ev a v p) = ev b w p := by
    simp only [e, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  refine ⟨e, ?_⟩
  intro x
  obtain ⟨p, rfl⟩ := hv x
  have step (t : End K V) (z : V) : ev t z (X * p) = t (ev t z p) := by rw [ev_mul, aeval_X]
  rw [← step, he, he, step]

private theorem transport (f : V →ₗ[K] W) {a : End K V} {b : End K W}
    (hf : Function.Semiconj f a b) (p : K[X]) (x : V) : f (aeval a p x) = aeval b p (f x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, map_smul,
      pow_apply_eq_iterate]
    exact congrArg (c • ·) (hf.iterate_right n x)

private noncomputable def preimageIdeal (a : End K V) (v : V) (U : Submodule K V)
    (hU : U ≤ U.comap a) : Ideal K[X] where
  __ := (U.comap (ev a v)).toAddSubmonoid
  smul_mem' p q hq := by
    change ev a v q ∈ U at hq
    change ev a v (p * q) ∈ U
    rw [ev_mul]; exact aeval_apply_smul_mem_of_le_comap hq p a hU

/-- The restricted minimal polynomial cuts out the subspace, not merely a space containing it. -/
private theorem restricted_kernel [FiniteDimensional K V] (a : End K V) (v : V)
    (hv : Function.Surjective (ev a v)) (U : Submodule K V) (hU : U ≤ U.comap a) :
    ∀ x, x ∈ U ↔ aeval a (minpoly K (a.restrict hU)) x = 0 := by
  let I := preimageIdeal a v U hU
  let g := Submodule.IsPrincipal.generator I
  have mem (p : K[X]) : ev a v p ∈ U ↔ g ∣ p := Submodule.IsPrincipal.mem_iff_generator_dvd I
  have hg : g ∣ minpoly K a := (mem _).mp (by
    rw [(ev_zero a v hv _).mpr dvd_rfl]; exact U.zero_mem)
  obtain ⟨d, hd⟩ := hg
  have hdn : d ≠ 0 := fun hz => minpoly.ne_zero_of_finite K a (by simpa [hz] using hd)
  let t := a.restrict hU
  have res (p : K[X]) (u : U) : U.subtype (aeval t p u) = aeval a p u.val :=
    transport U.subtype (a := t) (b := a) (fun _ => rfl) p u
  have hmd : minpoly K t ∣ d := by
    apply minpoly.dvd
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change U.subtype (aeval t d u) = 0
    rw [res]
    obtain ⟨p, hp⟩ := hv u.val
    obtain ⟨q, hq⟩ := (mem p).mp (hp ▸ u.prop)
    rw [← hp, ← ev_mul, ev_zero a v hv, hd, hq]
    exact ⟨q, by ring⟩
  intro x
  constructor
  · intro hx
    have eqn := res (minpoly K t) ⟨x,hx⟩
    rw [minpoly.aeval, LinearMap.zero_apply, map_zero] at eqn
    exact eqn.symm
  · intro hx
    obtain ⟨p, rfl⟩ := hv x
    obtain ⟨e, he⟩ := hmd
    have hz : ev a v (d * p) = 0 := by
      rw [he, mul_comm (minpoly K t) e, mul_assoc, ev_mul, ev_mul, hx, map_zero]
    have hdiv := (ev_zero a v hv _).mp hz
    rw [hd, mul_comm g d, mul_dvd_mul_iff_left hdn] at hdiv
    exact (mem p).mpr hdiv

private theorem same_minpoly (e : V ≃ₗ[K] W) {a : End K V} {b : End K W}
    (he : Function.Semiconj e a b) : minpoly K a = minpoly K b := by
  have h : e.conjAlgEquiv K a = b := LinearMap.ext fun y => by
    change e (a (e.symm y)) = b y
    rw [he (e.symm y), e.apply_symm_apply]
  rw [← h, minpoly.algEquiv_eq]

end Module.End.CyclicStabilizer

namespace Module.End

open Polynomial CyclicStabilizer

/-- **Conjugacy of cyclic operators preserving a fixed subspace.** Let $A,B$ be cyclic operators
on a finite-dimensional vector space $V$, both preserving $U$. There exists a conjugacy from
$A$ to $B$ carrying $U$ onto itself if and only if the minimal polynomials agree on $V$ and the
minimal polynomials of the restrictions agree on $U$. Preservation is setwise, not pointwise;
neither operator is required to be invertible.

Source: S. Brown, C. E. Praeger and M. Giudici, *Proportions of Cyclic Matrices in Maximal
Reducible Matrix Groups and Algebras*, 2011 preprint,
[arXiv:1105.4078v1](https://arxiv.org/pdf/1105.4078v1#page=8), §2.2, Lemma 2.9, pp. 8–9.
They state the stabilizer-conjugacy criterion over a finite field for a proper invariant
subspace. The arbitrary-field statement, including the whole subspace, is proved here. -/
public theorem exists_conjugacy_stabilizing_iff_minpoly {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (A B : Module.End K V) (U : Submodule K V)
    (hUA : U ≤ U.comap A) (hUB : U ≤ U.comap B)
    (hA : ∃ v : V, Function.Surjective (fun p : K[X] => aeval A p v))
    (hB : ∃ w : V, Function.Surjective (fun p : K[X] => aeval B p w)) :
    (∃ e : V ≃ₗ[K] V, U.map e.toLinearMap = U ∧ e.conj A = B) ↔
      minpoly K A = minpoly K B ∧ minpoly K (A.restrict hUA) = minpoly K (B.restrict hUB) := by
  constructor
  · rintro ⟨e, hU, he⟩
    have h : Function.Semiconj e A B := fun x => by
      rw [← he, LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    have hr : Function.Semiconj (e.ofSubmodules U U hU) (A.restrict hUA) (B.restrict hUB) :=
      fun z => Subtype.ext (h z.val)
    exact ⟨same_minpoly e h, same_minpoly _ hr⟩
  · rintro ⟨hp, hR⟩
    obtain ⟨v,hv⟩ := hA
    obtain ⟨w,hw⟩ := hB
    obtain ⟨e,he⟩ := ambient_iso A B v w hv hw hp
    have mem (x : V) : e x ∈ U ↔ x ∈ U := by
      let p := minpoly K (B.restrict hUB)
      have ht : e (aeval A p x) = aeval B p (e x) := transport e.toLinearMap he p x
      rw [restricted_kernel B w hw U hUB, restricted_kernel A v hv U hUA, hR]
      change aeval B p (e x) = 0 ↔ aeval A p x = 0
      rw [← ht]; exact e.map_eq_zero_iff
    refine ⟨e, ?_, LinearMap.ext (fun x => ?_)⟩
    · ext x
      rw [Submodule.mem_map_equiv, ← mem (e.symm x), e.apply_symm_apply]
    · rw [LinearEquiv.conj_apply_apply, he (e.symm x), e.apply_symm_apply]

end Module.End
