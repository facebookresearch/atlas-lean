/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# Annihilators in a quotient by a power of a uniformizer

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 3, pp. 46–47.
-/

namespace IsDiscreteValuationRing
open Ideal Submodule LinearMap

/-- **Annihilators and the last nonzero layer of a cyclic quotient of a DVR.**
Let $A$ be a discrete valuation ring with maximal ideal $\mathfrak m$, let $\pi$ be a uniformizer
(an irreducible element of $A$) and let $m \in \mathbb{N}$; write $Q = A/(\pi^{m+1})$. For every
unit $u$ of $A$ and every $n \in \mathbb{N}$ with $0 \le n \le m$, the annihilator of the class of
$u\pi^n$ in $Q$ is the ideal $(\pi^{m+1-n})$. Moreover there is an $A$-linear isomorphism from
the residue field $A/\mathfrak m$ onto the kernel of multiplication by $\pi$ on $Q$ that sends
the class of $x$ to the class of $x\pi^m$.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, worked calculation following Example 3.1, pp. 46–47. The linear equivalence of the last
layer with the residue field is derived here from the annihilator calculation. -/
public theorem dvr_cyclic_quotient_annihilator_and_socle {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (π : A) (hp : Irreducible π) (m : ℕ) :
    let I := Ideal.span {π^(m+1)}
    let Q := A ⧸ I
    let S := ker (π • (LinearMap.id : Q →ₗ[A] Q))
    (∀ (u : Aˣ) (n : ℕ), n≤m →
      (Submodule.span A ({Ideal.Quotient.mk I ((u:A)*π^n)} : Set Q)).annihilator=
        Ideal.span {π^(m+1-n)}) ∧
      ∃ e : (A ⧸ IsLocalRing.maximalIdeal A) ≃ₗ[A] S, ∀ x : A,
        (e (Ideal.Quotient.mk _ x)).val=Ideal.Quotient.mk I (x*π^m) := by
  intro I Q S
  rw [hp.maximalIdeal_eq]
  have kill (x r : A) : r • Ideal.Quotient.mk I x=0 ↔ π^(m+1) ∣ r*x := by
    change Ideal.Quotient.mk I (r*x)=0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have cancel (x : A) {n : ℕ} (hn : n≤m+1) : π^(m+1)∣x*π^n ↔ π^(m+1-n)∣x := by
    conv_lhs => lhs; rw [show m+1=(m+1-n)+n by omega,pow_add]
    exact mul_dvd_mul_iff_right (pow_ne_zero _ hp.ne_zero)
  constructor
  · intro u n hn; ext r
    rw [mem_annihilator_span_singleton,kill,←mul_assoc,cancel _ (by omega),Ideal.mem_span_singleton]
    exact u.isUnit.dvd_mul_right
  · let f : A →ₗ[A] Q := (I.mkQ).comp (LinearMap.mulRight A (π^m))
    have k : ker f=Ideal.span {π} := by
      ext x; change Ideal.Quotient.mk I (x*π^m)=0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,Ideal.mem_span_singleton,
        cancel _ (by omega)]; simp
    have range : LinearMap.range f=S := by
      ext w; obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective w
      constructor
      · rintro ⟨v,h⟩; rw [←h]; change π • Ideal.Quotient.mk I (v*π^m)=0
        apply (kill _ _).mpr; exact ⟨v,by ring⟩
      · intro h; change π • Ideal.Quotient.mk I x=0 at h; rw [kill,mul_comm] at h
        have d := (cancel x (n := 1) (by omega)).mp (by simpa using h)
        obtain ⟨v,e⟩ := (show π^m∣x by simpa using d)
        refine ⟨v,?_⟩; change Ideal.Quotient.mk I (v*π^m)=_; rw [mul_comm,←e]
    let e := (Submodule.quotEquivOfEq _ _ k.symm).trans
      (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ range))
    exact ⟨e,fun x => rfl⟩

end IsDiscreteValuationRing
