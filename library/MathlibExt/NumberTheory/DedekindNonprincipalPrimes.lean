/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Nonprincipal prime ideals in a Dedekind domain

## References

* P. L. Clark, [*8430 Handout 2*](https://web.archive.org/web/20220808120649id_/http://alpha.math.uga.edu/~pete/8430notes2.pdf),
  Theorem 15, pp. 8–9.
-/

namespace MetaMathlibExt
open Ideal
open scoped nonZeroDivisors

private lemma principal_of_factors {R : Type*} [CommRing R] [IsDedekindDomain R] (I : Ideal R)
    (h : ∀ P : Ideal R, Prime P → P ∣ I → P.IsPrincipal) : I.IsPrincipal := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact bot_isPrincipal
  | h₂ I hu => rw [Ideal.isUnit_iff.mp hu]; infer_instance
  | h₃ I p _ hp ih =>
    obtain ⟨a,ha⟩ := h p hp (dvd_mul_right ..)
    obtain ⟨b,hb⟩ := ih (fun q hq hd ↦ h q hq (hd.trans (dvd_mul_left ..)))
    exact ⟨a*b,by rw [ha,hb]; exact Ideal.span_singleton_mul_span_singleton ..⟩

/-- **A Dedekind domain with finitely many nonprincipal primes is a PID.**
For a Dedekind domain $R$, the set of its nonprincipal prime ideals is finite exactly when
it is empty, and it is empty exactly when every ideal of $R$ is principal.

Source: P. L. Clark, [*8430 Handout 2*](https://web.archive.org/web/20220808120649id_/http://alpha.math.uga.edu/~pete/8430notes2.pdf),
Theorem 15, pp. 8–9 (Claborn–Clark), states these three equivalent conditions. -/
public theorem dedekind_finite_nonprincipal_primes_iff_pid (R : Type*) [CommRing R]
    [IsDedekindDomain R] :
    let S := {P : Ideal R | P.IsPrime ∧ ¬P.IsPrincipal}
    (S.Finite ↔ S=∅) ∧ (S=∅ ↔ IsPrincipalIdealRing R) := by
  classical
  let S := {P : Ideal R | P.IsPrime ∧ ¬P.IsPrincipal}
  have empty (h : IsPrincipalIdealRing R) : S=∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun P hp ↦ hp.2 (h.principal P))
  have pid (hf : S.Finite) : IsPrincipalIdealRing R := by
    let A := hf.toFinset.prod id
    have hA : A≠⊥ := Finset.prod_ne_zero_iff.mpr (fun P hp hz ↦
      (hf.mem_toFinset.mp hp).2 ((show P=⊥ from hz) ▸ bot_isPrincipal))
    constructor; intro I; by_cases hI : I=⊥; · exact hI ▸ bot_isPrincipal
    let i : (Ideal R)⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hI⟩
    obtain ⟨J,he,hc⟩ := ClassGroup.exists_mk0_eq_and_isCoprime (ClassGroup.mk0 i) hA
    have hJ : J.val.IsPrincipal := by
      apply principal_of_factors; intro P hp hd; by_contra hnp
      have hP := Ideal.isPrime_of_prime hp
      have mem : P ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨hP,hnp⟩
      have hA' : P ∣ A := Finset.dvd_prod_of_mem id mem
      apply hP.ne_top; apply top_unique; rw [← Ideal.isCoprime_iff_sup_eq.mp hc]
      exact sup_le (Ideal.dvd_iff_le.mp hd) (Ideal.dvd_iff_le.mp hA')
    apply (ClassGroup.mk0_eq_one_iff i.property).mp
    rw [← show ClassGroup.mk0 J=ClassGroup.mk0 i from he]
    exact (ClassGroup.mk0_eq_one_iff J.property).mpr hJ
  have fin (h : S=∅) : S.Finite := h ▸ Set.finite_empty
  exact ⟨⟨fun h ↦ empty (pid h),fin⟩,⟨fun h ↦ pid (fin h),empty⟩⟩

end MetaMathlibExt
