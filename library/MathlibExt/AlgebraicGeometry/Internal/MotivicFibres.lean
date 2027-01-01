/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicMonic

/-!
# Places on a monic fifth-root chart

Over a point where the reduced binomial is irreducible the parameter gives a prime element.
At a simple zero, the root generates the maximal ideal after localisation.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

namespace MonicModel

open Elliptic Polynomial WithZero

variable {B K : Type} [Field B] [Field K] [Algebra B K] {P : B[X]}

private theorem residue_param (c : B) (I : Ideal (RingOf P)) (hI : inc P (X - C c) ∈ I)
    (f : B[X]) : Ideal.Quotient.mk I (inc P f) = Ideal.Quotient.mk I (inc P (C (f.eval c))) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact I.mem_of_dvd (map_dvd (inc P) X_sub_C_dvd_sub_C_eval) hI

private theorem prime_fibre (c : B) (h : ∀ b, b ^ 5 ≠ P.eval c) :
    (Ideal.span {inc P (X - C c)}).IsPrime := by
  let I := Ideal.span ({inc P (X - C c)} : Set (RingOf P))
  let π := Ideal.Quotient.mk I
  let F := X ^ 5 - C (P.eval c)
  have hf : Fact (Irreducible F) := ⟨irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 5) h⟩
  let i := AdjoinRoot.of F
  let j := i.comp (evalRingHom c)
  have he : (equation P).eval₂ j (AdjoinRoot.root F) = 0 := by
    rw [equation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    have hh : AdjoinRoot.mk F (X ^ 5 - C (P.eval c)) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, sub_eq_zero] at hh
    exact hh
  let f := AdjoinRoot.lift j (AdjoinRoot.root F) he
  have hI : inc P (X - C c) ∈ I := Ideal.subset_span (by simp)
  let l := (π.comp (inc P)).comp C
  have hl : F.eval₂ l (π (gen P)) = 0 := by
    rw [show F = X ^ 5 - C (P.eval c) from rfl, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
      sub_eq_zero, ← map_pow, gen_power]
    exact residue_param c I hI P
  let g := AdjoinRoot.lift l (π (gen P)) hl
  have hgf : g.comp f = π := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro a
      change g (f (inc P a)) = π (inc P a)
      rw [show f (inc P a) = i (a.eval c) from AdjoinRoot.lift_of he,
        show g (i (a.eval c)) = l (a.eval c) from AdjoinRoot.lift_of hl]
      exact (residue_param c I hI a).symm
    · exact (congrArg g (AdjoinRoot.lift_root he)).trans (AdjoinRoot.lift_root hl)
  have hker : I = RingHom.ker f := by
    refine le_antisymm ?_ (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    · rw [show I = Ideal.span {inc P (X - C c)} from rfl, Ideal.span_singleton_le_iff_mem]
      change f (inc P (X - C c)) = 0
      rw [show f (inc P (X - C c)) = i (eval c (X - C c)) from AdjoinRoot.lift_of he,
        eval_sub, eval_X, eval_C, sub_self, map_zero]
    · change π x = 0
      rw [← hgf, RingHom.comp_apply, show f x = 0 from hx, map_zero]
  change I.IsPrime
  rw [hker]
  exact RingHom.ker_isPrime _

private theorem kernel_zero (h : P.eval 0 = 0) :
    ∃ f : RingOf P →+* B, (∀ a, f (inc P a) = a.eval 0) ∧ f (gen P) = 0 ∧
      RingHom.ker f ≤ Ideal.span {gen P, inc P X} := by
  have he : (equation P).eval₂ (evalRingHom 0) (0 : B) = 0 := by
    simp [equation, h]
  let f := AdjoinRoot.lift (evalRingHom 0) (0 : B) he
  have hf (a : B[X]) : f (inc P a) = a.eval 0 := AdjoinRoot.lift_of he
  have hg : f (gen P) = 0 := AdjoinRoot.lift_root he
  let I := Ideal.span ({gen P, inc P X} : Set (RingOf P))
  let π := Ideal.Quotient.mk I
  let g := (π.comp (inc P)).comp C
  have hI : inc P (X - C 0) ∈ I := by rw [map_zero, sub_zero]; exact Ideal.subset_span (by simp)
  have hgf : g.comp f = π := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro a
      change g (f (inc P a)) = π (inc P a)
      rw [hf]
      exact (residue_param 0 I hI a).symm
    · change g (f (gen P)) = π (gen P)
      rw [hg, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))).symm
  refine ⟨f, hf, hg, fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change π x = 0
  rw [← hgf, RingHom.comp_apply, show f x = 0 from hx, map_zero]

private theorem branch_fibre {b : B} (hb : b ≠ 0) {s : B[X]} (hs : SimpleTwist s)
    (hP : P = C b * s) : ∃ I : Ideal (RingOf P), I.IsPrime ∧ gen P ∈ I ∧
      inc P X ∈ I ∧ ∀ x ∈ I, ∃ y ∉ I, gen P ∣ y * x := by
  obtain ⟨a, ha⟩ := X_dvd_iff.mpr hs.2.1
  have ha₀ : a.eval 0 ≠ 0 := by
    have hh := hs.2.2
    rwa [ha, coeff_X_mul, coeff_zero_eq_eval_zero] at hh
  have hP₀ : P.eval 0 = 0 := by rw [hP, ha]; simp
  obtain ⟨f, hf, hg, hle⟩ := kernel_zero hP₀
  refine ⟨RingHom.ker f, RingHom.ker_isPrime _, hg, (hf _).trans eval_X, ?_⟩
  intro x hx
  refine ⟨inc P (C b * a), ?_, ?_⟩
  · rw [RingHom.mem_ker, hf, eval_mul, eval_C]
    exact mul_ne_zero hb ha₀
  · obtain ⟨u, v, he⟩ := Ideal.mem_span_pair.mp (hle hx)
    have hpow : inc P (C b * a) * inc P X = gen P ^ 5 := by
      rw [← map_mul, gen_power]
      apply congrArg (inc P)
      rw [hP, ha]; ring
    refine ⟨inc P (C b * a) * u + v * gen P ^ 4, ?_⟩
    rw [← he]
    linear_combination v * hpow

private theorem triv_coeff {j : RingOf P →ₐ[B] K} {v : DV K} {I : Ideal (RingOf P)}
    [I.IsPrime] (h : ∀ a ∉ I, v (j a) = 1) : TrivialOn B v := by
  constructor
  intro b hb
  rw [← j.commutes]
  apply h
  intro hm
  exact (inferInstance : I.IsPrime).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hm ((isUnit_iff_ne_zero.mpr hb).map _))

/-- Let `t,q` generate the field over `B`, with `t` transcendental, `q⁵ = b s(t)`, `b ≠ 0` and
`SimpleTwist s`. If `b s(c)` is not a fifth power in `B`, a place trivial on `B` gives `t-c` order
one. -/
theorem unbranched {t q : K} (ht : Transcendental B t) (hgen : Generate B t q)
    {s : B[X]} (hs : SimpleTwist s) {b : B} (hb : b ≠ 0) (he : q ^ 5 = aeval t (C b * s))
    (c : B) (hn : ∀ z, z ^ 5 ≠ b * s.eval c) :
    ∃ v : DV K, TrivialOn B v ∧ v (t - algebraMap B K c) = exp (-1) := by
  let P := C b * s
  obtain ⟨j, hj, hjp, hjq, hf⟩ := presentation ht hgen he (monic_degree ht hs hb he)
  let alg := j.toRingHom.toAlgebra
  have hA : IsDomain (RingOf P) := Function.Injective.isDomain j hj
  let r := inc P (X - C c)
  let I := Ideal.span ({r} : Set (RingOf P))
  have hI : I.IsPrime := prime_fibre c (by
    rw [show P = C b * s from rfl, eval_mul, eval_C]; exact hn)
  have hr : r ≠ 0 := by
    intro h
    have hh := (hjp (X - C c)).symm.trans ((congrArg j h).trans (map_zero j))
    exact X_sub_C_ne_zero c (transcendental_iff_injective.mp ht (hh.trans (map_zero _).symm))
  have hm : r ∈ I := Ideal.subset_span (by simp)
  obtain ⟨v, hv, hu⟩ := place_of_principal K hr hm (fun a ha =>
    ⟨1, hI.one_notMem, by rw [one_mul]; exact Ideal.mem_span_singleton.mp ha⟩)
  refine ⟨v, triv_coeff (j := j) hu, ?_⟩
  change v (j (inc P (X - C c))) = _ at hv
  rwa [hjp, map_sub, aeval_X, aeval_C] at hv

/-- If `t,q` generate the field over `B`, `t` is transcendental, `q⁵ = b s(t)`, `b ≠ 0` and
`SimpleTwist s`, then a place trivial on `B` gives `t` order five. -/
theorem branched {t q : K} (ht : Transcendental B t) (hgen : Generate B t q)
    {s : B[X]} (hs : SimpleTwist s) {b : B} (hb : b ≠ 0) (he : q ^ 5 = aeval t (C b * s)) :
    ∃ v : DV K, TrivialOn B v ∧ v t = exp (-5) := by
  let P := C b * s
  obtain ⟨j, hj, hjp, hjq, hf⟩ := presentation ht hgen he (monic_degree ht hs hb he)
  let alg := j.toRingHom.toAlgebra
  have hA : IsDomain (RingOf P) := Function.Injective.isDomain j hj
  obtain ⟨I, hI, hm, hx, hd⟩ := branch_fibre (P := P) hb hs rfl
  have hq : gen P ≠ 0 := by
    intro h
    have hn := (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr
      (mul_ne_zero (C_ne_zero.mpr hb) hs.1.ne_zero)
    exact hn (he.symm.trans (by rw [← hjq, h, map_zero, zero_pow (by decide : 5 ≠ 0)]))
  obtain ⟨v, hv, hu⟩ := place_of_principal K hq hm hd
  have hc : TrivialOn B v := triv_coeff (j := j) hu
  change v (j (gen P)) = _ at hv
  rw [hjq] at hv
  obtain ⟨a, ha⟩ := X_dvd_iff.mpr hs.2.1
  have hne : inc P a ∉ I := by
    intro h
    have he' := hs.2.2
    rw [ha, coeff_X_mul, coeff_zero_eq_eval_zero] at he'
    have hh : inc P (a - C (a.eval 0)) ∈ I := by
      apply I.mem_of_dvd _ hx
      apply _root_.map_dvd
      simpa using (X_sub_C_dvd_sub_C_eval (p := a) (a := 0))
    rw [map_sub] at hh
    have hmem := I.sub_mem h hh
    rw [sub_sub_cancel] at hmem
    exact hI.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
      (((isUnit_iff_ne_zero.mpr he').map C).map (inc P)))
  have hunit : v (j (inc P a)) = 1 := hu _ hne
  rw [hjp] at hunit
  have hv' := congrArg v he
  rw [map_pow, hv, ← exp_nsmul, nsmul_eq_mul, ha, map_mul (aeval t), map_mul (aeval t),
    aeval_C, aeval_X, map_mul, map_mul, hc.eq_one b hb, hunit, one_mul, mul_one] at hv'
  exact ⟨v, hc, by simpa using hv'.symm⟩

end MonicModel

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
