/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.IdempotentNbhd
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Nakayama

/-!
# Local integral algebras over henselian local rings

A local ring that is integral over a henselian local ring is henselian.
-/

@[expose] public section

open IsLocalRing Polynomial

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

variable (A : Type*) {C : Type*} [CommRing A] [HenselianLocalRing A] [CommRing C] [IsLocalRing C]
  [Algebra A C] [Algebra.IsIntegral A C]

include A in
-- A local ring integral over a henselian local ring is henselian.
theorem henselianLocalRing_of_isIntegral : HenselianLocalRing C := by
  refine ⟨fun f hf a₀ h₁ h₂ ↦ ?_⟩
  let D := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis' hf
  have : Module.Finite C D := pb.finite
  have : Algebra.IsIntegral C D := Algebra.IsIntegral.of_finite C D
  have : Algebra.IsIntegral A D := Algebra.IsIntegral.trans C
  let x : D := AdjoinRoot.root f
  let o : C →+* D := AdjoinRoot.of f
  -- the point `x ↦ a₀` of the closed fibre
  have hφ : f.eval₂ (residue C) (residue C a₀) = 0 := by
    rw [Polynomial.eval₂_at_apply, residue_eq_zero_iff]
    exact h₁
  let φ : D →+* ResidueField C := AdjoinRoot.lift (residue C) (residue C a₀) hφ
  have hφs : Function.Surjective φ := fun z ↦ by
    obtain ⟨c, rfl⟩ := residue_surjective z
    exact ⟨o c, AdjoinRoot.lift_of hφ⟩
  let 𝔐 := RingHom.ker φ
  have h𝔐 : 𝔐.IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφs
  have h𝔪𝔐 : ∀ c ∈ maximalIdeal C, o c ∈ 𝔐 := fun c hc ↦ by
    change φ (o c) = 0
    rw [AdjoinRoot.lift_of hφ, residue_eq_zero_iff]
    exact hc
  -- `f = (X - a₀) g + f(a₀)`
  let g := f /ₘ (X - Polynomial.C a₀)
  have hfg : f = (X - Polynomial.C a₀) * g + Polynomial.C (f.eval a₀) := by
    have := modByMonic_add_div f (X - Polynomial.C a₀)
    rw [modByMonic_X_sub_C_eq_C_eval] at this
    linear_combination (-1 : C[X]) * this
  have hga : g.eval a₀ = f.derivative.eval a₀ := by
    conv_rhs => rw [hfg]
    simp
  let s : D := AdjoinRoot.mk f g
  have hs : s ∉ 𝔐 := by
    change φ (AdjoinRoot.mk f g) ≠ 0
    rw [AdjoinRoot.lift_mk, Polynomial.eval₂_at_apply, hga, Ne, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact h₂
  obtain ⟨e, b, he, he𝔐, hsb⟩ := exists_mul_eq_isIdempotentElem A 𝔐 s hs
  have hxs : (x - o a₀) * s = - o (f.eval a₀) := by
    have h1 : AdjoinRoot.mk f ((X - Polynomial.C a₀) * g + Polynomial.C (f.eval a₀)) = 0 := by
      rw [← hfg]
      exact AdjoinRoot.mk_self
    simp only [map_add, map_mul, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h1
    linear_combination h1
  have hxe : (x - o a₀) * e = - o (f.eval a₀) * (b * e) := by
    have h1 : (x - o a₀) * e = - o (f.eval a₀) * b := by rw [← hsb, ← mul_assoc, hxs]
    calc (x - o a₀) * e = (x - o a₀) * e * e := by rw [mul_assoc, he.eq]
      _ = - o (f.eval a₀) * (b * e) := by rw [h1]; ring
  have halg : ∀ c : C, algebraMap C D c = o c := fun c ↦ rfl
  -- some coordinate of `e` is a unit
  have hcoord : ∃ i, IsUnit (pb.basis.repr e i) := by
    by_contra h
    push Not at h
    apply he𝔐
    rw [← pb.basis.sum_repr e]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    rw [Algebra.smul_def, halg]
    refine Ideal.mul_mem_right _ _ (h𝔪𝔐 _ ?_)
    rw [mem_maximalIdeal, mem_nonunits_iff]
    exact h i
  obtain ⟨i₀, hi₀⟩ := hcoord
  have hrepr : ∀ (c : C) (d : D), pb.basis.repr (o c * d) i₀ = c * pb.basis.repr d i₀ :=
    fun c d ↦ by
      rw [← halg, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hinj : ∀ c : C, o c * e = 0 → c = 0 := fun c hc ↦ by
    have h4 := hrepr c e
    rw [hc, map_zero, Finsupp.zero_apply] at h4
    exact (hi₀.mul_left_eq_zero).1 h4.symm
  -- Nakayama: `e D = C e`
  let N : Submodule C D := LinearMap.range (LinearMap.mulLeft C e)
  let N' : Submodule C D := Submodule.span C {e}
  have hNfg : N.FG := by
    change (LinearMap.range (LinearMap.mulLeft C e)).FG
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := C) (M := D)).map _
  have hJ : maximalIdeal C ≤ Ring.jacobson C :=
    Ideal.jacobson_bot (R := C) ▸ (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  have hmemN : ∀ d : D, e * d ∈ N := fun d ↦ ⟨d, rfl⟩
  let T : Submodule C D := N' ⊔ maximalIdeal C • N
  have hxT : ∀ t ∈ T, x * t ∈ T := by
    intro t ht
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 ht
    rw [mul_add]
    refine T.add_mem ?_ ?_
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
      have h5 : x * (c • e) = (c * a₀) • e + (-(c * f.eval a₀)) • (b * e) := by
        rw [mul_smul_comm, show x * e = o a₀ * e + -o (f.eval a₀) * (b * e) by
          linear_combination hxe]
        simp only [Algebra.smul_def, halg, map_mul, map_neg]
        ring
      rw [h5]
      refine T.add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _
        (Submodule.mem_span_singleton_self e))) (Submodule.mem_sup_right ?_)
      refine Submodule.smul_mem_smul ?_ (hmemN b |> fun h ↦ by rw [mul_comm]; exact hmemN b)
      exact (maximalIdeal C).neg_mem (Ideal.mul_mem_left _ _ h₁)
    · refine Submodule.mem_sup_right ?_
      refine Submodule.smul_induction_on (p := fun v ↦ x * v ∈ maximalIdeal C • N) hv ?_ ?_
      · intro i hi n hn
        change x * (i • n) ∈ _
        rw [mul_smul_comm]
        obtain ⟨d, rfl⟩ := hn
        refine Submodule.smul_mem_smul hi ?_
        change x * (e * d) ∈ N
        rw [mul_left_comm]
        exact hmemN _
      · intro v₁ v₂ h1 h2
        change x * (v₁ + v₂) ∈ _
        rw [mul_add]
        exact Submodule.add_mem _ h1 h2
  have hNT : N ≤ T := by
    rintro _ ⟨d, rfl⟩
    change e * d ∈ T
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective d
    induction p using Polynomial.induction_on with
    | C a =>
      refine Submodule.mem_sup_left ?_
      rw [AdjoinRoot.mk_C, mul_comm, ← halg, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
    | add p q hp hq => rw [map_add, mul_add]; exact T.add_mem hp hq
    | monomial n a h =>
      have h6 : e * AdjoinRoot.mk f (Polynomial.C a * X ^ (n + 1)) =
          x * (e * AdjoinRoot.mk f (Polynomial.C a * X ^ n)) := by
        simp only [map_mul, map_pow, AdjoinRoot.mk_X, pow_succ, x]
        ring
      rw [h6]
      exact hxT _ h
  have hN : N ≤ N' := Submodule.le_of_le_smul_of_le_jacobson hNfg hJ hNT
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hN (hmemN x))
  have hre : o r * e = x * e := by rw [← halg, ← Algebra.smul_def, hr, mul_comm]
  have hpoly : ∀ p : C[X], o (p.eval r) * e = p.eval₂ o x * e := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [eval_add, map_add, add_mul, hp, hq, eval₂_add, add_mul]
    | monomial n a h =>
      have h7 : o ((Polynomial.C a * X ^ (n + 1)).eval r) * e =
          o ((Polynomial.C a * X ^ n).eval r) * e * (o r * e) := by
        simp only [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, pow_succ]
        have := he.eq
        linear_combination (-(o a * o r ^ n * o r)) * this
      rw [h7, h, hre]
      simp only [eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X, pow_succ]
      have := he.eq
      linear_combination (o a * x ^ n * x) * this
  refine ⟨r, ?_, ?_⟩
  · refine hinj _ ?_
    rw [hpoly, AdjoinRoot.eval₂_root, zero_mul]
  · have h8 : o (r - a₀) * e = - o (f.eval a₀) * (b * e) := by
      rw [map_sub, sub_mul, hre, ← sub_mul, hxe]
    have h9 := congrArg (fun d ↦ pb.basis.repr d i₀) h8
    rw [hrepr, ← map_neg, hrepr] at h9
    have h10 : (r - a₀) * pb.basis.repr e i₀ ∈ maximalIdeal C := by
      rw [h9]
      exact Ideal.mul_mem_right _ _ ((maximalIdeal C).neg_mem h₁)
    rcases (inferInstance : (maximalIdeal C).IsPrime).mem_or_mem h10 with h11 | h11
    · exact h11
    · exact absurd h11 (by rw [mem_maximalIdeal, mem_nonunits_iff, not_not]; exact hi₀)

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
