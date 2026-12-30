/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import MathlibExt.NumberTheory.ModularForms.LevelNAlgebra
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
import MathlibExt.FieldTheory.IsAlgClosed.ExtendEmbedding
import MathlibExt.NumberTheory.ModularForms.HeckeOperator
import MathlibExt.NumberTheory.ModularForms.JInvariantSurjective
import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.CosetProductFormula
import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.KroneckerCongruence
import MathlibExt.NumberTheory.QuadraticForms.AlignedForms
import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient

/-!
# Degree of a singular modulus

We compare the orbit of a singular modulus under field automorphisms of ℂ with the
primitive reduced forms of its discriminant. Prime modular correspondences detect the
discriminant, and their reductions modulo primes connect the values at these forms.
-/

open scoped UpperHalfPlane MatrixGroups
open BinaryQuadraticForm MetaMathlibExt WLight ModularCurve ModularForm Polynomial

namespace MathlibExt.NumberTheory.SingularModulus



private def Rel (n : ℤ) (z w : ℍ) : Prop :=
  ∃ a b c d : ℤ, a * d - b * c = n ∧
    (w : ℂ) * (c * (z : ℂ) + d) = a * (z : ℂ) + b

private theorem Rel.trans {m n : ℤ} {z w u : ℍ} (h : Rel m z w) (k : Rel n w u) :
    Rel (m * n) z u := by
  obtain ⟨a, b, c, d, rfl, e⟩ := h
  obtain ⟨p, q, r, s, rfl, f⟩ := k
  refine ⟨p*a+q*c, p*b+q*d, r*a+s*c, r*b+s*d, by ring, ?_⟩
  push_cast
  linear_combination ((p : ℂ) - u * (r : ℂ)) * e + (c * (z : ℂ) + d) * f

private theorem Rel.rev {m : ℤ} {z w : ℍ} (h : Rel m z w) : Rel m w z := by
  obtain ⟨a, b, c, d, rfl, e⟩ := h
  refine ⟨d, -b, -c, a, by ring, ?_⟩
  push_cast
  linear_combination -e

private theorem rel_one {z w : ℍ} (h : jFunction z = jFunction w) : Rel 1 z w := by
  obtain ⟨g, rfl⟩ := (jFunction_eq_iff _ _).mp h
  refine ⟨g 0 0, g 0 1, g 1 0, g 1 1, ?_, ?_⟩
  · rw [← Matrix.det_fin_two, g.det_coe]
  have hn : ((g 1 0 : ℤ) : ℂ) * z + (g 1 1 : ℤ) ≠ 0 :=
    ModularGroup.denom_apply g z ▸ UpperHalfPlane.denom_ne_zero _ z
  apply (eq_div_iff hn).mp
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

private noncomputable def value {R : Type} [CommRing R] (P : ℤ[X][X]) (x y : R) : R :=
  eval y (P.map (eval₂RingHom (Int.castRingHom R) x))

private lemma map_value {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : ℤ[X][X]) (x y : R) : φ (value P x y) = value P (φ x) (φ y) := by
  unfold value
  rw [← eval_map_apply, Polynomial.map_map]
  have h : φ.comp (eval₂RingHom (Int.castRingHom R) x) =
      eval₂RingHom (Int.castRingHom S) (φ x) := by
    apply Polynomial.ringHom_ext <;> simp
  rw [h]

private lemma diag_zero (p : ℕ) [Fact p.Prime] (P : ModularPolynomialData p) (z : ℍ) :
    value P.Φ (jFunction z) (jFunction (heckeDiagMatrix p • z)) = 0 := by
  rw [value, P.map_eval₂_jFunction_eq_prod]
  simp

private lemma conjugate_step (p : ℕ) (hp : p.Prime) (σ : ℂ ≃+* ℂ) {z w : ℍ}
    (h : σ (jFunction z) = jFunction w) :
    ∃ u : ℍ, σ (jFunction (heckeDiagMatrix p • z)) = jFunction u ∧ Rel p w u := by
  let instLocalAuto1 : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, -⟩ := exists_modularPolynomialData_evalSymm p
  have e := congrArg σ.toRingHom (diag_zero p P z)
  rw [map_value, map_zero, value] at e
  change eval (σ _) (P.Φ.map (eval₂RingHom _ (σ (jFunction z)))) = 0 at e
  rw [h, P.map_eval₂_jFunction_eq_prod, eval_mul, eval_prod, mul_eq_zero] at e
  rcases e with e | e
  · refine ⟨heckeDiagMatrix p • w, by simpa [sub_eq_zero] using e,
      p, 0, 0, 1, by ring, ?_⟩
    simp [coe_heckeDiagMatrix_smul hp.ne_zero]
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp e
    refine ⟨heckeUpperMatrix p i • w, by simpa [sub_eq_zero] using hi,
      1, (i : ℕ), 0, p, by ring, ?_⟩
    simp [coe_heckeUpperMatrix_smul hp.ne_zero, hp.ne_zero]


private lemma scale_rel (σ : ℂ ≃+* ℂ) (n : ℕ) (hn : 0 < n) {z w : ℍ}
    (h : σ (jFunction z) = jFunction w) :
    ∃ u : ℍ, σ (jFunction (heckeDiagMatrix n • z)) = jFunction u ∧ Rel n w u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases e : n = 1
    · subst n
      have hz : heckeDiagMatrix 1 • z = z := by
        apply UpperHalfPlane.ext
        simp [coe_heckeDiagMatrix_smul]
      exact ⟨w, by rwa [hz], by simpa using rel_one (z := w) rfl⟩
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd e
    have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    obtain ⟨v, hv, hv'⟩ := ih k (by nlinarith [hp.one_lt]) hk
    obtain ⟨u, hu, hu'⟩ := conjugate_step p hp σ hv
    have hmul : heckeDiagMatrix (p*k) • z =
        heckeDiagMatrix p • (heckeDiagMatrix k • z) := by
      apply UpperHalfPlane.ext
      rw [coe_heckeDiagMatrix_smul hn.ne', coe_heckeDiagMatrix_smul hp.ne_zero,
        coe_heckeDiagMatrix_smul hk.ne', Nat.cast_mul, mul_assoc]
    exact ⟨u, by rwa [hmul], by rw [Nat.cast_mul, mul_comm]; exact hv'.trans hu'⟩

private lemma j_smul (g : SL(2, ℤ)) (z : ℍ) : jFunction (g • z) = jFunction z :=
  ((jFunction_eq_iff _ _).mpr ⟨g, rfl⟩).symm


private def Eqn (z : ℍ) (a b c : ℤ) : Prop :=
  (a : ℂ) * (z : ℂ) ^ 2 + b * (z : ℂ) + c = 0

private lemma transfer (σ : ℂ ≃+* ℂ) {z w : ℍ} (h : σ (jFunction z) = jFunction w)
    {a b c : ℤ} (ha : a ≠ 0) (hz : Eqn z a b c) (m : ℤ)
    (hn : 0 < m * (m + b) + a * c) : Rel (m * (m + b) + a * c) w w := by
  let g : ℤ := m.gcd a
  have hg : 0 < g := by
    have : m.gcd a ≠ 0 := by simp [Int.gcd_eq_zero_iff, ha]
    unfold g
    exact_mod_cast Nat.pos_of_ne_zero this
  obtain ⟨r, hr⟩ : g ∣ m := Int.gcd_dvd_left _ _
  obtain ⟨s, hs⟩ : g ∣ a := Int.gcd_dvd_right _ _
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℤ, x*r + y*s = 1 := by
    refine ⟨m.gcdA a, m.gcdB a, mul_left_cancel₀ hg.ne' ?_⟩
    have e : g = m * m.gcdA a + a * m.gcdB a := Int.gcd_eq_gcd_ab _ _
    rw [mul_add, mul_left_comm g _ r, mul_left_comm g _ s, ← hr, ← hs, mul_one]
    linear_combination -e
  let d := r * (m+b) + s*c
  let v := y * (m+b) - x*c
  have hdg : g*d = m*(m+b) + a*c := by
    dsimp [d]
    linear_combination -(m+b) * hr - c * hs
  have hd : 0 < d := pos_of_mul_pos_right (hdg.symm ▸ hn) hg.le
  let γ : SL(2, ℤ) := ⟨!![x, y; -s, r], by simp [Matrix.det_fin_two]; linarith⟩
  have he : heckeDiagMatrix d.toNat • (γ • z) =
      (ModularGroup.T ^ v) • (heckeDiagMatrix g.toNat • z) := by
    apply UpperHalfPlane.ext
    rw [coe_heckeDiagMatrix_smul (by omega), ModularGroup.coe_T_zpow_smul_eq,
      coe_heckeDiagMatrix_smul (by omega), UpperHalfPlane.coe_specialLinearGroup_apply]
    have h1 : d*x - g*r + v*s = b := by
      dsimp [d, v]
      linear_combination (m+b)*hxy + hr
    have h2 : d*y - v*r = c := by
      dsimp [d, v]
      linear_combination c*hxy
    have hden : ((γ 1 0 : ℤ) : ℂ) * z + (γ 1 1 : ℤ) ≠ 0 :=
      ModularGroup.denom_apply γ z ▸ UpperHalfPlane.denom_ne_zero _ z
    simp only [algebraMap_int_eq, Fin.isValue, eq_intCast, Complex.ofReal_intCast] at hden ⊢
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hd.le, ← Int.cast_natCast,
      Int.toNat_of_nonneg hg.le, ← mul_div_assoc]
    apply (div_eq_iff hden).mpr
    unfold Eqn at hz
    rw [hs, ← h1, ← h2] at hz
    push_cast at hz
    change (d : ℂ) * (x * (z : ℂ) + y) = (g * (z : ℂ) + v) * (((-s : ℤ) : ℂ) * z + r)
    rw [Int.cast_neg]
    linear_combination hz
  obtain ⟨u, hu, hgu⟩ := scale_rel σ g.toNat (by omega) h
  obtain ⟨t, ht, hdt⟩ := scale_rel σ d.toNat (by omega) ((congrArg σ (j_smul γ z)).trans h)
  rw [he, j_smul] at ht
  have H := (hgu.trans (rel_one (hu.symm.trans ht))).trans hdt.rev
  rwa [mul_one, Int.toNat_of_nonneg hg.le, Int.toNat_of_nonneg hd.le, hdg] at H


private lemma Eqn.neg_disc {z : ℍ} {a b c : ℤ} (h : Eqn z a b c) (ha : a ≠ 0) :
    discrim a b c < 0 := by
  have h1 := two_mul_mul_re_root z.im_pos.ne' h
  have h2 := mul_normSq_root z.im_pos.ne' h
  rw [Complex.normSq_apply] at h2
  have h3 : 0 < (2 * (a : ℝ) * (z : ℂ).im) ^ 2 := by
    have := z.im_pos.ne'
    exact sq_pos_of_ne_zero (mul_ne_zero (by simp [ha]) this)
  unfold discrim
  suffices (b : ℝ)^2 - 4*a*c < 0 by exact_mod_cast this
  rw [← h2, ← neg_eq_iff_eq_neg.mpr h1]
  linarith

private lemma small_transfer (σ : ℂ ≃+* ℂ) {z w : ℍ} (h : σ (jFunction z) = jFunction w)
    {a b c : ℤ} (ha : a ≠ 0) (hz : Eqn z a b c) :
    ∃ A B C : ℤ, A ≠ 0 ∧ Eqn w A B C ∧ discrim a b c - 9 ≤ discrim A B C := by
  have hD := hz.neg_disc ha
  unfold discrim at hD
  let m := (-b) / 2
  have ht : 2*m + b = 0 ∨ 2*m + b = -1 := by unfold m; omega
  let N := fun t : ℤ => t*(t+b)+a*c
  have hn : 0 < N m := by unfold N; nlinarith [sq_nonneg (2*m+b)]
  have hn' : 0 < N (m-1) := by unfold N; nlinarith [sq_nonneg (2*(m-1)+b)]
  have hn1 : N (m-1) = N m + 1 ∨ N (m-1) = N m + 2 := by
    unfold N
    rcases ht with h | h <;> [left; right] <;> linarith
  obtain ⟨t, hpos, hns, hbound⟩ : ∃ t, 0 < N t ∧ (∀ k : ℤ, N t ≠ k^2) ∧
      4 * N t ≤ 9 - (b^2-4*a*c) := by
    by_cases e : ∀ k : ℤ, N m ≠ k^2
    · refine ⟨m, hn, e, ?_⟩
      unfold N
      rcases ht with h | h <;> nlinarith [congrArg (fun x : ℤ => x^2) h]
    push Not at e
    obtain ⟨k, hk⟩ := e
    refine ⟨m-1, hn', ?_, ?_⟩
    · intro l hl
      have hk' : 1 ≤ |k| := by
        have : k ≠ 0 := by intro e; rw [e] at hk; nlinarith
        exact Int.add_one_le_of_lt (abs_pos.mpr this)
      have hlt : |k| < |l| := by
        by_contra! hc
        nlinarith [sq_abs k, sq_abs l, pow_le_pow_left₀ (abs_nonneg l) hc 2,
          show N m < N (m-1) by omega]
      nlinarith [sq_abs k, sq_abs l, show N (m-1) ≤ N m + 2 by omega,
        show |k| + 1 ≤ |l| by omega]
    · unfold N
      rcases ht with h | h <;> nlinarith [congrArg (fun x : ℤ => x^2) h]
  obtain ⟨r,s,u,v,hd,he⟩ := transfer σ h ha hz t hpos
  change r*v-s*u = N t at hd
  have eq : Eqn w u (v-r) (-s) := by
    unfold Eqn
    push_cast
    linear_combination he
  refine ⟨u, v-r, -s, ?_, eq, ?_⟩
  · intro hu
    subst u
    unfold Eqn at eq
    simp only [Int.cast_zero, zero_mul, zero_add] at eq
    obtain ⟨hv,hs⟩ := int_eq_zero_of_mul_add_eq_zero w.im_pos.ne' eq
    apply hns r
    rw [← hd, sub_eq_zero.mp hv]
    ring
  · unfold discrim
    nlinarith [sq_nonneg (v+r)]


private abbrev Prim (a b c : ℤ) := Int.gcd (Int.gcd a b) c = 1

private lemma pull {z w : ℍ} {n : ℤ} (e : Rel n z w)
    {a b c : ℤ} (h : Eqn w a b c) :
    ∃ A B C : ℤ, Eqn z A B C ∧ discrim A B C = n^2 * discrim a b c := by
  obtain ⟨r,s,u,v,rfl,he⟩ := e
  refine ⟨a*r^2+b*r*u+c*u^2, 2*a*r*s+b*(r*v+s*u)+2*c*u*v, a*s^2+b*s*v+c*v^2,
    ?_, by unfold discrim; ring⟩
  unfold Eqn at *
  push_cast
  have f := congrArg (fun x : ℂ => x * (u * (z : ℂ) + v)^2) h
  simp only [zero_mul] at f
  calc
    _ = (a : ℂ)*(r*(z : ℂ)+s)^2 + b*(r*(z : ℂ)+s)*(u*(z : ℂ)+v) +
        c*(u*(z : ℂ)+v)^2 := by ring
    _ = 0 := by rw [← he]; linear_combination f

private lemma bounded {z : ℍ} {a b c A B C p : ℤ} (h : Eqn z a b c)
    (ha : a ≠ 0) (hp : Prim a b c) (hac : IsCoprime p a)
    (hA : A ≠ 0) (e : Eqn z (A * p ^ 2) (B * p) C) (pn : p ≠ 0) :
    discrim A B C ≤ p^2 * discrim a b c := by
  have hlin : ((a*(B*p)-A*p^2*b : ℤ) : ℂ) * (z : ℂ) +
      ((a*C-A*p^2*c : ℤ) : ℂ) = 0 := by
    unfold Eqn at h e
    push_cast at e ⊢
    linear_combination (a : ℂ)*e - (A : ℂ)*p^2*h
  obtain ⟨h1,h2⟩ := int_eq_zero_of_mul_add_eq_zero z.im_pos.ne' hlin
  have hd : a ∣ A*p^2 := dvd_of_dvd_mul_of_primitive hp (dvd_mul_left _ _)
    (by rw [← sub_eq_zero.mp h1]; exact dvd_mul_right _ _)
    (by rw [← sub_eq_zero.mp h2]; exact dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := hac.symm.pow_right.dvd_of_dvd_mul_right hd
  have ek : k ≠ 0 := by rintro rfl; simp [hk] at hA
  have eb : B = k*p*b := by
    apply mul_left_cancel₀ (mul_ne_zero ha pn)
    rw [hk] at h1
    linear_combination h1
  have ec : C = k*p^2*c := by
    apply mul_left_cancel₀ ha
    rw [hk] at h2
    linear_combination h2
  rw [eb, ec, hk, show discrim (a*k) (k*p*b) (k*p^2*c) =
    k^2 * (p^2 * discrim a b c) by unfold discrim; ring]
  have hk1 : 1 ≤ k^2 := Int.add_one_le_of_lt (sq_pos_of_ne_zero ek)
  simpa using mul_le_mul_of_nonpos_right hk1 (mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg p) (h.neg_disc ha).le)

private lemma compare_disc (σ : ℂ ≃+* ℂ) {z w : ℍ} (h : σ (jFunction z) = jFunction w)
    {a b c A B C : ℤ} (hz : Eqn z a b c) (ha : a ≠ 0) (hp : Prim a b c)
    (hw : Eqn w A B C) (hA : A ≠ 0) : discrim A B C ≤ discrim a b c := by
  obtain ⟨p, hlarge, hprime⟩ := Nat.exists_infinite_primes (a.natAbs + 4)
  have ep : (p : ℤ) ≠ 0 := by omega
  have hc : IsCoprime (p : ℤ) a := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    rw [Int.gcd, Int.natAbs_natCast]
    exact (hprime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ha) (by omega))).gcd_eq_one
  obtain ⟨u,hu,hr⟩ := conjugate_step p hprime σ h
  obtain ⟨d,e,f,eq,hd⟩ := pull hr.rev hw
  have hd0 : d ≠ 0 := by
    have hh : discrim d e f < 0 := by
      rw [hd]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ep) (hw.neg_disc hA)
    rintro rfl
    simp [discrim, not_lt.mpr (sq_nonneg e)] at hh
  obtain ⟨r,s,t,hr0,he,hb⟩ := small_transfer σ.symm (σ.symm_apply_eq.mpr hu.symm) hd0 eq
  have he' : Eqn z (r*(p : ℤ)^2) (s*p) t := by
    unfold Eqn at he ⊢
    rw [coe_heckeDiagMatrix_smul hprime.ne_zero] at he
    push_cast
    linear_combination he
  have hb' := bounded hz ha hp hc hr0 he' ep
  rw [hd] at hb
  by_contra! hn
  have hx : (p : ℤ)^2 * 1 ≤ (p : ℤ)^2 * (discrim A B C - discrim a b c) :=
    mul_le_mul_of_nonneg_left (by omega) (sq_nonneg _)
  nlinarith [show (4 : ℤ) ≤ p by omega]


private lemma primitive_eqn {z : ℍ} {a b c : ℤ} (h : Eqn z a b c) (ha : a ≠ 0) :
    ∃ A B C : ℤ, 0 < A ∧ Prim A B C ∧ Eqn z A B C := by
  let g : ℤ := Int.gcd (Int.gcd a b) c
  have hd : g ∣ (Int.gcd a b : ℤ) := Int.gcd_dvd_left _ _
  obtain ⟨A,hA⟩ := hd.trans (Int.gcd_dvd_left a b)
  obtain ⟨B,hB⟩ := hd.trans (Int.gcd_dvd_right a b)
  obtain ⟨C,hC⟩ : g ∣ c := Int.gcd_dvd_right _ _
  have hg : g ≠ 0 := left_ne_zero_of_mul (hA ▸ ha)
  have hA0 : A ≠ 0 := right_ne_zero_of_mul (hA ▸ ha)
  have hh : Prim A B C := by
    have ge : g = (Int.gcd (Int.gcd a b) c : ℤ) := rfl
    have hgp : 0 ≤ g := by unfold g; positivity
    rw [hA, hB, hC, Int.gcd_mul_left, Nat.cast_mul, Int.natCast_natAbs,
      abs_of_nonneg hgp, Int.gcd_mul_left, Nat.cast_mul, Int.natCast_natAbs,
      abs_of_nonneg hgp] at ge
    have := mul_left_cancel₀ hg ((mul_one g).trans ge)
    exact_mod_cast this.symm
  have he : Eqn z A B C := by
    unfold Eqn at *
    rw [hA,hB,hC] at h
    push_cast at h
    apply mul_left_cancel₀ (show (g : ℂ) ≠ 0 by exact_mod_cast hg)
    linear_combination h
  rcases hA0.lt_or_gt with hneg | hpos
  · refine ⟨-A,-B,-C, by omega, by simpa [Prim] using hh, ?_⟩
    unfold Eqn at *
    push_cast
    linear_combination -he
  exact ⟨A,B,C,hpos,hh,he⟩

private def CM (D : ℤ) (x : ℂ) : Prop :=
  ∃ (z : ℍ) (a b c : ℤ), x = jFunction z ∧ 0 < a ∧ Prim a b c ∧
    Eqn z a b c ∧ discrim a b c = D

private lemma CM.map {D : ℤ} {x : ℂ} (h : CM D x) (σ : ℂ ≃+* ℂ) : CM D (σ x) := by
  obtain ⟨z,a,b,c,rfl,ha,hp,hz,rfl⟩ := h
  obtain ⟨w,hw⟩ := surjective_jFunction (σ (jFunction z))
  obtain ⟨_,_,_,hu,he,-⟩ := small_transfer σ hw.symm ha.ne' hz
  obtain ⟨A,B,C,hA,hP,hW⟩ := primitive_eqn he hu
  refine ⟨w,A,B,C,hw.symm,hA,hP,hW,le_antisymm
    (compare_disc σ hw.symm hz ha.ne' hp hW hA.ne') ?_⟩
  exact compare_disc σ.symm (σ.symm_apply_eq.mpr hw) hW hA.ne' hP hz ha.ne'


private lemma same_disc_root {z : ℍ} {a b c A B C : ℤ} (hz : Eqn z a b c)
    (ha : 0 < a) (hA : 0 < A) (hD : discrim A B C = discrim a b c) :
    ∃ w : ℍ, Eqn w A B C := by
  let t : ℂ := (2*a*(z : ℂ)+b-B)/(2*A)
  have ht : 0 < t.im := by
    have := z.im_pos
    simpa [t, Complex.div_im, Complex.normSq] using
      (show 0 < 2 * (a : ℝ) * z.im * (2 * A) / (2 * A * (2 * A)) by positivity)
  refine ⟨⟨t,ht⟩, ?_⟩
  change (A : ℂ) * t ^ 2 + B * t + C = 0
  have he : (B : ℂ)^2 - 4*A*C = (b : ℂ)^2 - 4*a*c := by
    unfold discrim at hD
    exact_mod_cast hD
  unfold Eqn at hz
  dsimp [t]
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  field_simp
  linear_combination 4 * (a : ℂ) * hz - he

open GaussClassNumberTotient in
private lemma cm_set {D : ℤ} {x : ℂ} (hx : CM D x) :
    ∃ S : Finset ℂ, S.card = gaussClassNumber D ∧ ∀ y, y ∈ S ↔ CM D y := by
  classical
  obtain ⟨z,a,b,c,rfl,ha,_,hz,rfl⟩ := hx
  let F := (reducedFormsOfDiscriminant (discrim a b c)).filter
    (fun q => Prim q.1 q.2.1 q.2.2)
  have spec (q : ↥F) : (IsGaussReduced q.1.1 q.1.2.1 q.1.2.2 ∧
      discrim q.1.1 q.1.2.1 q.1.2.2 = discrim a b c) ∧ Prim q.1.1 q.1.2.1 q.1.2.2 :=
    (Finset.mem_filter.mp q.property).imp_left mem_reducedForms.mp
  choose t ht using fun q : ↥F => same_disc_root hz ha (spec q).1.1.pos (spec q).1.2
  let f := fun q : ↥F => jFunction (t q)
  have hinj : Function.Injective f := by
    intro q r e
    apply Subtype.ext
    apply eq_of_equiv_of_reduced (spec q).1.1 (spec r).1.1
    exact (properlyEquivalent_iff_exists_smul (spec q).2 (spec r).2 (spec q).1.1.pos
      (spec r).1.1.pos (spec q).1.1.discrim_neg (ht q) (ht r)).mpr
      ((jFunction_eq_iff _ _).mp e)
  refine ⟨Finset.univ.image f, ?_, fun y => ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    rfl
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨t q,_,_,_,rfl,(spec q).1.1.pos,(spec q).2,ht q,(spec q).1.2⟩
  · rintro ⟨w,A,B,C,rfl,hA,hp,hw,hd⟩
    obtain ⟨q,he,hq⟩ := exists_reduced (A,B,C) hA (hw.neg_disc hA.ne')
    let Q : ↥F := ⟨q, Finset.mem_filter.mpr ⟨mem_reducedForms.mpr
      ⟨hq, he.discrim_eq.trans hd⟩, he.gcd_eq_one hp⟩⟩
    refine ⟨Q, Eq.symm ((jFunction_eq_iff _ _).mpr ?_)⟩
    exact (properlyEquivalent_iff_exists_smul (f := (A,B,C)) (g := q) hp (spec Q).2
      hA hq.pos (hw.neg_disc hA.ne') hw (ht Q)).mp he

private lemma extend {F : Type} [Field F] [Countable F] (f g : F →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = g x :=
  IsAlgClosed.exists_ringEquiv_comp_eq_of_countable
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) f g

private lemma CM.integral {D : ℤ} {x : ℂ} (hx : CM D x) : IsIntegral ℚ x := by
  rw [← isAlgebraic_iff_isIntegral]
  by_contra ht
  change Transcendental ℚ x at ht
  let K := FractionRing ℚ[X]
  let i := algebraMap ℚ[X] K
  have instLocalAuto3 : Countable ℚ[X] := Function.Injective.countable
    (f := fun p : ℚ[X] => AddMonoidAlgebra.coeff p)
    (by intro x y h; ext i; exact DFunLike.congr_fun h i)
  have instLocalAuto4 : Countable K := by
    refine Function.Surjective.countable (f := fun p : ℚ[X] × ℚ[X] => i p.1 / i p.2) ?_
    intro y
    obtain ⟨p,q,-,rfl⟩ := IsFractionRing.div_surjective ℚ[X] y
    exact ⟨(p,q),rfl⟩
  have emb (y : ℂ) (hy : Transcendental ℚ y) : ∃ f : K →+* ℂ, f (i X) = y := by
    have e : Function.Injective (aeval y : ℚ[X] →ₐ[ℚ] ℂ).toRingHom :=
      transcendental_iff_injective.mp hy
    refine ⟨IsFractionRing.lift e, ?_⟩
    rw [IsFractionRing.lift_algebraMap]
    exact aeval_X y
  obtain ⟨f,hf⟩ := emb x ht
  obtain ⟨S,-,hS⟩ := cm_set hx
  have hm (n : ℕ) : x + n ∈ S := by
    have hn : Transcendental ℚ (x+n) := by
      intro h
      apply ht
      simpa using h.sub (isAlgebraic_algebraMap (x := (n : ℚ)))
    obtain ⟨g,hg⟩ := emb _ hn
    obtain ⟨σ,hσ⟩ := extend f g
    rw [← hg, ← hσ, hf, hS]
    exact hx.map σ
  exact Set.infinite_range_of_injective (f := fun n : ℕ => x+n)
    (fun m n h => Nat.cast_injective (R := ℂ) (add_left_cancel h))
    (S.finite_toSet.subset (Set.range_subset_iff.mpr hm))



private lemma root_cm {D : ℤ} {x y : ℂ} (hx : CM D x)
    (hy : aeval y (minpoly ℚ x) = 0) : CM D y := by
  have : Fact (Irreducible (minpoly ℚ x)) := ⟨minpoly.irreducible hx.integral⟩
  have instLocalAuto5 : Countable ℚ[X] := Function.Injective.countable
    (f := fun p : ℚ[X] => AddMonoidAlgebra.coeff p)
    (by intro a b h; ext i; exact DFunLike.congr_fun h i)
  have instLocalAuto6 : Countable (AdjoinRoot (minpoly ℚ x)) :=
    Function.Surjective.countable (AdjoinRoot.mk_surjective)
  rw [aeval_def] at hy
  have he := minpoly.aeval ℚ x
  rw [aeval_def] at he
  obtain ⟨σ,hσ⟩ := extend (AdjoinRoot.lift _ x he) (AdjoinRoot.lift _ y hy)
  have e := hσ (AdjoinRoot.root (minpoly ℚ x))
  rw [AdjoinRoot.lift_root, AdjoinRoot.lift_root] at e
  exact e ▸ hx.map σ


private lemma value_char (p : ℕ) [Fact p.Prime] (P : ModularPolynomialData p)
    {K : Type} [CommRing K] [CharP K p] (x y : K) :
    value P.Φ x y = (x^p - y) * (x - y^p) := by
  let φ := eval₂RingHom (ZMod.castHom (dvd_refl p) K) x
  have e : eval₂RingHom (Int.castRingHom K) x =
      φ.comp (mapRingHom (Int.castRingHom (ZMod p))) := by
    apply Polynomial.ringHom_ext <;> simp [φ]
  rw [value, e, ← Polynomial.map_map, P.map_zmod_eq]
  simp [φ]

private lemma map_aeval_int {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : ℤ[X]) (x : R) : φ (aeval x f) = aeval (φ x) f := by
  let ψ : R →ₐ[ℤ] S := { φ with commutes' := fun n => by simp }
  exact (aeval_algHom_apply ψ x f).symm

private lemma frob_zero (p : ℕ) [Fact p.Prime] (P : ModularPolynomialData p)
    {K : Type} [CommRing K] [IsDomain K] [CharP K p] (x y : K)
    (h : value P.Φ x y = 0) (f : ℤ[X]) : aeval x f = 0 ↔ aeval y f = 0 := by
  have hh (z : K) : aeval (z^p) f = 0 ↔ aeval z f = 0 := by
    rw [← frobenius_def, ← map_aeval_int, frobenius_def,
      pow_eq_zero_iff (Fact.out : p.Prime).ne_zero]
  rw [value_char, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h
  rcases h with rfl | rfl
  · exact (hh x).symm
  · exact hh y

/-- Algebraic numbers with a denominator prime to p. -/
private noncomputable def goodRing (p : ℕ) (hp : p.Prime) : Subring ℂ where
  carrier := {x | ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ IsIntegral ℤ ((m : ℂ) * x)}
  zero_mem' := ⟨1, (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).not_dvd_one,
    by simpa using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))⟩
  one_mem' := ⟨1, (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).not_dvd_one,
    by simpa using (isIntegral_one : IsIntegral ℤ (1 : ℂ))⟩
  neg_mem' := by
    rintro x ⟨m,hm,hi⟩
    exact ⟨m,hm,by rw [mul_neg]; exact hi.neg⟩
  add_mem' := by
    rintro x y ⟨m,hm,hi⟩ ⟨n,hn,hj⟩
    have ep : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    refine ⟨m*n,fun h => (ep.dvd_or_dvd h).elim hm hn,?_⟩
    have h1 : IsIntegral ℤ (n : ℂ) := isIntegral_algebraMap (x := n)
    have h2 : IsIntegral ℤ (m : ℂ) := isIntegral_algebraMap (x := m)
    rw [Int.cast_mul, show (m : ℂ)*n*(x+y) = n*(m*x)+m*(n*y) by ring]
    exact (h1.mul hi).add (h2.mul hj)
  mul_mem' := by
    rintro x y ⟨m,hm,hi⟩ ⟨n,hn,hj⟩
    have ep : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    refine ⟨m*n,fun h => (ep.dvd_or_dvd h).elim hm hn,?_⟩
    rw [Int.cast_mul, mul_mul_mul_comm]
    exact hi.mul hj

private lemma prime_nonunit (p : ℕ) (hp : p.Prime) : ¬ IsUnit (p : goodRing p hp) := by
  intro hu
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  have e : (p : ℂ) * (u : ℂ) = 1 := by exact_mod_cast congrArg Subtype.val hu
  obtain ⟨m,hm,hi⟩ := u.property
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hr : IsIntegral ℤ ((m : ℚ) / p) := by
    apply (isIntegral_ratCast_iff (K := ℂ)).mp
    push_cast
    rw [show (m : ℂ) / p = m * (u : ℂ) from
      (div_eq_iff hn).mpr (by linear_combination -(m : ℂ)*e)]
    exact hi
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
  change (k : ℚ) = (m : ℚ) / p at hk
  rw [eq_div_iff (by exact_mod_cast hp.ne_zero), mul_comm] at hk
  exact hm ⟨k,by exact_mod_cast hk.symm⟩


private lemma denominators (S : Finset ℂ) (h : ∀ x ∈ S, IsAlgebraic ℚ x) :
    ∃ M : ℤ, M ≠ 0 ∧ ∀ (p : ℕ) (hp : p.Prime), ¬ (p : ℤ) ∣ M →
      ∀ x ∈ S, x ∈ goodRing p hp := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨M,hM,hS⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    obtain ⟨m,hm,hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr
      (h x (Finset.mem_insert_self _ _))).exists_integral_multiple
    refine ⟨m*M,mul_ne_zero hm hM,fun p hp hn y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨m,fun hd => hn (dvd_mul_of_dvd_left hd M),by simpa [zsmul_eq_mul] using hi⟩
    exact hS p hp (fun hd => hn (dvd_mul_of_dvd_right hd m)) y hy

private lemma reflect_zero {R : Subring ℂ} {K : Type} [CommRing K] [Nontrivial K]
    (φ : R →+* K) (f : ℤ[X]) (z : R) (hv : (aeval (z : ℂ) f)⁻¹ ∈ R) :
    aeval (φ z) f = 0 ↔ aeval (z : ℂ) f = 0 := by
  rw [← map_aeval_int φ f z]
  have e : R.subtype (aeval z f) = aeval (z : ℂ) f := map_aeval_int R.subtype f z
  constructor
  · intro he
    by_contra hne
    let v : R := ⟨_,hv⟩
    have em : aeval z f * v = 1 := by
      apply R.subtype_injective
      rw [map_mul, e, map_one]
      exact mul_inv_cancel₀ hne
    have := congrArg φ em
    rw [map_mul, he, zero_mul, map_one] at this
    exact zero_ne_one this
  · intro he
    have h0 : aeval z f = 0 := R.subtype_injective (by rw [e, he, map_zero])
    rw [h0,map_zero]

private lemma good_primes {D : ℤ} {u : ℂ} (hu : CM D u) (f : ℤ[X]) :
    ∃ M : ℤ, M ≠ 0 ∧ ∀ (p : ℕ) (_hp : p.Prime), ¬ (p : ℤ) ∣ M →
      ∀ x y, CM D x → CM D y → ∀ [_hfact : Fact p.Prime] (P : ModularPolynomialData p),
        value P.Φ x y = 0 → (aeval x f = 0 ↔ aeval y f = 0) := by
  classical
  obtain ⟨S,-,hS⟩ := cm_set hu
  let g := fun x : ℂ => (aeval x f)⁻¹
  have alg (x : ℂ) (hx : x ∈ S) := ((hS x).mp hx).integral.isAlgebraic
  have hall : ∀ x ∈ S ∪ S.image g, IsAlgebraic ℚ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact alg x h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    apply IsAlgebraic.inv
    clear hx h
    induction f using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C]
      have hq : IsAlgebraic ℚ (algebraMap ℤ ℂ a) := by
        simpa using (isAlgebraic_algebraMap (A := ℂ) (x := (a : ℚ)))
      exact hq.mul ((alg y hy).pow n)
  obtain ⟨M,hM,hgood⟩ := denominators _ hall
  refine ⟨M,hM,?_⟩
  intro p hp hn x y hx hy hp' P hv
  let R := goodRing p hp
  obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal (Ideal.span {(p : R)})
    (mt Ideal.span_singleton_eq_top.mp (prime_nonunit p hp))
  let φ := Ideal.Quotient.mk I
  have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast φ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp))))
  have mem (z : ℂ) (hz : CM D z) : z ∈ R :=
    hgood p hp hn z (Finset.mem_union_left _ ((hS z).mpr hz))
  have reflZero (z : R) (hz : CM D z) : aeval (φ z) f = 0 ↔ aeval (z : ℂ) f = 0 :=
    reflect_zero φ f z (hgood p hp hn _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem g ((hS _).mpr hz))))
  let X' : R := ⟨x,mem x hx⟩
  let Y' : R := ⟨y,mem y hy⟩
  have h0 : value P.Φ X' Y' = 0 := by
    apply R.subtype_injective
    rw [map_value, map_zero]
    exact hv
  have hv' := congrArg φ h0
  rw [map_value, map_zero] at hv'
  exact (reflZero X' hx).symm.trans ((frob_zero p P _ _ hv' f).trans (reflZero Y' hy))



private lemma prim_of_coprime {D a b c : ℤ} (h : IsCoprime D a)
    (hd : discrim a b c = D) : Prim a b c := by
  have e : Int.gcd a b = 1 := by
    have hu : IsUnit (Int.gcd a b : ℤ) := by
      apply h.isUnit_of_dvd' _ (Int.gcd_dvd_left a b)
      rw [← hd, discrim, sq]
      exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _) _)
    simpa using Int.isUnit_iff_natAbs_eq.mp hu
  simp [Prim, e]

private lemma reach_one {D M : ℤ} {f : ℤ[X]}
    (step : ∀ (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ M → ∀ z : ℍ, CM D (jFunction z) →
      CM D (jFunction (heckeDiagMatrix p • z)) → (aeval (jFunction z) f = 0 ↔
      aeval (jFunction (heckeDiagMatrix p • z)) f = 0))
    (n : ℕ) (hn : 0 < n) (hc : IsCoprime (M * D) (n : ℤ)) (z : ℍ) (b c : ℤ)
    (he : Eqn z n b c) (hd : discrim (n : ℤ) b c = D) :
    ∃ (w : ℍ) (B C : ℤ), Eqn w 1 B C ∧ discrim 1 B C = D ∧
      (aeval (jFunction z) f = 0 ↔ aeval (jFunction w) f = 0) := by
  induction n using Nat.strong_induction_on generalizing z c with
  | ind n ih =>
    by_cases e : n = 1
    · subst n
      exact ⟨z,b,c,by simpa using he,by simpa using hd,Iff.rfl⟩
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd e
    have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    rw [Nat.cast_mul] at hc hd he
    have hpk := hc.of_mul_right_right
    let u := heckeDiagMatrix p • z
    have hu : Eqn u k b (p*c) := by
      unfold Eqn at he ⊢
      unfold u
      rw [coe_heckeDiagMatrix_smul hp.ne_zero]
      push_cast at he ⊢
      linear_combination (p : ℂ) * he
    have hd' : discrim (k : ℤ) b (p*c) = D := by
      unfold discrim at *
      linear_combination hd
    have hm : ¬ (p : ℤ) ∣ M := by
      intro h
      exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp : (p : ℤ).natAbs.Prime)).not_isUnit
        (hc.of_mul_right_left.of_mul_left_left.symm.isUnit_of_dvd h)
    have hu' : CM D (jFunction u) :=
      ⟨u,_,_,_,rfl,by exact_mod_cast hk,prim_of_coprime hpk.of_mul_left_right hd',hu,hd'⟩
    have hz : CM D (jFunction z) :=
      ⟨z,_,_,_,rfl,by rw [← Nat.cast_mul]; exact_mod_cast hn,
        prim_of_coprime hc.of_mul_left_right hd,he,hd⟩
    obtain ⟨w,B,C,hw,hD,iff⟩ := ih k (by nlinarith [hp.one_lt]) hk hpk u _ hu hd'
    exact ⟨w,B,C,hw,hD,(step p hp hm z hz hu').trans iff⟩

private lemma principal {z w : ℍ} {b c B C : ℤ}
    (hz : Eqn z 1 b c) (hw : Eqn w 1 B C) (hd : discrim 1 b c = discrim 1 B C) :
    jFunction z = jFunction w := by
  have ht : (2 : ℤ) ∣ (B-b)^2 := by
    refine ⟨b^2-b*B+2*(C-c), ?_⟩
    unfold discrim at hd
    linear_combination -hd
  obtain ⟨l,hl⟩ := (show Prime (2 : ℤ) by norm_num; exact Nat.prime_two).dvd_of_dvd_pow ht
  have e : B = b + 2*l := by omega
  have ec : C = 1*l^2 + b*l + c := by
    unfold discrim at hd
    rw [e] at hd
    linarith
  have h : ProperlyEquivalent (1,b,c) (1,B,C) := by
    rw [e,ec]
    simpa using properlyEquivalent_translate 1 b c l
  exact (jFunction_eq_iff _ _).mpr ((properlyEquivalent_iff_exists_smul
    (f := (1,b,c)) (g := (1,B,C)) (by simp) (by simp) (by simp) (by simp)
    (hz.neg_disc one_ne_zero) hz hw).mp h)


private lemma cm_vanishing {D : ℤ} {x y : ℂ} (hx : CM D x) (hy : CM D y)
    (f : ℤ[X]) : aeval x f = 0 ↔ aeval y f = 0 := by
  obtain ⟨M,hM,hp⟩ := good_primes hx f
  have step (p : ℕ) (h : p.Prime) (hn : ¬ (p : ℤ) ∣ M) (z : ℍ)
      (hz : CM D (jFunction z)) (hu : CM D (jFunction (heckeDiagMatrix p • z))) :
      aeval (jFunction z) f = 0 ↔ aeval (jFunction (heckeDiagMatrix p • z)) f = 0 := by
    let instLocalAuto2 : Fact p.Prime := ⟨h⟩
    obtain ⟨P,-⟩ := exists_modularPolynomialData_evalSymm p
    exact hp p h hn _ _ hz hu P (diag_zero p P z)
  have reduce (u : ℂ) (hu : CM D u) :
      ∃ (w : ℍ) (B C : ℤ), Eqn w 1 B C ∧ discrim 1 B C = D ∧
        (aeval u f = 0 ↔ aeval (jFunction w) f = 0) := by
    obtain ⟨z,a,b,c,rfl,ha,hg,he,hd⟩ := hu
    have hneg := he.neg_disc ha.ne'
    have hn : M * D ≠ 0 := mul_ne_zero hM (hd ▸ hneg.ne)
    obtain ⟨r,s,hrs,hv⟩ := exists_gcd_eq_one_value hg hn
    obtain ⟨B,C,⟨γ,eq⟩,hD⟩ := exists_properlyEquivalent_fst_eq (a,b,c) hrs
    obtain ⟨-, -, -, hpos, hroot⟩ := substitute_root (f := (a,b,c)) hg ha hneg he γ
    rw [← eq] at hpos hroot
    let v := a*r^2+b*r*s+c*s^2
    change 0 < v at hpos
    have H := reach_one step v.toNat (by omega)
    rw [Int.toNat_of_nonneg hpos.le] at H
    rw [← j_smul γ⁻¹ z]
    exact H (Int.isCoprime_iff_gcd_eq_one.mpr hv) _ B C hroot (hD.trans hd)
  obtain ⟨z,_,_,hz,hz',ex⟩ := reduce x hx
  obtain ⟨w,_,_,hw,hw',ey⟩ := reduce y hy
  rw [ex,ey,principal hz hw (hz'.trans hw'.symm)]

private lemma cm_degree {D : ℤ} {x : ℂ} (hx : CM D x) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {x}) = gaussClassNumber D := by
  classical
  obtain ⟨S,hcard,hS⟩ := cm_set hx
  let P := minpoly ℚ x
  let f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  obtain ⟨b,hb,hf⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  have h0 : (b : ℂ) ≠ 0 := by
    exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have van (y : ℂ) : aeval y f = 0 ↔ aeval y P = 0 := by
    rw [← aeval_map_algebraMap ℚ y f]
    unfold f
    rw [hf, map_zsmul, zsmul_eq_mul, mul_eq_zero, or_iff_right h0]
  have hroot : P.rootSet ℂ = (S : Set ℂ) := by
    ext y
    rw [mem_rootSet, Finset.mem_coe, hS, and_iff_right (minpoly.ne_zero hx.integral)]
    exact ⟨root_cm hx, fun hy => (van y).mp ((cm_vanishing hx hy f).mp
      ((van x).mpr (minpoly.aeval ℚ x)))⟩
  have he : Nat.card (P.rootSet ℂ) = P.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree
      (PerfectField.separable_of_irreducible (minpoly.irreducible hx.integral))
      (IsAlgClosed.splits _)
  rw [hroot] at he
  change Nat.card ↥S = P.natDegree at he
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hcard] at he
  rw [IntermediateField.adjoin.finrank hx.integral]
  exact he.symm


/-- **Degree of a singular modulus.** Let $\tau \in \mathbb{H}$ be imaginary quadratic, with
primitive quadratic equation $a\tau^2 + b\tau + c = 0$, where $a, b, c \in \mathbb{Z}$ and
$\gcd(a, b, c) = 1$, and let $\Delta = b^2 - 4ac$ be the discriminant of the singular modulus
$j(\tau)$. Then
$$[\mathbb{Q}(j(\tau)) : \mathbb{Q}] = h(\Delta),$$
the class number of discriminant $\Delta$. In particular $j(\tau)$ is algebraic.

Here $j = E_4^3/\Delta$ is `WLight.jFunction`, with $E_4$ the normalized Eisenstein series of
weight $4$ (constant term $1$) and $\Delta = \eta^{24}$ the modular discriminant, so
$j(\tau) = q^{-1} + 744 + 196884\,q + \cdots$ with $q = e^{2\pi i \tau}$. Since $\tau$ is not
real, the equation is genuinely quadratic, $\Delta < 0$ and $\Delta \equiv 0, 1 \pmod 4$. Fowler
defines $h(\Delta)$ as the class number of the imaginary quadratic order of discriminant $\Delta$.
It is stated here as `MetaMathlibExt.gaussClassNumber`, the number of reduced primitive positive
definite binary quadratic forms of discriminant $\Delta$: every class of primitive positive
definite forms contains exactly one reduced form, and these form classes correspond to the proper
ideal classes of the order of discriminant $\Delta$ (D. A. Cox, *Primes of the Form
$x^2 + ny^2$*, 2nd ed., Wiley (2013), Theorems 2.8 and 7.7).

Source: [G. Fowler, *Some uniform effective results on André–Oort for sums of powers in
ℂⁿ* (§2·1, pp. 612–613)][fowler2026andreoort]. -/
public theorem finrank_adjoin_jFunction_eq_gaussClassNumber (τ : ℍ) (a b c : ℤ)
    (hgcd : Int.gcd (Int.gcd a b) c = 1)
    (hτ : (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {WLight.jFunction τ}) =
      MetaMathlibExt.gaussClassNumber (b ^ 2 - 4 * a * c) := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, zero_add] at hτ
    obtain ⟨rfl,rfl⟩ := int_eq_zero_of_mul_add_eq_zero τ.im_pos.ne' hτ
    simp at hgcd
  apply cm_degree
  rcases ha.lt_or_gt with h | h
  · refine ⟨τ,-a,-b,-c,rfl,by omega,by simpa [Prim] using hgcd,?_,?_⟩
    · unfold Eqn
      push_cast
      linear_combination -hτ
    · unfold discrim
      ring
  exact ⟨τ,a,b,c,rfl,h,hgcd,hτ,rfl⟩

end MathlibExt.NumberTheory.SingularModulus
