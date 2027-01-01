/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import MathlibExt.FieldTheory.Hilbertian.SeparableModel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.Polynomial.Div

/-!
# Derivatives of algebraic functions are algebraic

Let `y` be a smooth real function satisfying `S(t, y(t)) = 0` with `S_Y(t, y(t)) ≠ 0`, for a
monic `S` over `ℝ[t]` whose derivative in `Y` is invertible modulo `S` over `ℝ(t)`. Implicit
differentiation writes each derivative of `y` as `A(t, y) / S_Y(t, y) ^ e`, and eliminating `y`
between this and `S(t, y) = 0` (a resultant) gives a nonzero polynomial equation for the derivative.
-/

open Polynomial

namespace MathlibExt.Hilbertian.Internal

/- The coefficientwise derivative in `t` of a polynomial over `ℝ[t]`. -/
private noncomputable def dtPoly (A : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  ∑ i ∈ Finset.range (A.natDegree + 1), C (Polynomial.derivative (A.coeff i)) * X ^ i

private lemma eval_dtPoly (A : Polynomial (Polynomial ℝ)) (s y : ℝ) :
    ((dtPoly A).map (Polynomial.evalRingHom s)).eval y =
      ∑ i ∈ Finset.range (A.natDegree + 1), (Polynomial.derivative (A.coeff i)).eval s * y ^ i := by
  simp [dtPoly, Polynomial.map_sum, Polynomial.eval_finsetSum]

private lemma eval_derivative_bivariate (A : Polynomial (Polynomial ℝ)) (s y : ℝ) :
    (A.derivative.map (Polynomial.evalRingHom s)).eval y =
      ∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).eval s * ((i : ℝ) * y ^ (i - 1)) := by
  rw [← Polynomial.derivative_map]
  have hq : A.map (Polynomial.evalRingHom s) = ∑ i ∈ Finset.range (A.natDegree + 1),
      Polynomial.monomial i ((A.coeff i).eval s) := by
    conv_lhs => rw [(A.map (Polynomial.evalRingHom s)).as_sum_range' (A.natDegree + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    simp [Polynomial.coeff_map]
  rw [hq, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
  ring

/- The chain rule for a polynomial over `ℝ[t]` along a curve `t ↦ (t, f t)`. -/
private lemma hasDerivAt_bivariate (A : Polynomial (Polynomial ℝ)) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (A.map (Polynomial.evalRingHom s)).eval (f s))
      (((dtPoly A).map (Polynomial.evalRingHom t)).eval (f t) +
        (A.derivative.map (Polynomial.evalRingHom t)).eval (f t) * f') t := by
  have hfun : (fun s ↦ (A.map (Polynomial.evalRingHom s)).eval (f s)) =
      fun s ↦ ∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).eval s * f s ^ i :=
    funext fun s ↦ eval_bivariate_sum A s (f s)
  rw [hfun, eval_dtPoly, eval_derivative_bivariate, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((A.coeff i).hasDerivAt t).mul (hf.pow i)
  convert h using 1
  simp only [Pi.pow_apply]
  ring

/- Differentiating the equation for `g 0` and clearing powers of the derivative in `Y`
expresses each `g n` times such a power as a polynomial in `t` and `g 0 t`. -/
theorem exists_derivative_expression (S : Polynomial (Polynomial ℝ)) {T : ℝ} {g : ℕ → ℝ → ℝ}
    (hg : ∀ n : ℕ, ∀ t : ℝ, T < t → HasDerivAt (g n) (g (n + 1) t) t)
    (hS : ∀ t : ℝ, T < t → (S.map (Polynomial.evalRingHom t)).eval (g 0 t) = 0)
    (n : ℕ) :
    ∃ (A : Polynomial (Polynomial ℝ)) (e : ℕ), ∀ t : ℝ, T < t →
      g n t * (S.derivative.map (Polynomial.evalRingHom t)).eval (g 0 t) ^ e =
        (A.map (Polynomial.evalRingHom t)).eval (g 0 t) := by
  have hkey : ∀ t : ℝ, T < t →
      ((dtPoly S).map (Polynomial.evalRingHom t)).eval (g 0 t) +
        (S.derivative.map (Polynomial.evalRingHom t)).eval (g 0 t) * g 1 t = 0 := by
    intro t ht
    have h0 : HasDerivAt (fun s ↦ (S.map (Polynomial.evalRingHom s)).eval (g 0 s)) 0 t := by
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hS s hs
    exact (hasDerivAt_bivariate S (hg 0 t ht)).unique h0
  induction n with
  | zero => exact ⟨X, 0, fun t _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨A, e, hA⟩ := ih
    refine ⟨(dtPoly A * S.derivative - A.derivative * dtPoly S) * S.derivative -
      (e : Polynomial (Polynomial ℝ)) * A *
        (dtPoly S.derivative * S.derivative - S.derivative.derivative * dtPoly S), e + 2,
      fun t ht ↦ ?_⟩
    have hb := hasDerivAt_bivariate S.derivative (hg 0 t ht)
    have ha := hasDerivAt_bivariate A (hg 0 t ht)
    have hlhs := (hg n t ht).mul (hb.pow e)
    have h2 : HasDerivAt (fun s ↦ g n s *
        ((fun s ↦ (S.derivative.map (Polynomial.evalRingHom s)).eval (g 0 s)) ^ e) s)
        (((dtPoly A).map (Polynomial.evalRingHom t)).eval (g 0 t) +
          (A.derivative.map (Polynomial.evalRingHom t)).eval (g 0 t) * g 1 t) t := by
      apply ha.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp only [Pi.pow_apply]
      exact hA s hs
    have heq := hlhs.unique h2
    simp only [Pi.pow_apply, zero_add] at heq
    have hk := hkey t ht
    have hAt := hA t ht
    set b := (S.derivative.map (Polynomial.evalRingHom t)).eval (g 0 t) with hb_def
    have hb1 : (e : ℝ) * b ^ (e - 1) * b = e * b ^ e := by
      cases e with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_natCast]
    rw [← hb_def]
    linear_combination b ^ 2 * heq -
      g n t * b * (((dtPoly S.derivative).map (Polynomial.evalRingHom t)).eval (g 0 t) +
        (S.derivative.derivative.map (Polynomial.evalRingHom t)).eval (g 0 t) * g 1 t) * hb1 -
      (e : ℝ) * b * (((dtPoly S.derivative).map (Polynomial.evalRingHom t)).eval (g 0 t) +
        (S.derivative.derivative.map (Polynomial.evalRingHom t)).eval (g 0 t) * g 1 t) * hAt +
      ((A.derivative.map (Polynomial.evalRingHom t)).eval (g 0 t) * b -
        (e : ℝ) * (A.map (Polynomial.evalRingHom t)).eval (g 0 t) *
          (S.derivative.derivative.map (Polynomial.evalRingHom t)).eval (g 0 t)) * hk

/- The pencil `Z S_Y ^ e - A`, a polynomial in `Y` over `ℝ[t][Z]`. -/
noncomputable def pencilPoly (S A : Polynomial (Polynomial ℝ)) (e : ℕ) :
    Polynomial (Polynomial (Polynomial ℝ)) :=
  C (X : Polynomial (Polynomial ℝ)) * (S.derivative ^ e).map C - A.map C

/- A polynomial whose class modulo `F` is a unit is coprime to `F`. -/
private lemma isCoprime_of_isUnit_mk {F G : Polynomial ℝ} (h : IsUnit (AdjoinRoot.mk F G)) :
    IsCoprime F G := by
  obtain ⟨v, hv⟩ := h.exists_right_inv
  obtain ⟨V', rfl⟩ := AdjoinRoot.mk_surjective v
  have h1 : AdjoinRoot.mk F (G * V') = AdjoinRoot.mk F 1 := by rw [map_mul, map_one, hv]
  obtain ⟨W, hW⟩ := AdjoinRoot.mk_eq_mk.mp h1
  exact ⟨-W, V', by linear_combination hW⟩

/- In an algebra over `ℝ`, `z - u` is a unit when `u` is a root of a polynomial not vanishing
at `z`. -/
private lemma isUnit_sub_of_eval_ne_zero {Q : Type*} [CommRing Q] [Algebra ℝ Q] {u : Q}
    {p : Polynomial ℝ} (hp : Polynomial.aeval u p = 0) {z : ℝ} (hz : p.eval z ≠ 0) :
    IsUnit (algebraMap ℝ Q z - u) := by
  have hdiv := Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C z)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
  have h := congrArg (Polynomial.aeval u) hdiv
  rw [map_add, map_mul, Polynomial.aeval_C, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    hp] at h
  have hu : IsUnit (algebraMap ℝ Q (p.eval z)) := (isUnit_iff_ne_zero.mpr hz).map _
  have e : (algebraMap ℝ Q z - u) *
      Polynomial.aeval u (p /ₘ (Polynomial.X - Polynomial.C z)) =
        algebraMap ℝ Q (p.eval z) := by
    linear_combination -h
  exact isUnit_of_mul_isUnit_left (e ▸ hu)

/- **The eliminant is nonzero.** For a monic `S` whose derivative is
invertible modulo `S` up to a nonzero `d`, the resultant in `Y` of `S` and `Z S_Y ^ e - A` is a
nonzero polynomial in `t` and `Z`: specialize `t` to a non-root `t₀` of `d`, where `S_Y ^ e` is
invertible modulo `S(t₀, Y)`, and `Z` to a value `z₀` that is not an eigenvalue of multiplication by
`A / S_Y ^ e` modulo `S(t₀, Y)`; then the two specialized polynomials are coprime. -/
theorem resultant_pencil_ne_zero (S : Polynomial (Polynomial ℝ)) (hS : S.Monic)
    {d : Polynomial ℝ} (hd : d ≠ 0) {U V : Polynomial (Polynomial ℝ)}
    (hUV : U * S + V * S.derivative = C d) (A : Polynomial (Polynomial ℝ)) (e : ℕ) :
    resultant (S.map C) (pencilPoly S A e) ≠ 0 := by
  classical
  obtain ⟨t₀, ht₀⟩ : ∃ t : ℝ, d.eval t ≠ 0 := by
    by_contra! h
    exact hd (Polynomial.funext fun t ↦ by simp [h t])
  let F : Polynomial ℝ := S.map (Polynomial.evalRingHom t₀)
  have hFm : F.Monic := hS.map _
  have hFdeg : F.natDegree = S.natDegree := hS.natDegree_map _
  let B₁ : Polynomial ℝ := S.derivative.map (Polynomial.evalRingHom t₀)
  let A₀ : Polynomial ℝ := A.map (Polynomial.evalRingHom t₀)
  have hcop₁ : IsCoprime F B₁ := by
    have h := congrArg (Polynomial.map (Polynomial.evalRingHom t₀)) hUV
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at h
    refine ⟨C (d.eval t₀)⁻¹ * U.map (Polynomial.evalRingHom t₀),
      C (d.eval t₀)⁻¹ * V.map (Polynomial.evalRingHom t₀), ?_⟩
    have hc : C (d.eval t₀)⁻¹ * C (Polynomial.evalRingHom t₀ d) = (1 : Polynomial ℝ) := by
      rw [← C_mul, Polynomial.coe_evalRingHom, inv_mul_cancel₀ ht₀, C_1]
    linear_combination C (d.eval t₀)⁻¹ * h + hc
  have hcopB : IsCoprime F (B₁ ^ e) := hcop₁.pow_right
  obtain ⟨a, c, hac⟩ := hcopB
  have hb : IsUnit (AdjoinRoot.mk F (B₁ ^ e)) := by
    refine IsUnit.of_mul_eq_one (AdjoinRoot.mk F c) ?_
    have h := congrArg (AdjoinRoot.mk F) hac
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at h
    rw [mul_comm]
    exact h
  let u : AdjoinRoot F := AdjoinRoot.mk F A₀ * ↑hb.unit⁻¹
  have : Module.Finite ℝ (AdjoinRoot F) := (AdjoinRoot.powerBasis' hFm).finite
  obtain ⟨p, hpm, hpu⟩ := IsIntegral.of_finite ℝ u
  obtain ⟨z₀, hz₀⟩ : ∃ z : ℝ, p.eval z ≠ 0 := by
    by_contra! h
    exact hpm.ne_zero (Polynomial.funext fun z ↦ by simp [h z])
  have hunit := isUnit_sub_of_eval_ne_zero (u := u) (p := p) hpu hz₀
  let φ : Polynomial (Polynomial ℝ) →+* ℝ :=
    (Polynomial.evalRingHom z₀).comp (Polynomial.mapRingHom (Polynomial.evalRingHom t₀))
  have hφC : φ.comp C = Polynomial.evalRingHom t₀ := by
    ext c
    · simp [φ]
    · simp [φ]
  have hG : (pencilPoly S A e).map φ = C z₀ * B₁ ^ e - A₀ := by
    simp only [pencilPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_map, hφC, Polynomial.map_pow, B₁, A₀]
    rw [show φ X = z₀ by simp [φ]]
  have hmk : AdjoinRoot.mk F ((pencilPoly S A e).map φ) =
      (algebraMap ℝ (AdjoinRoot F) z₀ - u) * AdjoinRoot.mk F (B₁ ^ e) := by
    rw [hG, map_sub, map_mul, AdjoinRoot.mk_C, sub_mul]
    congr 1
    simp only [u, mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hcop : IsCoprime F ((pencilPoly S A e).map φ) :=
    isCoprime_of_isUnit_mk (hmk ▸ hunit.mul hb)
  have hres : IsUnit (resultant F ((pencilPoly S A e).map φ)) :=
    (isUnit_resultant_iff_isCoprime hFm).mpr hcop
  intro h0
  have hφres := resultant_map_map (S.map C) (pencilPoly S A e) (S.map C).natDegree
    (pencilPoly S A e).natDegree φ
  rw [show resultant (S.map C) (pencilPoly S A e) = resultant (S.map C) (pencilPoly S A e)
    (S.map C).natDegree (pencilPoly S A e).natDegree from rfl, h0, map_zero,
    Polynomial.map_map, hφC] at hφres
  have hdegC : (S.map (C : Polynomial ℝ →+* Polynomial (Polynomial ℝ))).natDegree = F.natDegree :=
    (Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective _).trans hFdeg.symm
  rw [hdegC] at hφres
  have hle : ((pencilPoly S A e).map φ).natDegree ≤ (pencilPoly S A e).natDegree :=
    Polynomial.natDegree_map_le
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, resultant_add_right_deg _ _ _ _ k le_rfl, hFm.coeff_natDegree, one_pow, one_mul] at hφres
  exact hres.ne_zero hφres

/- **Elimination of the branch** (resultant). For a monic `S` whose derivative is invertible
modulo `S` up to a nonzero `d`, and polynomials `A` and `e`, there is a nonzero `Q` over `ℝ[t]`
with `Q(t, z) = 0` whenever `S(t, y) = 0` and `z S_Y(t, y) ^ e = A(t, y)` for some real `y`: the
resultant in `Y` of `S` and `Z S_Y ^ e - A`, nonzero since `S_Y` is invertible modulo `S`. -/
theorem exists_relation_of_expression (S : Polynomial (Polynomial ℝ)) (hS : S.Monic)
    {d : Polynomial ℝ} (hd : d ≠ 0) {U V : Polynomial (Polynomial ℝ)}
    (hUV : U * S + V * S.derivative = C d) (A : Polynomial (Polynomial ℝ)) (e : ℕ) :
    ∃ Q : Polynomial (Polynomial ℝ), Q ≠ 0 ∧ ∀ t z y : ℝ,
      (S.map (Polynomial.evalRingHom t)).eval y = 0 →
      z * (S.derivative.map (Polynomial.evalRingHom t)).eval y ^ e =
        (A.map (Polynomial.evalRingHom t)).eval y →
      (Q.map (Polynomial.evalRingHom t)).eval z = 0 := by
  by_cases hS0 : S.natDegree = 0
  · refine ⟨1, one_ne_zero, fun t z y hy _ ↦ ?_⟩
    rw [Polynomial.eq_one_of_monic_natDegree_zero hS hS0] at hy
    simp at hy
  refine ⟨resultant (S.map C) (pencilPoly S A e), resultant_pencil_ne_zero S hS hd hUV A e,
    fun t z y hy hz ↦ ?_⟩
  have hdegf : (S.map (C : Polynomial ℝ →+* Polynomial (Polynomial ℝ))).natDegree = S.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective _
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant
    (S.map (C : Polynomial ℝ →+* Polynomial (Polynomial ℝ))) (pencilPoly S A e) le_rfl le_rfl
    (Or.inl (by rw [hdegf]; exact hS0))
  let φ : Polynomial (Polynomial ℝ) →+* ℝ :=
    (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (Polynomial.evalRingHom t))
  have hφ : ∀ Q : Polynomial (Polynomial ℝ), φ Q = (Q.map (Polynomial.evalRingHom t)).eval z :=
    fun Q ↦ rfl
  have hφC : φ.comp C = Polynomial.evalRingHom t := by
    ext c
    · simp [φ]
    · simp [φ]
  have h := congrArg (fun P ↦ (P.map φ).eval y) hpq
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.map_C, Polynomial.eval_C] at h
  have hf : ((S.map (C : Polynomial ℝ →+* Polynomial (Polynomial ℝ))).map φ).eval y = 0 := by
    rw [Polynomial.map_map, hφC]
    exact hy
  have hg : ((pencilPoly S A e).map φ).eval y = 0 := by
    simp only [pencilPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_map, hφC, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.map_pow, Polynomial.eval_pow]
    rw [show φ X = z by simp [φ]]
    rw [hz, sub_self]
  rw [hf, hg, zero_mul, zero_mul, add_zero] at h
  rw [← hφ]
  exact h.symm

/- Let `G` be monic over `ℤ[t]`. For a chain of successive derivatives on `(T, ∞)` whose
initial function takes values among the roots of `G(t, Y)`, each derivative satisfies a
nonzero polynomial equation over `ℝ[t]`. Use the monic radical of `G`, clear powers of its
derivative in `Y`, then eliminate the branch by a resultant. -/
public theorem exists_relation_of_derivChain (G : Polynomial (Polynomial ℤ)) (hmon : G.Monic)
    {T : ℝ}
    {g : ℕ → ℝ → ℝ} (hg : ∀ n : ℕ, ∀ t : ℝ, T < t → HasDerivAt (g n) (g (n + 1) t) t)
    (hroot : ∀ t : ℝ, T < t → ((G.map (Polynomial.mapRingHom (Int.castRingHom ℝ))).map
      (Polynomial.evalRingHom t)).IsRoot (g 0 t)) (n : ℕ) :
    ∃ (Q : Polynomial (Polynomial ℝ)) (T' : ℝ), Q ≠ 0 ∧ T ≤ T' ∧
      ∀ t : ℝ, T' < t → (Q.map (Polynomial.evalRingHom t)).eval (g n t) = 0 := by
  obtain ⟨S, d, U, V, hSm, hd, hUV, _, hGS⟩ := exists_monic_separable_model G hmon
  have hS : ∀ t : ℝ, T < t → (S.map (Polynomial.evalRingHom t)).eval (g 0 t) = 0 :=
    fun t ht ↦ hGS t _ (hroot t ht)
  obtain ⟨A, e, hA⟩ := exists_derivative_expression S hg hS n
  obtain ⟨Q, hQ, hQz⟩ := exists_relation_of_expression S hSm hd hUV A e
  exact ⟨Q, T, hQ, le_rfl, fun t ht ↦ hQz t (g n t) (g 0 t) (hS t ht) (hA t ht)⟩

end MathlibExt.Hilbertian.Internal
