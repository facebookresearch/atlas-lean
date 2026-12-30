/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.LegendrePeriodProduct
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import MathlibExt.AlgebraicGeometry.EllipticCurve.HasseInvariant
public import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul
import MathlibExt.AlgebraicGeometry.EllipticCurve.PointTransport
import MathlibExt.Analysis.WeierstrassParametrizationGroupIsomorphism
import MathlibExt.Analysis.SpecialFunctions.Elliptic.HalfPeriodValues
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# An integral model of complex multiplication in Legendre coordinates

`integral_model` gives polynomial identities over a valuation subring of the complex numbers
for the multiplier constructed in `LegendrePeriodProduct`. Ordering the three nonzero
half-periods makes the Legendre parameter integral. Translates of two of them by elements
of the kernel map under multiplication by the odd norm to points with coordinate zero or
one. The division polynomial identity `mul_coordinate` then gives monic equations for the
coordinates of the translates. In particular, the products giving the numerator and
denominator have integral coefficients. The construction and proofs are derived here.
-/

open Complex Polynomial WeierstrassCurve WeierstrassCurve.Affine Filter Topology
open MathlibExt.Analysis.WeierstrassParametrizationGroupIsomorphismWanted

namespace MetaMathlibExt.LegendrePeriods

noncomputable section

private lemma integral_val (O : ValuationSubring ℂ) {P : O[X]} (hm : P.Monic)
    {x : ℂ} (h : (P.map O.subtype).eval x = 0) : x ∈ O := by
  have hi : IsIntegral O x := ⟨P, hm, by rw [eval₂_eq_eval_map]; exact h⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hy]; exact y.2

/-- If $n(x,y)=(z,w)$ on the smooth affine locus, then $\Phi_n(x)=z\Psi_n^2(x)$. -/
public lemma mul_coordinate {K : Type*} [Field K] [DecidableEq K] (E : WeierstrassCurve K)
    {x y z w : K} {h : E.toAffine.Nonsingular x y} {g : E.toAffine.Nonsingular z w}
    (n : ℤ) (he : n • Point.some x y h = Point.some z w g) :
    (E.Φ n).eval x = z * (E.ΨSq n).eval x := by
  have hq := (E.zsmul_eq_smulEval h n).symm
  rw [← Jacobian.Point.toAffineAddEquiv_symm_apply, ← map_zsmul, he,
    Jacobian.Point.toAffineAddEquiv_symm_apply] at hq
  have hx := Jacobian.X_eq_of_equiv (P := E.smulEval x y n) (Q := ![z, w, 1])
    (Quotient.exact hq)
  change (E.φ n).evalEval x y * (1 : K) ^ 2 = z * (E.ψ n).evalEval x y ^ 2 at hx
  rwa [one_pow, mul_one, E.evalEval_φ h.left, E.evalEval_ψ_sq h.left] at hx

private lemma integral_preimage {O : ValuationSubring ℂ} (t r : O) {x y w : ℂ}
    {h : (legendreCurve (t : ℂ)).toAffine.Nonsingular x y}
    {g : (legendreCurve (t : ℂ)).toAffine.Nonsingular (r : ℂ) w}
    {q : ℕ} (hq : 0 < q) (he : (q : ℤ) • Point.some x y h = Point.some _ w g) : x ∈ O := by
  let E := legendreCurve t
  have hmon : (E.Φ (q : ℤ)).Monic := E.leadingCoeff_Φ _
  have hdeg : (C r * E.ΨSq (q : ℤ)).degree < (E.Φ (q : ℤ)).degree := by
    apply degree_lt_degree
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    apply lt_of_le_of_lt (E.natDegree_ΨSq_le _)
    rw [E.natDegree_Φ, Int.natAbs_natCast]; exact Nat.sub_lt (by positivity) one_pos
  apply integral_val O (hmon.sub_of_left hdeg)
  have hm : E.map O.subtype = legendreCurve (t : ℂ) := by
    simp [E, legendreCurve, WeierstrassCurve.map]
  rw [Polynomial.map_sub, Polynomial.map_mul, map_C, ← map_Φ, ← map_ΨSq, hm,
    eval_sub, eval_mul, eval_C, sub_eq_zero]
  exact mul_coordinate _ _ he

private structure Marking (L : PeriodPair) (O : ValuationSubring ℂ) where
  u : ℂ
  w : ℂ
  a : ℂ
  u0 : u ∉ L.lattice
  w0 : w ∉ L.lattice
  a0 : a ∉ L.lattice
  u2 : 2 * u ∈ L.lattice
  w2 : 2 * w ∈ L.lattice
  a2 : 2 * a ∈ L.lattice
  wu : L.weierstrassP w ≠ L.weierstrassP u
  au : L.weierstrassP a ≠ L.weierstrassP u
  aw : L.weierstrassP a ≠ L.weierstrassP w
  integral : (L.weierstrassP a - L.weierstrassP u) / (L.weierstrassP w - L.weierstrassP u) ∈ O

private lemma marking_exists (L : PeriodPair) (O : ValuationSubring ℂ) :
    Nonempty (Marking L O) := by
  let u := L.ω₁ / 2
  let w := L.ω₂ / 2
  let a := (L.ω₁ + L.ω₂) / 2
  have hu : u ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hw : w ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have ha : a ∉ L.lattice := (L.half_period_values a (by simp [a])).1
  have hu2 : 2 * u ∈ L.lattice := by
    dsimp [u]; rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₁_mem_lattice
  have hw2 : 2 * w ∈ L.lattice := by
    dsimp [w]; rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice
  have ha2 : 2 * a ∈ L.lattice := by
    dsimp [a]; rw [mul_div_cancel₀ _ two_ne_zero]; exact add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  have hw' : L.weierstrassP w ≠ L.weierstrassP u := by
    rw [Ne, L.weierstrassP_eq_weierstrassP_iff hw hu]
    rintro (h | h)
    · apply ha; rw [show a = u - w + 2 * w by unfold a u w; ring]; exact add_mem h hw2
    · apply ha; rw [show a = u + w by unfold a u w; ring]; exact h
  have hne {z z' : ℂ} (hz : z ∉ L.lattice) (hz' : z' ∉ L.lattice)
      (h2 : 2 * z ∈ L.lattice) (he : a = z + z') : L.weierstrassP a ≠ L.weierstrassP z := by
    rw [Ne, L.weierstrassP_eq_weierstrassP_iff ha hz]
    rintro (h | h)
    · exact hz' (by rw [he] at h; simpa using h)
    · apply hz'; rw [show z' = z + a - 2 * z by rw [he]; ring]; exact sub_mem h h2
  have hau := hne hu hw hu2 (by unfold a u w; ring)
  have haw := hne hw hu hw2 (by unfold a u w; ring)
  rcases O.mem_or_inv_mem ((L.weierstrassP a - L.weierstrassP u) /
      (L.weierstrassP w - L.weierstrassP u)) with h | h
  · exact ⟨⟨u, w, a, hu, hw, ha, hu2, hw2, ha2, hw', hau, haw, h⟩⟩
  · rw [inv_div] at h
    exact ⟨⟨u, a, w, hu, ha, hw, hu2, ha2, hw2, hau, hw', haw.symm, h⟩⟩

namespace Marking

variable {L : PeriodPair} {O : ValuationSubring ℂ} (M : Marking L O)

private def r := L.weierstrassP M.u
private def s := L.weierstrassP M.w - M.r
private def x (z : ℂ) := (L.weierstrassP z - M.r) / M.s
private def t : O := ⟨M.x M.a, M.integral⟩

private lemma sn : M.s ≠ 0 := sub_ne_zero.mpr M.wu
private lemma tn : M.t ≠ 0 := by
  intro h
  have he : M.x M.a = 0 := congrArg O.subtype h
  exact div_ne_zero (sub_ne_zero.mpr M.au) M.sn he
private lemma t1 : M.t ≠ 1 := by
  intro h
  have he : (L.weierstrassP M.a - M.r) / M.s = 1 := congrArg O.subtype h
  exact M.aw (sub_left_inj.mp ((div_eq_one_iff_eq M.sn).mp he))
private lemma xu : M.x M.u = 0 := by simp [x, r]
private lemma xw : M.x M.w = 1 := div_self M.sn
private lemma scale (z : ℂ) : M.r + M.s * M.x z = L.weierstrassP z := by
  rw [x, mul_div_cancel₀ _ M.sn, add_sub_cancel]

private lemma cubic_root {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∈ L.lattice) :
    4 * L.weierstrassP z ^ 3 - L.g₂ * L.weierstrassP z - L.g₃ = 0 := by
  rw [← L.derivWeierstrassP_sq z hz, (L.derivWeierstrassP_eq_zero_iff hz).mpr h2]
  simp

private lemma coeffs : 3 * M.r = -M.s * (1 + (M.t : ℂ)) ∧
    12 * M.r ^ 2 - L.g₂ = 4 * M.s ^ 2 * (M.t : ℂ) := by
  have hr := cubic_root M.u0 M.u2
  change 4 * M.r ^ 3 - L.g₂ * M.r - L.g₃ = 0 at hr
  have e (z : ℂ) (hz : z ∉ L.lattice) (h2 : 2 * z ∈ L.lattice) (hne : M.x z ≠ 0) :
      12 * M.r ^ 2 - L.g₂ + 12 * M.r * M.s * M.x z + 4 * M.s ^ 2 * M.x z ^ 2 = 0 := by
    have h := cubic_root hz h2
    rw [← M.scale z] at h
    apply mul_left_cancel₀ (mul_ne_zero M.sn hne)
    linear_combination h - hr
  have h₁ := e _ M.w0 M.w2 (by rw [M.xw]; exact one_ne_zero)
  rw [M.xw] at h₁
  have h₂ := e _ M.a0 M.a2 (by exact div_ne_zero (sub_ne_zero.mpr M.au) M.sn)
  change 12 * M.r ^ 2 - L.g₂ + 12 * M.r * M.s * (M.t : ℂ) +
    4 * M.s ^ 2 * (M.t : ℂ) ^ 2 = 0 at h₂
  have hn : (M.t : ℂ) ≠ 1 := fun h ↦ M.t1 (Subtype.ext h)
  have ha : 3 * M.r = -M.s * (1 + (M.t : ℂ)) := by
    apply mul_left_cancel₀ (mul_ne_zero M.sn (sub_ne_zero.mpr hn))
    linear_combination h₂ / 4 - h₁ / 4
  refine ⟨ha, ?_⟩
  linear_combination h₁ - 4 * M.s * ha

private lemma derivative_sq (z : ℂ) (hz : z ∉ L.lattice) : L.derivWeierstrassP z ^ 2 =
    4 * (L.weierstrassP z - M.r) * (L.weierstrassP z - M.r - M.s) *
      (L.weierstrassP z - M.r - M.s * (M.t : ℂ)) := by
  rw [L.derivWeierstrassP_sq _ hz]
  have hr := cubic_root M.u0 M.u2
  change 4 * M.r ^ 3 - L.g₂ * M.r - L.g₃ = 0 at hr
  linear_combination hr + (L.weierstrassP z - M.r) * M.coeffs.2 +
    4 * (L.weierstrassP z - M.r) ^ 2 * M.coeffs.1

private lemma change_exists : ∃ C : VariableChange ℂ, C • L.weierstrassCurve =
    legendreCurve (M.t : ℂ) ∧ (C.u : ℂ) ^ 2 = M.s ∧ C.r = M.r := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq M.s (n := 2) two_pos
  have hu0 : u ≠ 0 := by intro h; exact M.sn (by rw [← hu, h]; simp)
  let C : VariableChange ℂ := ⟨Units.mk0 u hu0, M.r, 0, 0⟩
  refine ⟨C, ?_, hu, rfl⟩
  have hcoe : (↑C.u⁻¹ : ℂ) = u⁻¹ := by simp [C]
  have hr := cubic_root M.u0 M.u2
  change 4 * M.r ^ 3 - L.g₂ * M.r - L.g₃ = 0 at hr
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, hcoe, PeriodPair.weierstrassCurve,
    legendreCurve, C] <;> simp only [mul_zero, sub_zero, add_zero, zero_add,
      zero_pow two_ne_zero]
  · rw [inv_pow, hu, M.coeffs.1]; field_simp [M.sn]
  · rw [inv_pow, show u ^ 4 = M.s ^ 2 by rw [← hu]; ring]
    field_simp [M.sn]; linear_combination M.coeffs.2
  · rw [show -L.g₃ / 4 + M.r * (-L.g₂ / 4) + M.r ^ 3 = 0 by linear_combination hr / 4,
      mul_zero]

private lemma integral_translate {q : ℕ} (hq : Odd q) {z v : ℂ} (hz : z ∉ L.lattice)
    (hz2 : 2 * z ∈ L.lattice) (hi : M.x z ∈ O) (hv : (q : ℂ) * v ∈ L.lattice)
    (hzv : z + v ∉ L.lattice) : M.x (z + v) ∈ O := by
  classical
  obtain ⟨V, hV, hVs, hVr⟩ := M.change_exists
  obtain ⟨_, f, h0, hf, hadd, _⟩ := weierstrass_parametrization_group_isomorphism L
  let F : ℂ →+ L.weierstrassCurve.toAffine.Point :=
    ⟨⟨f, h0 0 (zero_mem _)⟩, hadd⟩
  let e := (Point.variableChangeAddEquiv V L.weierstrassCurve).symm.trans
    (pointAddEquivOfEq hV)
  have hpoint (a : ℂ) (ha : a ∉ L.lattice) :
      ∃ (y : ℂ) (h : (legendreCurve (M.t : ℂ)).toAffine.Nonsingular (M.x a) y),
        e (F a) = Point.some (M.x a) y h := by
    obtain ⟨h, he⟩ := hf a ha
    change F a = _ at he
    rw [he]
    simp only [e, AddEquiv.trans_apply, Point.variableChangeAddEquiv_symm_some,
      pointAddEquivOfEq_some]
    let p := (L.weierstrassP a, L.derivWeierstrassP a / 2)
    have heq : (V⁻¹.mapAffineCoordinates p).1 = M.x a := by
      have hh := congrArg Prod.fst (V.mapAffineCoordinates_apply_inv p)
      change (V.u : ℂ) ^ 2 * (V⁻¹.mapAffineCoordinates p).1 + V.r = L.weierstrassP a at hh
      rw [hVs, hVr] at hh
      exact (eq_div_iff M.sn).mpr (by linear_combination hh)
    rw [← heq]
    have witness {r s : ℂ} (g : (legendreCurve (M.t : ℂ)).toAffine.Nonsingular r s) :
        ∃ (y : ℂ) (h : (legendreCurve (M.t : ℂ)).toAffine.Nonsingular r y),
          Point.some r s g = Point.some r y h := ⟨s, g, rfl⟩
    exact witness _
  have hqz : (q : ℤ) • e (F (z + v)) = e (F z) := by
    rw [← map_zsmul, ← map_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_add, map_add,
      show F ((q : ℂ) * v) = 0 from h0 _ hv, add_zero]
    obtain ⟨m, hm⟩ := hq
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_mul, one_mul,
      mul_comm (2 : ℂ) (m : ℂ), mul_assoc, map_add, ← nsmul_eq_mul m (2 * z), map_nsmul,
      show F (2 * z) = 0 from h0 _ hz2,
      nsmul_zero, zero_add]
  obtain ⟨y, h, hP⟩ := hpoint _ hzv
  obtain ⟨w, g, hQ⟩ := hpoint _ hz
  rw [hP, hQ] at hqz
  exact integral_preimage M.t ⟨M.x z, hi⟩ (h := h) (g := g) (q := q) hq.pos hqz

private lemma fixes_third {N D : ℂ[X]} {b : ℂ}
    (hfix : b * M.a - M.a ∈ L.lattice)
    (he : ∀ᶠ z in 𝓝[≠] M.a, N.eval (M.x z) = M.x (b * z) * D.eval (M.x z)) :
    N.eval (M.t : ℂ) = (M.t : ℂ) * D.eval (M.t : ℂ) := by
  have ha : b * M.a ∉ L.lattice := fun h ↦ M.a0 (by simpa using sub_mem h hfix)
  have hc (z : ℂ) (hz : z ∉ L.lattice) : ContinuousAt M.x z :=
    ((L.analyticOnNhd_weierstrassP z hz).continuousAt.sub continuousAt_const).div_const _
  have h₁ := (N.continuousAt.comp (hc _ M.a0)).continuousWithinAt (s := {M.a}ᶜ)
  have h₂ := (((hc _ ha).comp (show ContinuousAt (b * ·) M.a by fun_prop)).mul
    (D.continuousAt.comp (hc _ M.a0))).continuousWithinAt (s := {M.a}ᶜ)
  have heq := tendsto_nhds_unique_of_eventuallyEq h₁.tendsto h₂.tendsto he
  have ha' : M.x (b * M.a) = M.x M.a := by
    have h := L.weierstrassP_add_coe M.a ⟨_, hfix⟩
    change L.weierstrassP (M.a + (b * M.a - M.a)) = _ at h
    rw [add_sub_cancel] at h
    rw [x, x, h]
  change N.eval (M.x M.a) = M.x (b * M.a) * D.eval (M.x M.a) at heq
  rw [ha'] at heq
  exact heq

end Marking

private lemma degree_product {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (a : Fin d → R) (r : R) :
    let N := (X - C r) * (∏ i : Fin d, (X - C (a i))) ^ 2
    N.Monic ∧ N.natDegree = 2 * d + 1 := by
  let P := ∏ i : Fin d, (X - C (a i))
  have hP : P.Monic := monic_prod_X_sub_C a _
  have hdeg : P.natDegree = d := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp
  refine ⟨(monic_X_sub_C _).mul (hP.pow _), ?_⟩
  change ((X - C r) * P ^ 2).natDegree = _
  rw [natDegree_mul (X_sub_C_ne_zero _) (pow_ne_zero _ hP.ne_zero), natDegree_X_sub_C,
    natDegree_pow, hdeg, add_comm]

private lemma difference_degree {R : Type*} [CommRing R] {N U : R[X]}
    {q : ℕ} (hq : 0 < q) (hm : N.Monic) (hn : N.natDegree = q) (hu : U.Monic)
    (hd : U.natDegree = q) : (N - U).natDegree < q := by
  have hle := natDegree_sub_le N U
  rw [hn, hd, max_self] at hle
  by_contra! hge
  have hg := le_antisymm hle hge
  have hnz : N - U ≠ 0 := ne_zero_of_natDegree_gt (hq.trans_eq hg.symm)
  apply leadingCoeff_ne_zero.mpr hnz
  rw [← coeff_natDegree, hg, coeff_sub, show N.coeff q = 1 by rw [← hn]; exact hm.coeff_natDegree,
    show U.coeff q = 1 by rw [← hd]; exact hu.coeff_natDegree, sub_self]

private lemma fixed_cubic {R : Type*} [CommRing R] [IsDomain R] {N D : R[X]} {t : R}
    (ht : t ≠ 0) (ht' : t ≠ 1) (h₀ : N.eval 0 = 0) (h₁ : N.eval 1 = D.eval 1)
    (h₂ : N.eval t = t * D.eval t) : X * (X - 1) * (X - C t) ∣ N - X * D := by
  have hd : X ∣ N - X * D := by rw [X_dvd_iff]; simp [coeff_zero_eq_eval_zero, h₀]
  obtain ⟨P, hP⟩ := hd
  have hd' : X - 1 ∣ P := by
    have h := congrArg (eval 1) hP
    rw [← C_1, dvd_iff_isRoot, IsRoot]
    simpa [h₁] using h.symm
  obtain ⟨Q, hQ⟩ := hd'
  have hd'' : X - C t ∣ Q := by
    rw [dvd_iff_isRoot, IsRoot]
    have h := congrArg (eval t) hP
    simp only [eval_sub, eval_mul, eval_X, hQ, h₂, sub_self, eval_one] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left ht)).resolve_left
      (sub_ne_zero.mpr ht')
  rw [hP, hQ, ← mul_assoc]
  exact mul_dvd_mul_left _ hd''

/-- The given multiplier has an integral Legendre model with $\deg D < \deg N = q$. -/
public theorem integral_model (O : ValuationSubring ℂ) (b : O) {q d : ℕ} {k : ℤ}
    (hq : q = 2 * d + 1) (hbim : (b : ℂ).im ≠ 0)
    (he : (b : ℂ) ^ 2 - ((q : ℂ) + 1 - 4 * k) * b + q = 0) :
    ∃ (t : O) (N D : O[X]), N.Monic ∧ N.natDegree = q ∧ D.natDegree < q ∧
      (∃ A : O[X], N = X * A ^ 2) ∧ (∃ B : O[X], N - D = (X - 1) * B ^ 2) ∧
      X * (X - 1) * (X - C t) ∣ N - X * D ∧
      (derivative N * D - N * derivative D) ^ 2 * (X * (X - 1) * (X - C t)) =
        C (b ^ 2) * (N * (N - D) * (N - C t * D) * D) := by
  classical
  obtain ⟨L, v, hb, hfix, hv, hf⟩ := multiplier_lattice hq hbim he
  obtain ⟨M⟩ := marking_exists L O
  have hb0 : (b : ℂ) ≠ 0 := by intro h; exact hbim (by rw [h]; rfl)
  have htrans {z : ℂ} (hz : z ∉ L.lattice) (hz2 : 2 * z ∈ L.lattice)
      (hi : M.x z ∈ O) (i : Fin d) : M.x (z + v i) ∈ O := by
    apply M.integral_translate (show Odd q from ⟨d, hq⟩) hz hz2 hi (hv i).2.2
    intro h
    have ht := sub_mem (sub_mem (hb _ h) (hv i).2.1) (hfix z hz2)
    rw [mul_add, add_sub_cancel_right, sub_sub_cancel] at ht
    exact hz ht
  let a (i : Fin d) : O := ⟨_, htrans M.u0 M.u2 (by simp [M.xu]) i⟩
  let c (i : Fin d) : O := ⟨_, htrans M.w0 M.w2 (by simp [M.xw]) i⟩
  let A := ∏ i : Fin d, (X - C (a i))
  let B := ∏ i : Fin d, (X - C (c i))
  let N := X * A ^ 2
  let U := (X - 1) * B ^ 2
  let D := N - U
  have hN : N.Monic ∧ N.natDegree = q := by simpa [N, A, hq] using degree_product a 0
  have hU : U.Monic ∧ U.natDegree = q := by simpa [U, B, hq] using degree_product c 1
  refine ⟨M.t, N, D, hN.1, hN.2, difference_degree (by omega) hN.1 hN.2 hU.1 hU.2,
    ⟨A, rfl⟩, ⟨B, sub_sub_cancel _ _⟩, ?_, ?_⟩
  all_goals
    have hprod : ∀ r : ℂ, ∀ᶠ z in 𝓝[≠] r,
        (N.map O.subtype).eval (M.x z) = M.x (b * z) * (D.map O.subtype).eval (M.x z) := by
      have hh := legendre_product v hb0 hb hfix (fun i ↦ ⟨(hv i).1, (hv i).2.1⟩) hf
        M.u0 M.u2 M.w0 M.w2 M.x M.s M.sn (by
          intro z w
          linear_combination -(M.scale z) + M.scale w) M.xu M.xw
      simpa only [D, N, U, A, B, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_one, Polynomial.map_prod, map_X, map_C, a, c] using! hh
  · apply fixed_cubic M.tn M.t1 (by simp [N]) (by simp [D, U])
    apply O.subtype_injective
    rw [map_mul, ← eval_map_apply, ← eval_map_apply]
    exact M.fixes_third (hfix _ M.a2) (hprod _)
  · apply Polynomial.map_injective O.subtype O.subtype_injective
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      map_X, map_C, ← derivative_map, map_pow]
    rw [← C_pow]
    exact legendre_differential L hb0 M.sn M.derivative_sq (hprod 0)

end
end MetaMathlibExt.LegendrePeriods
