/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.FixedPointNumerics
public import MathlibExt.Analysis.Ramanujan.Chudnovsky.ModularEquation
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The value `j(τ') = -640320³`

`(U*, V*) = (𝔣(τ*)², 𝔣(41τ*)²)` is a zero of `F(u, v) = (P(u, v), u¹²(v¹² - 16)³ - v¹²(u¹² - 16)³)`
(`P41_weberF_sq`, Weber's identity, `kleinJ_tauStar`). So is `(-u₀, -v₀)` for the real root
`u₀` and the root `v₀` (`Im v₀ < 0`) of `cubic` (`P41_of_cubic`, `P41_neg`). Both lie in the
polydisc of radius `10⁻¹²` around the rational centre of `FixedPointNumerics`. On it, each
component of `F` differs from its linearization at the centre by at most an explicit multiple
of the radius (mean value inequality, with crude bounds on the second partial derivatives),
and the Jacobian at the centre, computed exactly in the Gaussian integers, is far from singular.
So `F` is injective there. Therefore `U* = -u₀`, `V* = -v₀`, and `weber_R_of_cubic` gives
`j(τ') = -640320³`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex
open scoped Real

noncomputable section

namespace FixedPointCert

open MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.PolyCert

/-! ### Polynomial lists over `ℂ`: derivatives, crude bounds, linearization -/

/- Evaluation commutes with ring homomorphisms. -/
private theorem evalM_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (L : List Mono) (u v : R) : f (evalM L u v) = evalM L (f u) (f v) := by
  induction L with
  | nil => simp [evalM]
  | cons m L ih => simp [evalM_cons, ih]

/- The formal partials are the complex partial derivatives (first variable). -/
private theorem hasDerivAt_evalM_fst (L : List Mono) (u v : ℂ) :
    HasDerivAt (fun x => evalM L x v) (evalM (dU L) u v) u := by
  induction L with
  | nil => simpa [evalM, dU] using hasDerivAt_const u (0 : ℂ)
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    have h1 : HasDerivAt (fun x => (c : ℂ) * x ^ i * v ^ j)
        ((c : ℂ) * (i * u ^ (i - 1)) * v ^ j) u :=
      ((hasDerivAt_pow i u).const_mul (c : ℂ)).mul_const _
    have hf : (fun x => evalM ((c, i, j) :: L) x v) =
        (fun x => (c : ℂ) * x ^ i * v ^ j) + fun x => evalM L x v := by
      funext x; simp [evalM_cons]
    rw [hf]
    convert h1.add ih using 1
    have hU : dU ((c, i, j) :: L) = (c * i, i - 1, j) :: dU L := rfl
    rw [hU, evalM_cons]; push_cast; ring

/- The formal partials are the complex partial derivatives (second variable). -/
private theorem hasDerivAt_evalM_snd (L : List Mono) (u v : ℂ) :
    HasDerivAt (fun y => evalM L u y) (evalM (dV L) u v) v := by
  induction L with
  | nil => simpa [evalM, dV] using hasDerivAt_const v (0 : ℂ)
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    have h1 : HasDerivAt (fun y => (c : ℂ) * u ^ i * y ^ j)
        ((c : ℂ) * u ^ i * (j * v ^ (j - 1))) v :=
      (hasDerivAt_pow j v).const_mul _
    have hf : (fun y => evalM ((c, i, j) :: L) u y) =
        (fun y => (c : ℂ) * u ^ i * y ^ j) + fun y => evalM L u y := by
      funext y; simp [evalM_cons]
    rw [hf]
    convert h1.add ih using 1
    have hV : dV ((c, i, j) :: L) = (c * j, i, j - 1) :: dV L := rfl
    rw [hV, evalM_cons]; push_cast; ring

/- The list with absolute values of the coefficients. -/
private def labs (L : List Mono) : List Mono := L.map fun m => (|m.1|, m.2)

/- Crude bound: $|f(u, v)| \le \sum |c|\, M_u^i M_v^j$ for $|u| \le M_u$, $|v| \le M_v$. -/
private theorem norm_evalM_le (L : List Mono) {u v : ℂ} {Mu Mv : ℝ} (hu : ‖u‖ ≤ Mu)
    (hv : ‖v‖ ≤ Mv) : ‖evalM L u v‖ ≤ evalM (labs L) Mu Mv := by
  induction L with
  | nil => simp [evalM, labs]
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    have hl : labs ((c, i, j) :: L) = (|c|, i, j) :: labs L := rfl
    rw [hl, evalM_cons, evalM_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_intCast, Int.cast_abs]
    have h0u : 0 ≤ Mu := (norm_nonneg u).trans hu
    have h0v : 0 ≤ Mv := (norm_nonneg v).trans hv
    dsimp only
    gcongr

/- The mean value inequality on a closed disc. -/
private theorem norm_sub_le_of_deriv {g g' : ℂ → ℂ} {c : ℂ} {r C : ℝ}
    (hg : ∀ x, ‖x - c‖ ≤ r → HasDerivAt g (g' x) x)
    (hb : ∀ x, ‖x - c‖ ≤ r → ‖g' x‖ ≤ C) {x y : ℂ}
    (hx : ‖x - c‖ ≤ r) (hy : ‖y - c‖ ≤ r) : ‖g x - g y‖ ≤ C * ‖x - y‖ := by
  have hm : ∀ z, ‖z - c‖ ≤ r → z ∈ Metric.closedBall c r := fun z hz => by
    rwa [Metric.mem_closedBall, dist_eq_norm]
  exact (convex_closedBall c r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hg z (by rwa [Metric.mem_closedBall, dist_eq_norm] at hz)).hasDerivWithinAt)
    (fun z hz => hb z (by rwa [Metric.mem_closedBall, dist_eq_norm] at hz)) (hm y hy) (hm x hx)

private theorem norm_le_of_near {z c : ℂ} {r M : ℝ} (hM : ‖c‖ + r ≤ M) (hz : ‖z - c‖ ≤ r) :
    ‖z‖ ≤ M := by
  have := norm_sub_norm_le z c
  linarith

/- Deviation of a polynomial from its value at the centre on the polydisc. -/
private theorem norm_evalM_sub_center_le (M : List Mono) {cu cv x y : ℂ} {r Mu Mv B1 B2 : ℝ}
    (hMu : ‖cu‖ + r ≤ Mu) (hMv : ‖cv‖ + r ≤ Mv)
    (hB1 : evalM (labs (dU M)) Mu Mv ≤ B1) (hB2 : evalM (labs (dV M)) Mu Mv ≤ B2)
    (hx : ‖x - cu‖ ≤ r) (hy : ‖y - cv‖ ≤ r) :
    ‖evalM M x y - evalM M cu cv‖ ≤ (B1 + B2) * r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  have hcu : ‖cu - cu‖ ≤ r := by simpa using hr
  have hcv : ‖cv - cv‖ ≤ r := by simpa using hr
  have hB1' : 0 ≤ B1 := (norm_nonneg _).trans
    ((norm_evalM_le (dU M) (norm_le_of_near hMu hcu) (norm_le_of_near hMv hcv)).trans hB1)
  have hB2' : 0 ≤ B2 := (norm_nonneg _).trans
    ((norm_evalM_le (dV M) (norm_le_of_near hMu hcu) (norm_le_of_near hMv hcv)).trans hB2)
  have h1 : ‖evalM M x y - evalM M cu y‖ ≤ B1 * ‖x - cu‖ :=
    norm_sub_le_of_deriv (g := fun z => evalM M z y) (fun z _ => hasDerivAt_evalM_fst M z y)
      (fun z hz => (norm_evalM_le _ (norm_le_of_near hMu hz) (norm_le_of_near hMv hy)).trans hB1)
      hx hcu
  have h2 : ‖evalM M cu y - evalM M cu cv‖ ≤ B2 * ‖y - cv‖ :=
    norm_sub_le_of_deriv (g := fun z => evalM M cu z) (fun z _ => hasDerivAt_evalM_snd M cu z)
      (fun z hz => (norm_evalM_le _ (norm_le_of_near hMu hcu) (norm_le_of_near hMv hz)).trans hB2)
      hy hcv
  calc ‖evalM M x y - evalM M cu cv‖
      ≤ ‖evalM M x y - evalM M cu y‖ + ‖evalM M cu y - evalM M cu cv‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ B1 * r + B2 * r := add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))
    _ = (B1 + B2) * r := by ring

/- Linearization error of one component of `F` on the polydisc. -/
private theorem row_bound (L : List Mono) {cu cv u1 v1 u2 v2 : ℂ}
    {r Mu Mv Buu Buv Bvu Bvv : ℝ} (hMu : ‖cu‖ + r ≤ Mu) (hMv : ‖cv‖ + r ≤ Mv)
    (hBuu : evalM (labs (dU (dU L))) Mu Mv ≤ Buu) (hBuv : evalM (labs (dV (dU L))) Mu Mv ≤ Buv)
    (hBvu : evalM (labs (dU (dV L))) Mu Mv ≤ Bvu) (hBvv : evalM (labs (dV (dV L))) Mu Mv ≤ Bvv)
    (hu1 : ‖u1 - cu‖ ≤ r) (hv1 : ‖v1 - cv‖ ≤ r) (hu2 : ‖u2 - cu‖ ≤ r) (hv2 : ‖v2 - cv‖ ≤ r) :
    ‖evalM L u1 v1 - evalM L u2 v2 -
        (evalM (dU L) cu cv * (u1 - u2) + evalM (dV L) cu cv * (v1 - v2))‖ ≤
      (Buu + Buv) * r * ‖u1 - u2‖ + (Bvu + Bvv) * r * ‖v1 - v2‖ := by
  set a1 := evalM (dU L) cu cv
  set a2 := evalM (dV L) cu cv
  have h1 : ‖(evalM L u1 v1 - a1 * u1) - (evalM L u2 v1 - a1 * u2)‖ ≤
      (Buu + Buv) * r * ‖u1 - u2‖ :=
    norm_sub_le_of_deriv (g := fun z => evalM L z v1 - a1 * z)
      (g' := fun z => evalM (dU L) z v1 - a1 * 1)
      (fun z _ => (hasDerivAt_evalM_fst L z v1).sub ((hasDerivAt_id' z).const_mul a1))
      (fun z hz => by
        rw [mul_one]; exact norm_evalM_sub_center_le (dU L) hMu hMv hBuu hBuv hz hv1) hu1 hu2
  have h2 : ‖(evalM L u2 v1 - a2 * v1) - (evalM L u2 v2 - a2 * v2)‖ ≤
      (Bvu + Bvv) * r * ‖v1 - v2‖ :=
    norm_sub_le_of_deriv (g := fun z => evalM L u2 z - a2 * z)
      (g' := fun z => evalM (dV L) u2 z - a2 * 1)
      (fun z _ => (hasDerivAt_evalM_snd L u2 z).sub ((hasDerivAt_id' z).const_mul a2))
      (fun z hz => by
        rw [mul_one]; exact norm_evalM_sub_center_le (dV L) hMu hMv hBvu hBvv hu2 hz) hv1 hv2
  calc _ = ‖((evalM L u1 v1 - a1 * u1) - (evalM L u2 v1 - a1 * u2)) +
        ((evalM L u2 v1 - a2 * v1) - (evalM L u2 v2 - a2 * v2))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)

/- A perturbed `2 × 2` linear system with a well-conditioned matrix has only the zero
solution. -/
private theorem eq_zero_of_two_by_two {a11 a12 a21 a22 x y e1 e2 : ℂ}
    {k11 k12 k21 k22 A1 A2 Δ : ℝ}
    (h1 : a11 * x + a12 * y + e1 = 0) (h2 : a21 * x + a22 * y + e2 = 0)
    (he1 : ‖e1‖ ≤ k11 * ‖x‖ + k12 * ‖y‖) (he2 : ‖e2‖ ≤ k21 * ‖x‖ + k22 * ‖y‖)
    (hA1 : ‖a11‖ + ‖a12‖ ≤ A1) (hA2 : ‖a21‖ + ‖a22‖ ≤ A2)
    (hΔ : Δ ≤ ‖a11 * a22 - a12 * a21‖)
    (hx : A2 * k11 + A1 * k21 < Δ) (hy : A2 * k12 + A1 * k22 < Δ) : x = 0 ∧ y = 0 := by
  set d := a11 * a22 - a12 * a21
  have hdx : d * x = -(a22 * e1) + a12 * e2 := by linear_combination a22 * h1 - a12 * h2
  have hdy : d * y = a21 * e1 - a11 * e2 := by linear_combination a11 * h2 - a21 * h1
  have nx : ‖d‖ * ‖x‖ ≤ ‖a22‖ * ‖e1‖ + ‖a12‖ * ‖e2‖ := by
    rw [← norm_mul, hdx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul]
  have ny : ‖d‖ * ‖y‖ ≤ ‖a21‖ * ‖e1‖ + ‖a11‖ * ‖e2‖ := by
    rw [← norm_mul, hdy]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
  have he1' : 0 ≤ ‖e1‖ := norm_nonneg _
  have he2' : 0 ≤ ‖e2‖ := norm_nonneg _
  have hxn := norm_nonneg x
  have hyn := norm_nonneg y
  have hsum : Δ * (‖x‖ + ‖y‖) ≤ A2 * ‖e1‖ + A1 * ‖e2‖ := by
    have : ‖d‖ * (‖x‖ + ‖y‖) ≤ (‖a21‖ + ‖a22‖) * ‖e1‖ + (‖a11‖ + ‖a12‖) * ‖e2‖ := by
      nlinarith
    calc Δ * (‖x‖ + ‖y‖) ≤ ‖d‖ * (‖x‖ + ‖y‖) := by gcongr
      _ ≤ _ := this
      _ ≤ A2 * ‖e1‖ + A1 * ‖e2‖ := by gcongr
  have hA2' : 0 ≤ A2 := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hA2
  have hA1' : 0 ≤ A1 := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hA1
  have key : Δ * ‖x‖ + Δ * ‖y‖ ≤ (A2 * k11 + A1 * k21) * ‖x‖ + (A2 * k12 + A1 * k22) * ‖y‖ := by
    nlinarith [mul_le_mul_of_nonneg_left he1 hA2', mul_le_mul_of_nonneg_left he2 hA1']
  have hx0 : ‖x‖ = 0 := by nlinarith
  have hy0 : ‖y‖ = 0 := by nlinarith
  exact ⟨norm_eq_zero.mp hx0, norm_eq_zero.mp hy0⟩

/-! ### The exact Jacobian at the rational centre -/

/- The second component of `F`: $u^{12}(v^{12} - 16)^3 - v^{12}(u^{12} - 16)^3$. -/
private def Gmonos : List Mono :=
  [(1, 12, 36), (-48, 12, 24), (-4096, 12, 0), (-1, 36, 12), (48, 24, 12), (4096, 0, 12)]

private theorem evalM_G (u v : ℂ) :
    evalM Gmonos u v = u ^ 12 * (v ^ 12 - 16) ^ 3 - v ^ 12 * (u ^ 12 - 16) ^ 3 := by
  simp [Gmonos, evalM]
  ring

/- Homogenization with the denominator `10¹⁷`. -/
private def homog (N : ℕ) (L : List Mono) : List Mono :=
  L.map fun m => (m.1 * (10 ^ 17) ^ (N - m.2.1 - m.2.2), m.2.1, m.2.2)

private theorem evalM_homog (N : ℕ) (L : List Mono) (hL : ∀ m ∈ L, m.2.1 + m.2.2 ≤ N)
    (x y : ℂ) :
    evalM (homog N L) x y = ((10 : ℂ) ^ 17) ^ N * evalM L (x / 10 ^ 17) (y / 10 ^ 17) := by
  induction L with
  | nil => simp [homog, evalM]
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    have hm : i + j ≤ N := hL _ List.mem_cons_self
    have hl : homog N ((c, i, j) :: L) = (c * (10 ^ 17) ^ (N - i - j), i, j) :: homog N L := rfl
    rw [hl, evalM_cons, evalM_cons, ih (fun m hm => hL m (List.mem_cons_of_mem _ hm)), mul_add]
    congr 1
    have hD : ((10 : ℂ) ^ 17) ^ N = ((10 : ℂ) ^ 17) ^ (N - i - j) * ((10 : ℂ) ^ 17) ^ i *
        ((10 : ℂ) ^ 17) ^ j := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hD, div_pow, div_pow]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    field_simp

private def XU : GaussianInt := ⟨7070184204499039, 0⟩
private def XV : GaussianInt := ⟨-203535092102249500, 491377174347175000⟩

/- The centre of the polydisc (the rational centres of `FixedPointNumerics`). -/
private def cU : ℂ := 7070184204499039 / 10 ^ 17
private def cV : ℂ := (-2035350921022495 + 4913771743471750 * I) / 10 ^ 15

private theorem toComplex_XU : GaussianInt.toComplex XU / 10 ^ 17 = cU := by
  simp [GaussianInt.toComplex_def, XU, cU]

private theorem toComplex_XV : GaussianInt.toComplex XV / 10 ^ 17 = cV := by
  simp only [GaussianInt.toComplex_def, XV, cV]
  push_cast
  ring

private def g11 : GaussianInt := evalM (homog 82 (dU Pmonos)) XU XV
private def g12 : GaussianInt := evalM (homog 82 (dV Pmonos)) XU XV
private def g21 : GaussianInt := evalM (homog 48 (dU Gmonos)) XU XV
private def g22 : GaussianInt := evalM (homog 48 (dV Gmonos)) XU XV

private theorem toComplex_homog (N : ℕ) (L : List Mono) (hL : ∀ m ∈ L, m.2.1 + m.2.2 ≤ N) :
    GaussianInt.toComplex (evalM (homog N L) XU XV) = ((10 : ℂ) ^ 17) ^ N * evalM L cU cV := by
  rw [evalM_map, evalM_homog N L hL, toComplex_XU, toComplex_XV]

private theorem toComplex_g11 : GaussianInt.toComplex g11 =
    ((10 : ℂ) ^ 17) ^ 82 * evalM (dU Pmonos) cU cV :=
  toComplex_homog 82 _ (by decide +kernel)

private theorem toComplex_g12 : GaussianInt.toComplex g12 =
    ((10 : ℂ) ^ 17) ^ 82 * evalM (dV Pmonos) cU cV :=
  toComplex_homog 82 _ (by decide +kernel)

private theorem toComplex_g21 : GaussianInt.toComplex g21 =
    ((10 : ℂ) ^ 17) ^ 48 * evalM (dU Gmonos) cU cV :=
  toComplex_homog 48 _ (by decide +kernel)

private theorem toComplex_g22 : GaussianInt.toComplex g22 =
    ((10 : ℂ) ^ 17) ^ 48 * evalM (dV Gmonos) cU cV :=
  toComplex_homog 48 _ (by decide +kernel)

/- An upper bound for the norm of a Gaussian integer. -/
private def nrm (g : GaussianInt) : ℚ := ((g.re.natAbs + g.im.natAbs : ℕ) : ℚ)

private theorem norm_toComplex_le (g : GaussianInt) :
    ‖GaussianInt.toComplex g‖ ≤ ((nrm g : ℚ) : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  rw [nrm, Rat.cast_natCast, Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs,
    GaussianInt.toComplex_def₂, Int.cast_abs, Int.cast_abs]

/- The polydisc radius and the bounds on the coordinates there. -/
private def rr : ℚ := 1 / 10 ^ 12
private def Mu : ℚ := 708 / 10 ^ 4
private def Mv : ℚ := 532 / 100

/- Crude bound of a polynomial list on the polydisc. -/
private def bnd (L : List Mono) : ℚ := evalM (labs L) Mu Mv

private theorem bnd_eq (L : List Mono) :
    evalM (labs L) ((Mu : ℚ) : ℝ) ((Mv : ℚ) : ℝ) = ((bnd L : ℚ) : ℝ) :=
  (evalM_map (Rat.castHom ℝ) (labs L) Mu Mv).symm

/- A lower bound for the norm of the Jacobian determinant (scaled). -/
private def detRe : ℚ := ((g11 * g22 - g12 * g21).re.natAbs : ℚ)

private theorem detRe_le : ((detRe : ℚ) : ℝ) ≤ ‖GaussianInt.toComplex g11 *
    GaussianInt.toComplex g22 - GaussianInt.toComplex g12 * GaussianInt.toComplex g21‖ := by
  rw [← map_mul, ← map_mul, ← map_sub]
  refine le_of_eq_of_le ?_ (Complex.abs_re_le_norm _)
  rw [detRe, Rat.cast_natCast, Nat.cast_natAbs, GaussianInt.toComplex_def₂, Int.cast_abs]

/- The two certificate inequalities, checked by the kernel. -/
private theorem certU :
    (nrm g21 + nrm g22) * ((10 ^ 17) ^ 82 * ((bnd (dU (dU Pmonos)) + bnd (dV (dU Pmonos))) * rr)) +
      (nrm g11 + nrm g12) * ((10 ^ 17) ^ 48 * ((bnd (dU (dU Gmonos)) + bnd (dV (dU Gmonos))) * rr))
      < detRe := by
  decide +kernel

private theorem certV :
    (nrm g21 + nrm g22) * ((10 ^ 17) ^ 82 * ((bnd (dU (dV Pmonos)) + bnd (dV (dV Pmonos))) * rr)) +
      (nrm g11 + nrm g12) * ((10 ^ 17) ^ 48 * ((bnd (dU (dV Gmonos)) + bnd (dV (dV Gmonos))) * rr))
      < detRe := by
  decide +kernel

/-! ### Injectivity of `F` on the polydisc -/

private theorem cU_eq : cU = ((7070184204499039 / 10 ^ 17 : ℝ) : ℂ) := by
  simp [cU]

private theorem cV_eq : cV = ((-2035350921022495 / 10 ^ 15 : ℝ) : ℂ) +
    ((4913771743471750 / 10 ^ 15 : ℝ) : ℂ) * I := by
  simp only [cV]
  push_cast
  ring

private theorem Mu_bound : ‖cU‖ + ((rr : ℚ) : ℝ) ≤ ((Mu : ℚ) : ℝ) := by
  rw [cU_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  simp only [rr, Mu]
  norm_num

private theorem Mv_bound : ‖cV‖ + ((rr : ℚ) : ℝ) ≤ ((Mv : ℚ) : ℝ) := by
  have h : ‖cV‖ ^ 2 = (-2035350921022495 / 10 ^ 15) ^ 2 + (4913771743471750 / 10 ^ 15) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, cV_eq]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have h0 := norm_nonneg cV
  simp only [rr, Mv]
  push_cast
  nlinarith

/- `F` is injective on the polydisc of radius `10⁻¹²` around `(cU, cV)`. -/
private theorem inj {u1 v1 u2 v2 : ℂ}
    (hu1 : ‖u1 - cU‖ ≤ ((rr : ℚ) : ℝ)) (hv1 : ‖v1 - cV‖ ≤ ((rr : ℚ) : ℝ))
    (hu2 : ‖u2 - cU‖ ≤ ((rr : ℚ) : ℝ)) (hv2 : ‖v2 - cV‖ ≤ ((rr : ℚ) : ℝ))
    (hP : evalM Pmonos u1 v1 = evalM Pmonos u2 v2)
    (hG : evalM Gmonos u1 v1 = evalM Gmonos u2 v2) : u1 = u2 ∧ v1 = v2 := by
  have rowP := row_bound Pmonos Mu_bound Mv_bound (bnd_eq _).le (bnd_eq _).le (bnd_eq _).le
    (bnd_eq _).le hu1 hv1 hu2 hv2
  have rowG := row_bound Gmonos Mu_bound Mv_bound (bnd_eq _).le (bnd_eq _).le (bnd_eq _).le
    (bnd_eq _).le hu1 hv1 hu2 hv2
  rw [hP, sub_self, zero_sub, norm_neg] at rowP
  rw [hG, sub_self, zero_sub, norm_neg] at rowG
  have hD : ‖(10 : ℂ) ^ 17‖ = 10 ^ 17 := by simp
  have key := eq_zero_of_two_by_two (x := u1 - u2) (y := v1 - v2)
    (a11 := GaussianInt.toComplex g11) (a12 := GaussianInt.toComplex g12)
    (a21 := GaussianInt.toComplex g21) (a22 := GaussianInt.toComplex g22)
    (e1 := -(((10 : ℂ) ^ 17) ^ 82 * (evalM (dU Pmonos) cU cV * (u1 - u2) +
      evalM (dV Pmonos) cU cV * (v1 - v2))))
    (e2 := -(((10 : ℂ) ^ 17) ^ 48 * (evalM (dU Gmonos) cU cV * (u1 - u2) +
      evalM (dV Gmonos) cU cV * (v1 - v2))))
    (k11 := (10 ^ 17) ^ 82 * ((((bnd (dU (dU Pmonos)) : ℚ) : ℝ) +
      ((bnd (dV (dU Pmonos)) : ℚ) : ℝ)) * ((rr : ℚ) : ℝ)))
    (k12 := (10 ^ 17) ^ 82 * ((((bnd (dU (dV Pmonos)) : ℚ) : ℝ) +
      ((bnd (dV (dV Pmonos)) : ℚ) : ℝ)) * ((rr : ℚ) : ℝ)))
    (k21 := (10 ^ 17) ^ 48 * ((((bnd (dU (dU Gmonos)) : ℚ) : ℝ) +
      ((bnd (dV (dU Gmonos)) : ℚ) : ℝ)) * ((rr : ℚ) : ℝ)))
    (k22 := (10 ^ 17) ^ 48 * ((((bnd (dU (dV Gmonos)) : ℚ) : ℝ) +
      ((bnd (dV (dV Gmonos)) : ℚ) : ℝ)) * ((rr : ℚ) : ℝ)))
    (A1 := ((nrm g11 : ℚ) : ℝ) + ((nrm g12 : ℚ) : ℝ))
    (A2 := ((nrm g21 : ℚ) : ℝ) + ((nrm g22 : ℚ) : ℝ)) (Δ := ((detRe : ℚ) : ℝ))
    (by rw [toComplex_g11, toComplex_g12]; ring) (by rw [toComplex_g21, toComplex_g22]; ring)
    (by
      rw [norm_neg, norm_mul, norm_pow, hD]
      exact (mul_le_mul_of_nonneg_left rowP (by positivity)).trans_eq (by ring))
    (by
      rw [norm_neg, norm_mul, norm_pow, hD]
      exact (mul_le_mul_of_nonneg_left rowG (by positivity)).trans_eq (by ring))
    (add_le_add (norm_toComplex_le _) (norm_toComplex_le _))
    (add_le_add (norm_toComplex_le _) (norm_toComplex_le _)) detRe_le
    (by exact_mod_cast certU) (by exact_mod_cast certV)
  exact ⟨sub_eq_zero.mp key.1, sub_eq_zero.mp key.2⟩

/-! ### The roots `u₀`, `v₀` of the cubic -/

private def rcubic (x : ℝ) : ℝ := x ^ 3 - 4 * x ^ 2 + 28 * x + 2

private theorem exists_u0 : ∃ u : ℝ, u ∈ Set.Icc (-70701842044990388 / 10 ^ 18 : ℝ)
    (-70701842044990386 / 10 ^ 18) ∧ rcubic u = 0 := by
  have hc : ContinuousOn rcubic (Set.Icc (-70701842044990388 / 10 ^ 18 : ℝ)
      (-70701842044990386 / 10 ^ 18)) := by
    unfold rcubic
    fun_prop
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc (by norm_num) hc
    (show (0 : ℝ) ∈ Set.Icc _ _ by unfold rcubic; constructor <;> norm_num)
  exact ⟨u, hu, hu0⟩

/- Guillera's real root `u₀ ≈ -0.0707`. -/
private def u0 : ℝ := exists_u0.choose

private theorem u0_mem : u0 ∈ Set.Icc (-70701842044990388 / 10 ^ 18 : ℝ)
    (-70701842044990386 / 10 ^ 18) := exists_u0.choose_spec.1

private theorem cubic_u0 : cubic (u0 : ℂ) = 0 := by
  have h : rcubic u0 = 0 := exists_u0.choose_spec.2
  unfold rcubic at h
  unfold cubic
  exact_mod_cast h

private def s0 : ℝ := 3 * u0 ^ 2 - 8 * u0 + 96

private theorem s0_pos : 0 < s0 := by
  unfold s0
  nlinarith [sq_nonneg (u0 - 4 / 3)]

/- Guillera's complex root `v₀ ≈ 2.0354 - 4.9138 i`. -/
private def v0 : ℂ := (4 - u0) / 2 - I * ((√s0 : ℝ) : ℂ) / 2

private theorem cubic_v0 : cubic v0 = 0 := by
  have hu : (u0 : ℂ) ^ 3 - 4 * (u0 : ℂ) ^ 2 + 28 * u0 + 2 = 0 := cubic_u0
  have ht : ((√s0 : ℝ) : ℂ) ^ 2 = 3 * (u0 : ℂ) ^ 2 - 8 * u0 + 96 := by
    rw [← ofReal_pow, Real.sq_sqrt s0_pos.le, s0]
    push_cast
    ring
  unfold cubic v0
  linear_combination hu + ((4 - u0) / 2 - I * ((√s0 : ℝ) : ℂ) / 2 - u0) * (-1 / 4) * ht +
    ((4 - u0) / 2 - I * ((√s0 : ℝ) : ℂ) / 2 - u0) * (((√s0 : ℝ) : ℂ) ^ 2 / 4) * I_sq

private theorem u0_ne_v0 : (u0 : ℂ) ≠ v0 := by
  intro h
  have him := congrArg Complex.im h
  simp [v0] at him
  linarith [Real.sqrt_pos.2 s0_pos]

private theorem u0_near : ‖-(u0 : ℂ) - cU‖ ≤ ((rr : ℚ) : ℝ) := by
  have h : -(u0 : ℂ) - cU = ((-u0 - 7070184204499039 / 10 ^ 17 : ℝ) : ℂ) := by
    rw [cU_eq]
    push_cast
    ring
  obtain ⟨h1, h2⟩ := u0_mem
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_le]
  simp only [rr]
  push_cast
  constructor <;> linarith

private theorem v0_near : ‖-v0 - cV‖ ≤ ((rr : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := u0_mem
  have hq1 : (98275434869434 / 10 ^ 13 : ℝ) ≤ √s0 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 98275434869434 / 10 ^ 13)]
    exact Real.sqrt_le_sqrt (by unfold s0; nlinarith)
  have hq2 : √s0 ≤ 98275434869436 / 10 ^ 13 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 98275434869436 / 10 ^ 13)]
    exact Real.sqrt_le_sqrt (by unfold s0; nlinarith)
  have hv : -v0 - cV = (((u0 - 4) / 2 + 2035350921022495 / 10 ^ 15 : ℝ) : ℂ) +
      ((√s0 / 2 - 4913771743471750 / 10 ^ 15 : ℝ) : ℂ) * I := by
    rw [cV_eq, v0]
    push_cast
    ring
  have hre : (-v0 - cV).re = (u0 - 4) / 2 + 2035350921022495 / 10 ^ 15 := by
    rw [hv]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    ring
  have him : (-v0 - cV).im = √s0 / 2 - 4913771743471750 / 10 ^ 15 := by
    rw [hv]
    simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hre, him]
  have a1 : |(u0 - 4) / 2 + 2035350921022495 / 10 ^ 15| ≤ 1 / 10 ^ 15 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |√s0 / 2 - 4913771743471750 / 10 ^ 15| ≤ 1 / 10 ^ 13 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  simp only [rr]
  push_cast
  linarith

/-! ### The fixed point -/

private theorem weber_pair_eq :
    weberF tauStar ^ 2 = -(u0 : ℂ) ∧ weberF (41 * tauStar) ^ 2 = -v0 := by
  have hIm41 : 0 < (41 * tauStar).im := by
    rw [forty_one_mul_tauStar]
    simpa using tauP_im_pos
  obtain ⟨hj1, hj2⟩ := kleinJ_tauStar
  have hWU := weber_identity tauStar_im_pos
  have hWV := weber_identity hIm41
  rw [hj1, show weberF tauStar ^ 24 = (weberF tauStar ^ 2) ^ 12 by ring] at hWU
  rw [hj2, show weberF (41 * tauStar) ^ 24 = (weberF (41 * tauStar) ^ 2) ^ 12 by ring] at hWV
  refine inj ?_ ?_ u0_near v0_near ?_ ?_
  · exact (norm_weberF_tauStar_sq_sub_lt.trans_le (by simp only [rr]; norm_num)).le
  · exact (norm_weberF_forty_one_tauStar_sq_sub_lt.trans_le (by simp only [rr]; norm_num)).le
  · have h1 : evalM Pmonos (weberF tauStar ^ 2) (weberF (41 * tauStar) ^ 2) = 0 :=
      P41_weberF_sq tauStar_im_pos
    have h2 : evalM Pmonos (-(u0 : ℂ)) (-v0) = 0 := by
      have h := P41_of_cubic cubic_u0 cubic_v0 u0_ne_v0
      rw [← P41_neg] at h
      exact h
    rw [h1, h2]
  · rw [evalM_G, evalM_G, hWU, hWV, weber_R_of_cubic cubic_u0, weber_R_of_cubic cubic_v0]
    ring

end FixedPointCert

open FixedPointCert

/-- **$-\mathfrak f(\tau^*)^2$ is Guillera's $u_0$**, a root of the cubic. -/
theorem cubic_neg_weberF_tauStar_sq : cubic (-(weberF tauStar ^ 2)) = 0 := by
  rw [weber_pair_eq.1, neg_neg]
  exact cubic_u0

/-- **$-\mathfrak f(41\tau^*)^2$ is Guillera's $v_0$**, a root of the cubic. -/
theorem cubic_neg_weberF_forty_one_tauStar_sq : cubic (-(weberF (41 * tauStar) ^ 2)) = 0 := by
  rw [weber_pair_eq.2, neg_neg]
  exact cubic_v0

/-- **Klein's invariant at the CM point.** $j\bigl((1 + i\sqrt{163})/2\bigr) = -640320^3$. -/
theorem kleinJ_tauP : kleinJ tauP = J0 := by
  have h1 := weber_R_of_cubic cubic_neg_weberF_tauStar_sq
  rw [neg_neg] at h1
  have hW := weber_identity tauStar_im_pos
  rw [show weberF tauStar ^ 24 = (weberF tauStar ^ 2) ^ 12 by ring, h1] at hW
  have hne : (weberF tauStar ^ 2) ^ 12 ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (weberF_ne_zero tauStar_im_pos))
  rw [← kleinJ_tauStar.1]
  exact (mul_right_cancel₀ hne hW).symm

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
