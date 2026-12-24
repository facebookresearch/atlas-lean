/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Weber41
import MathlibExt.Analysis.Ramanujan.Chudnovsky.Weber41KData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The tangent-field Schwarzian certificate `K ≡ 0 (mod P)`

`KJ` is the 54-term integer polynomial in the 3-jets `(w₁, a₁, a₂, a₃)`, `(w₂, b₁, b₂, b₃)`:
`KJ = A(w₁, a) Dn(w₂) b₁² - A(w₂, b) Dn(w₁) a₁²` with
`A(w, a) = N(w) a₁⁴ + Dn(w) (2 a₁ a₃ - 3 a₂²)`, `N(w) = w²⁴ + 6784 w¹² + 4096`,
`Dn(w) = w² (w¹² - 64)²`. Up to the factor `2 a₁² b₁² Dn(w₁) Dn(w₂)` it is the difference of the
level-1 Schwarzian invariants `It(w) w'² + {w, t}` of the two coordinates, where
`It(w) = N(w)/(2 Dn(w))` is `{τ, w}` for `j = (w¹² - 16)³/w¹²`.

On the tangent field `D = P_v ∂_u - P_u ∂_v` the jets are polynomials (`jetU1`, …) and
`KJ_vanishes_on_P41` is the certificate `K = P · Q` (`Q`: 4248 terms, coefficients up to 319
bits, content 432), checked with `PolyCert.kronecker_zero`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open MathlibExt.Analysis.Ramanujan.ReciprocalPi1103 PolyCert

/- Terms `(c, [e_w₁, e_a₁, e_a₂, e_a₃, e_w₂, e_b₁, e_b₂, e_b₃])` of `KJ`. -/
def KJTerms : List MTerm := [
  (-2, [26, 2, 0, 0, 26, 1, 0, 1]),
  (3, [26, 2, 0, 0, 26, 0, 2, 0]),
  (-1, [26, 2, 0, 0, 24, 4, 0, 0]),
  (256, [26, 2, 0, 0, 14, 1, 0, 1]),
  (-384, [26, 2, 0, 0, 14, 0, 2, 0]),
  (-6784, [26, 2, 0, 0, 12, 4, 0, 0]),
  (-8192, [26, 2, 0, 0, 2, 1, 0, 1]),
  (12288, [26, 2, 0, 0, 2, 0, 2, 0]),
  (-4096, [26, 2, 0, 0, 0, 4, 0, 0]),
  (2, [26, 1, 0, 1, 26, 2, 0, 0]),
  (-256, [26, 1, 0, 1, 14, 2, 0, 0]),
  (8192, [26, 1, 0, 1, 2, 2, 0, 0]),
  (-3, [26, 0, 2, 0, 26, 2, 0, 0]),
  (384, [26, 0, 2, 0, 14, 2, 0, 0]),
  (-12288, [26, 0, 2, 0, 2, 2, 0, 0]),
  (1, [24, 4, 0, 0, 26, 2, 0, 0]),
  (-128, [24, 4, 0, 0, 14, 2, 0, 0]),
  (4096, [24, 4, 0, 0, 2, 2, 0, 0]),
  (256, [14, 2, 0, 0, 26, 1, 0, 1]),
  (-384, [14, 2, 0, 0, 26, 0, 2, 0]),
  (128, [14, 2, 0, 0, 24, 4, 0, 0]),
  (-32768, [14, 2, 0, 0, 14, 1, 0, 1]),
  (49152, [14, 2, 0, 0, 14, 0, 2, 0]),
  (868352, [14, 2, 0, 0, 12, 4, 0, 0]),
  (1048576, [14, 2, 0, 0, 2, 1, 0, 1]),
  (-1572864, [14, 2, 0, 0, 2, 0, 2, 0]),
  (524288, [14, 2, 0, 0, 0, 4, 0, 0]),
  (-256, [14, 1, 0, 1, 26, 2, 0, 0]),
  (32768, [14, 1, 0, 1, 14, 2, 0, 0]),
  (-1048576, [14, 1, 0, 1, 2, 2, 0, 0]),
  (384, [14, 0, 2, 0, 26, 2, 0, 0]),
  (-49152, [14, 0, 2, 0, 14, 2, 0, 0]),
  (1572864, [14, 0, 2, 0, 2, 2, 0, 0]),
  (6784, [12, 4, 0, 0, 26, 2, 0, 0]),
  (-868352, [12, 4, 0, 0, 14, 2, 0, 0]),
  (27787264, [12, 4, 0, 0, 2, 2, 0, 0]),
  (-8192, [2, 2, 0, 0, 26, 1, 0, 1]),
  (12288, [2, 2, 0, 0, 26, 0, 2, 0]),
  (-4096, [2, 2, 0, 0, 24, 4, 0, 0]),
  (1048576, [2, 2, 0, 0, 14, 1, 0, 1]),
  (-1572864, [2, 2, 0, 0, 14, 0, 2, 0]),
  (-27787264, [2, 2, 0, 0, 12, 4, 0, 0]),
  (-33554432, [2, 2, 0, 0, 2, 1, 0, 1]),
  (50331648, [2, 2, 0, 0, 2, 0, 2, 0]),
  (-16777216, [2, 2, 0, 0, 0, 4, 0, 0]),
  (8192, [2, 1, 0, 1, 26, 2, 0, 0]),
  (-1048576, [2, 1, 0, 1, 14, 2, 0, 0]),
  (33554432, [2, 1, 0, 1, 2, 2, 0, 0]),
  (-12288, [2, 0, 2, 0, 26, 2, 0, 0]),
  (1572864, [2, 0, 2, 0, 14, 2, 0, 0]),
  (-50331648, [2, 0, 2, 0, 2, 2, 0, 0]),
  (4096, [0, 4, 0, 0, 26, 2, 0, 0]),
  (-524288, [0, 4, 0, 0, 14, 2, 0, 0]),
  (16777216, [0, 4, 0, 0, 2, 2, 0, 0])]

/- `KJ(w₁, a₁, a₂, a₃, w₂, b₁, b₂, b₃)`. -/
def KJ {R : Type*} [CommRing R] (w1 a1 a2 a3 w2 b1 b2 b3 : R) : R :=
  mEval KJTerms [w1, a1, a2, a3, w2, b1, b2, b3]

/- The numerator of the level-1 invariant. -/
def Nw {R : Type*} [CommRing R] (w : R) : R := w ^ 24 + 6784 * w ^ 12 + 4096

/- The denominator of the level-1 invariant, up to the factor 2. -/
def Dw {R : Type*} [CommRing R] (w : R) : R := w ^ 2 * (w ^ 12 - 64) ^ 2

/-- **The closed form of `KJ`.** With $N(w) = w^{24} + 6784 w^{12} + 4096$ and
$D(w) = w^2 (w^{12} - 64)^2$, `KJ` equals
$(N(w_1) a_1^4 + D(w_1)(2 a_1 a_3 - 3 a_2^2)) D(w_2) b_1^2
- (N(w_2) b_1^4 + D(w_2)(2 b_1 b_3 - 3 b_2^2)) D(w_1) a_1^2$. -/
theorem KJ_eq {R : Type*} [CommRing R] (w1 a1 a2 a3 w2 b1 b2 b3 : R) :
    KJ w1 a1 a2 a3 w2 b1 b2 b3 =
      (Nw w1 * a1 ^ 4 + Dw w1 * (2 * a1 * a3 - 3 * a2 ^ 2)) * Dw w2 * b1 ^ 2 -
        (Nw w2 * b1 ^ 4 + Dw w2 * (2 * b1 * b3 - 3 * b2 ^ 2)) * Dw w1 * a1 ^ 2 := by
  simp only [KJ, mEval, KJTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    monoVal, Nw, Dw]
  push_cast
  ring

/-- **Covariance of `KJ` under reparametrization.** Replacing the jets $(a_1, a_2, a_3)$ and
$(b_1, b_2, b_3)$ by those of a reparametrized curve with jets $(h_1, h_2, h_3)$, namely
$(h_1 a_1,\ h_2 a_1 + h_1^2 a_2,\ h_3 a_1 + 3 h_1 h_2 a_2 + h_1^3 a_3)$ and likewise for $b$,
multiplies `KJ` by $h_1^6$. -/
theorem KJ_reparam {R : Type*} [CommRing R] (w1 a1 a2 a3 w2 b1 b2 b3 h1 h2 h3 : R) :
    KJ w1 (h1 * a1) (h2 * a1 + h1 ^ 2 * a2) (h3 * a1 + 3 * h1 * h2 * a2 + h1 ^ 3 * a3)
        w2 (h1 * b1) (h2 * b1 + h1 ^ 2 * b2) (h3 * b1 + 3 * h1 * h2 * b2 + h1 ^ 3 * b3) =
      h1 ^ 6 * KJ w1 a1 a2 a3 w2 b1 b2 b3 := by
  rw [KJ_eq, KJ_eq]
  ring

/- The tangent derivation `D f = P_v f_u - P_u f_v` on monomial lists. -/
def Dl (f : List Mono) : List Mono := lmul (dU f) (dV Pmonos) ++ lneg (lmul (dV f) (dU Pmonos))

/- `D u = P_v`. -/
def jetU1 : List Mono := Dl [(1, 1, 0)]
/- `D² u`. -/
def jetU2 : List Mono := Dl jetU1
/- `D³ u`. -/
def jetU3 : List Mono := Dl jetU2
/- `D v = -P_u`. -/
def jetV1 : List Mono := Dl [(1, 0, 1)]
/- `D² v`. -/
def jetV2 : List Mono := Dl jetV1
/- `D³ v`. -/
def jetV3 : List Mono := Dl jetV2

/-! ### Jets as polynomials over `ℤ`

A Kronecker check proves an identity of monomial lists in every commutative ring, in particular
in `ℤ[X₀, X₁]`. There the formal partials are `MvPolynomial.pderiv`, so `D` respects such
identities, and the unnormalized jets `jetU2 = D jetU1`, … can be replaced by their normal forms
one step at a time. -/

open MvPolynomial Weber41KData

-- A monomial list as a polynomial in `ℤ[X₀, X₁]`.
private noncomputable def toP (L : List Mono) : MvPolynomial (Fin 2) ℤ := evalM L (X 0) (X 1)

private theorem map_evalM {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (L : List Mono) (x y : R) : φ (evalM L x y) = evalM L (φ x) (φ y) := by
  induction L with
  | nil => simp [evalM]
  | cons m L ih => rw [evalM_cons, evalM_cons, map_add, ih]; simp

-- Lists with the same polynomial agree in every commutative ring.
private theorem evalM_eq_of_toP {L₁ L₂ : List Mono} (h : toP L₁ = toP L₂) {R : Type*}
    [CommRing R] (u v : R) : evalM L₁ u v = evalM L₂ u v := by
  have := congrArg (eval₂Hom (Int.castRingHom R) ![u, v]) h
  simpa only [toP, map_evalM, eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one] using this

private theorem pderiv_toP (L : List Mono) :
    pderiv 0 (toP L) = toP (dU L) ∧ pderiv 1 (toP L) = toP (dV L) := by
  induction L with
  | nil => simp [toP, evalM, dU, dV]
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    simp only [toP] at ih ⊢
    have hU : dU ((c, i, j) :: L) = (c * i, i - 1, j) :: dU L := rfl
    have hV : dV ((c, i, j) :: L) = (c * j, i, j - 1) :: dV L := rfl
    rw [hU, hV, evalM_cons, evalM_cons, evalM_cons, map_add, map_add, ih.1, ih.2]
    constructor
    · simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
      ring
    · simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
      ring

private theorem evalM_Dl {R : Type*} [CommRing R] (f : List Mono) (u v : R) :
    evalM (Dl f) u v =
      evalM (dV Pmonos) u v * evalM (dU f) u v - evalM (dU Pmonos) u v * evalM (dV f) u v := by
  simp only [Dl, evalM_append, evalM_lmul, evalM_lneg]; ring

private theorem toP_Dl (f : List Mono) :
    toP (Dl f) = toP (dV Pmonos) * pderiv 0 (toP f) - toP (dU Pmonos) * pderiv 1 (toP f) := by
  rw [(pderiv_toP f).1, (pderiv_toP f).2]
  exact evalM_Dl f _ _

-- Kronecker certificate for one step `C₁ = D C₀`.
private theorem Dcheck (C₀ C₁ : Rows) (B N : ℕ)
    (hU : maxU (flat C₁) < N ∧ maxU (flat C₀) + maxU Pmonos < N)
    (hB : l1 (flat C₁) +
      (l1 (dU (flat C₀)) * l1 (dV Pmonos) + l1 (dV (flat C₀)) * l1 (dU Pmonos)) < B)
    (h0 : evalRK C₁ B N = evalRK (rdU C₀) B N * evalRK (rdV Prows) B N -
      evalRK (rdV C₀) B N * evalRK (rdU Prows) B N) :
    toP (Dl (flat C₀)) = toP (flat C₁) := by
  have key := kronecker_zero (flat C₁ ++ lneg (Dl (flat C₀))) B N ?_ ?_ ?_
    (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
  · rw [evalM_append, evalM_lneg] at key
    simp only [toP]
    linear_combination -key
  · intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact lt_of_le_of_lt (le_maxU h) hU.1
    · simp only [lneg, List.mem_map] at h
      obtain ⟨m', hm', rfl⟩ := h
      rcases List.mem_append.mp hm' with h | h
      · exact lt_of_le_of_lt (mem_lmul_le (maxU_dU_le _) (maxU_dV_le _) m' h) hU.2
      · simp only [lneg, List.mem_map] at h
        obtain ⟨m'', hm'', rfl⟩ := h
        exact lt_of_le_of_lt (mem_lmul_le (maxU_dV_le _) (maxU_dU_le _) m'' hm'') hU.2
  · simp only [Dl, l1_append, l1_lneg, l1_lmul]; exact hB
  · rw [evalM_append, evalM_lneg, evalM_Dl]
    simp only [Pmonos]
    rw [← flat_rdU, ← flat_rdV, ← flat_rdU, ← flat_rdV, ← evalRK_eq, ← evalRK_eq, ← evalRK_eq,
      ← evalRK_eq, ← evalRK_eq, h0]
    ring

-- `u` and `v` as rows.
private def U0rows : Rows := [(0, [(1, 1)])]
private def V0rows : Rows := [(1, [(1, 0)])]

private theorem toP_jetU1 : toP jetU1 = toP (flat U1rows) :=
  Dcheck U0rows U1rows (10 ^ 19) 44 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem toP_jetU2 : toP jetU2 = toP (flat U2rows) := by
  rw [jetU2, toP_Dl, toP_jetU1, ← toP_Dl]
  exact Dcheck U1rows U2rows (10 ^ 37) 84 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private theorem toP_jetU3 : toP jetU3 = toP (flat U3rows) := by
  rw [jetU3, toP_Dl, toP_jetU2, ← toP_Dl]
  exact Dcheck U2rows U3rows (10 ^ 55) 125 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private theorem toP_jetV1 : toP jetV1 = toP (flat V1rows) :=
  Dcheck V0rows V1rows (10 ^ 19) 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem toP_jetV2 : toP jetV2 = toP (flat V2rows) := by
  rw [jetV2, toP_Dl, toP_jetV1, ← toP_Dl]
  exact Dcheck V1rows V2rows (10 ^ 37) 84 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private theorem toP_jetV3 : toP jetV3 = toP (flat V3rows) := by
  rw [jetV3, toP_Dl, toP_jetV2, ← toP_Dl]
  exact Dcheck V2rows V3rows (10 ^ 55) 123 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-! ### The main certificate `K = P · Q` -/

-- The eight substituted polynomials, in the variable order of `KJTerms`.
private def bases : List (List Mono) :=
  [flat U0rows, flat U1rows, flat U2rows, flat U3rows, flat V0rows, flat V1rows, flat V2rows,
    flat V3rows]

-- The integer identity at the Kronecker point, checked by the kernel.
private theorem main_kron :
    mEval KJTerms [evalRK U0rows (10 ^ 116) 273, evalRK U1rows (10 ^ 116) 273,
        evalRK U2rows (10 ^ 116) 273, evalRK U3rows (10 ^ 116) 273,
        evalRK V0rows (10 ^ 116) 273, evalRK V1rows (10 ^ 116) 273,
        evalRK V2rows (10 ^ 116) 273, evalRK V3rows (10 ^ 116) 273] =
      evalRK Prows (10 ^ 116) 273 * evalRK Qrows (10 ^ 116) 273 := by
  decide +kernel

-- A degree bound checked monomial by monomial.
private theorem le_of_all {L : List Mono} {d : ℕ} (h : L.all (fun m => decide (m.2.1 ≤ d)) = true) :
    ∀ m ∈ L, m.2.1 ≤ d := by
  intro m hm
  simpa using List.all_eq_true.mp h m hm

private theorem main_cert {R : Type*} [CommRing R] (u v : R) :
    evalM (lsubst KJTerms bases) u v = evalM Pmonos u v * evalM (flat Qrows) u v := by
  have key := kronecker_zero (lsubst KJTerms bases ++ lneg (lmul Pmonos (flat Qrows)))
    (10 ^ 116) 273 ?_ ?_ ?_ u v
  · rw [evalM_append, evalM_lneg, evalM_lmul] at key
    linear_combination key
  · intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact lt_of_le_of_lt (mem_lsubst_le KJTerms bases m h) (by decide +kernel)
    · simp only [lneg, List.mem_map] at h
      obtain ⟨m', hm', rfl⟩ := h
      have hP : Pmonos.all (fun m => decide (m.2.1 ≤ 42)) = true := by decide +kernel
      have hQ : (flat Qrows).all (fun m => decide (m.2.1 ≤ 230)) = true := by decide +kernel
      exact lt_of_le_of_lt (mem_lmul_le (le_of_all hP) (le_of_all hQ) m' hm') (by norm_num)
  · rw [l1_append, l1_lneg, l1_lsubst, l1_lmul]; decide +kernel
  · rw [evalM_append, evalM_lneg, evalM_lmul, evalM_lsubst]
    simp only [bases, Pmonos, List.map_cons, List.map_nil, ← evalRK_eq]
    linear_combination main_kron

/-- **The certificate.** `KJ` on the tangent-field jets is `P · Q`; in particular it vanishes on
the zero set of `P` in every commutative ring. -/
theorem KJ_vanishes_on_P41 {R : Type*} [CommRing R] (u v : R) (h : P41 u v = 0) :
    KJ u (evalM jetU1 u v) (evalM jetU2 u v) (evalM jetU3 u v)
      v (evalM jetV1 u v) (evalM jetV2 u v) (evalM jetV3 u v) = 0 := by
  have hu : evalM (flat U0rows) u v = u := by simp [U0rows, flat, evalM]
  have hv : evalM (flat V0rows) u v = v := by simp [V0rows, flat, evalM]
  have hm := main_cert u v
  rw [evalM_lsubst] at hm
  simp only [bases, List.map_cons, List.map_nil, hu, hv] at hm
  have hP : evalM Pmonos u v = 0 := h
  rw [evalM_eq_of_toP toP_jetU1, evalM_eq_of_toP toP_jetU2, evalM_eq_of_toP toP_jetU3,
    evalM_eq_of_toP toP_jetV1, evalM_eq_of_toP toP_jetV2, evalM_eq_of_toP toP_jetV3, KJ, hm, hP,
    zero_mul]

end MathlibExt.Analysis.Ramanujan.Chudnovsky
