/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Spherical.SphericalCodeMaximumAndRate

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.NormNum

/-!
# The kissing number in dimension three

The normalized vertices of a cuboctahedron give twelve unit vectors with pairwise inner product
at most one half. Musin's polynomial gives the upper bound. Its Legendre expansion yields a
lower bound on the sum over all pairs. For each point, only vectors in a cap about its antipode
can contribute positive off-diagonal terms. A unit-circle bound limits this cap to four
points, and exact subdivision of the possible heights bounds their contribution.

## References

* O. R. Musin, *The kissing number in three dimensions*, Discrete Comput. Geom. **35**
  (2006), 375–384.
-/

@[expose] public section

open scoped InnerProductSpace
open MathlibExt.Geometry.SphericalCode

namespace MathlibExt.Geometry.KissingNumberThreeWanted

private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The integral coordinates of the twelve cuboctahedron vertices. -/
private def vertex (i : Fin 12) : Fin 3 → ℤ :=
  ![![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1],
    ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1],
    ![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0]] i

private noncomputable def point (i : Fin 12) : V :=
  WithLp.toLp 2 fun j ↦ Real.sqrt (1 / 2) * (vertex i j : ℝ)

private lemma inner_point (i j : Fin 12) :
    ⟪point i, point j⟫_ℝ = (↑(∑ k, vertex i k * vertex j k) : ℝ) / 2 := by
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  simp only [point, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Int.cast_sum, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  linear_combination (vertex i k : ℝ) * (vertex j k : ℝ) * hr

private lemma inner_point_self (i : Fin 12) : ⟪point i, point i⟫_ℝ = 1 := by
  have h : ∀ i : Fin 12, ∑ k, vertex i k * vertex i k = 2 := by decide
  rw [inner_point, h]
  norm_num

private lemma inner_point_le {i j : Fin 12} (hij : i ≠ j) :
    ⟪point i, point j⟫_ℝ ≤ 1 / 2 := by
  have h : ∀ i j : Fin 12, i ≠ j → ∑ k, vertex i k * vertex j k ≤ 1 := by decide
  rw [inner_point]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h i j hij) (by norm_num)

private lemma twelve_le : 12 ≤ sphericalCodeMaximum 3 (1 / 2) := by
  classical
  let emb : Fin 12 ↪ V := ⟨point, fun i j hij ↦ by
    by_contra h
    have h' := inner_point_le h
    rw [← hij, inner_point_self] at h'
    norm_num at h'⟩
  let C := Finset.univ.map emb
  have hc : IsSphericalCode (1 / 2) C := by
    refine isSphericalCode_iff.2 ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      have hi := inner_point_self i
      rw [real_inner_self_eq_norm_sq] at hi
      change ‖point i‖ = 1
      nlinarith [norm_nonneg (point i)]
    · intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact inner_point_le (fun hij ↦ hxy (congrArg emb hij))
  have h := sphericalCodeMaximum_le_iff.mp le_rfl C hc
  simpa [C] using h


/-- Musin's polynomial for the three-dimensional kissing bound. -/
private noncomputable def boundPoly (x : ℝ) : ℝ :=
  (12155 * x ^ 9 - 25740 * x ^ 7 + 18333 * x ^ 5 + 3430 * x ^ 4 - 3320 * x ^ 3 -
    852 * x ^ 2 + 40 * x - 2) / 400

private noncomputable def capPoly (x : ℝ) : ℝ := boundPoly (-x)

/-- Real part of a complex power, in terms of the real part and squared norm. -/
private def realPower (a d : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | n + 2 => 2 * a * realPower a d (n + 1) - d * realPower a d n

open Complex

private lemma realPower_eq (w : ℂ) (n : ℕ) :
    realPower w.re (normSq w) n = (w ^ n).re := by
  induction n using Nat.twoStepInduction with
  | zero => simp [realPower]
  | one => simp [realPower]
  | more n h₀ h₁ =>
    have h : w ^ 2 = (↑(2 * w.re) : ℂ) * w - ↑(normSq w) := by
      apply Complex.ext <;> simp [pow_two, mul_re, mul_im, normSq_apply] <;> ring
    have he : w ^ (n + 2) =
        (↑(2 * w.re) : ℂ) * w ^ (n + 1) - (↑(normSq w) : ℂ) * w ^ n := by
      conv_lhs => rw [pow_add, h, mul_sub]
      rw [pow_succ w n]
      ring
    rw [realPower, h₀, h₁, he, sub_re]
    simp [mul_re]

private lemma sum_conj_mul_re_nonneg {α : Type*} (S : Finset α) (w : α → ℂ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, (w i * star (w j)).re := by
  have h (z u : ℂ) : (z * star u).re = z.re * u.re + z.im * u.im := by
    simp [mul_re]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma sum_realPower_nonneg {α : Type*} (S : Finset α) (w : α → ℂ)
    (b : α → ℝ) (n : ℕ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, b i * b j *
      realPower (w i * star (w j)).re (normSq (w i * star (w j))) n := by
  convert sum_conj_mul_re_nonneg S (fun i ↦ (↑(b i) : ℂ) * w i ^ n) using 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [realPower_eq]
  have he : ((↑(b i) : ℂ) * w i ^ n) * star ((↑(b j) : ℂ) * w j ^ n) =
      (↑(b i * b j) : ℂ) * (w i ^ n * star (w j) ^ n) := by
    simp only [star_mul', star_pow, star_def, conj_ofReal, ofReal_mul]
    ring
  rw [he, mul_pow]
  simp [mul_re]

/-- The needed Legendre polynomials and their ordinary derivatives. -/
private noncomputable def legendreDerivative : ℕ → ℕ → ℝ → ℝ
  | 1, 0, x => x
  | 1, 1, _ => 1
  | 2, 0, x => 3 * x ^ 2 / 2 - 1 / 2
  | 2, 1, x => 3 * x
  | 2, 2, _ => 3
  | 3, 0, x => 5 * x ^ 3 / 2 - 3 * x / 2
  | 3, 1, x => 15 * x ^ 2 / 2 - 3 / 2
  | 3, 2, x => 15 * x
  | 3, 3, _ => 15
  | 4, 0, x => 35 * x ^ 4 / 8 - 15 * x ^ 2 / 4 + 3 / 8
  | 4, 1, x => 35 * x ^ 3 / 2 - 15 * x / 2
  | 4, 2, x => 105 * x ^ 2 / 2 - 15 / 2
  | 4, 3, x => 105 * x
  | 4, 4, _ => 105
  | 5, 0, x => 63 * x ^ 5 / 8 - 35 * x ^ 3 / 4 + 15 * x / 8
  | 5, 1, x => 315 * x ^ 4 / 8 - 105 * x ^ 2 / 4 + 15 / 8
  | 5, 2, x => 315 * x ^ 3 / 2 - 105 * x / 2
  | 5, 3, x => 945 * x ^ 2 / 2 - 105 / 2
  | 5, 4, x => 945 * x
  | 5, 5, _ => 945
  | 9, 0, x => 12155 * x ^ 9 / 128 - 6435 * x ^ 7 / 32 + 9009 * x ^ 5 / 64 - 1155 * x ^ 3 / 32
      + 315 * x / 128
  | 9, 1, x => 109395 * x ^ 8 / 128 - 45045 * x ^ 6 / 32 + 45045 * x ^ 4 / 64 - 3465 * x ^ 2 / 32
      + 315 / 128
  | 9, 2, x => 109395 * x ^ 7 / 16 - 135135 * x ^ 5 / 16 + 45045 * x ^ 3 / 16 - 3465 * x / 16
  | 9, 3, x => 765765 * x ^ 6 / 16 - 675675 * x ^ 4 / 16 + 135135 * x ^ 2 / 16 - 3465 / 16
  | 9, 4, x => 2297295 * x ^ 5 / 8 - 675675 * x ^ 3 / 4 + 135135 * x / 8
  | 9, 5, x => 11486475 * x ^ 4 / 8 - 2027025 * x ^ 2 / 4 + 135135 / 8
  | 9, 6, x => 11486475 * x ^ 3 / 2 - 2027025 * x / 2
  | 9, 7, x => 34459425 * x ^ 2 / 2 - 2027025 / 2
  | 9, 8, x => 34459425 * x
  | 9, 9, _ => 34459425
  | _, _, _ => 0

private noncomputable def legendreFactor (k m : ℕ) : ℝ :=
  if m = 0 then 1 else 2 * ((k - m).factorial : ℝ) / ((k + m).factorial : ℝ)

private lemma legendreFactor_nonneg (k m : ℕ) : 0 ≤ legendreFactor k m := by
  unfold legendreFactor
  split <;> positivity

set_option maxHeartbeats 3000000 in
-- Expanding the degree-nine addition identity takes more than the default budget.
/-- The addition identities for the degrees used by the bound polynomial. -/
private lemma legendre_addition (k : ℕ)
    (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 9) (z t a : ℝ) :
    legendreDerivative k 0 (z * t + a) =
      ∑ m ∈ Finset.range (k + 1), legendreFactor k m *
        (legendreDerivative k m z * legendreDerivative k m t *
          realPower a ((1 - z ^ 2) * (1 - t ^ 2)) m) := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [legendreDerivative, legendreFactor, Nat.factorial_succ, realPower,
      Finset.sum_range_succ] <;> ring

private def plane (v : V) : ℂ := ⟨v 1, v 2⟩

private lemma inner_coordinates (v w : V) :
    ⟪v, w⟫_ℝ = v 0 * w 0 + (plane v * star (plane w)).re := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
    plane, mul_re]
  ring

private lemma plane_normSq (v : V) (hv : ⟪v, v⟫_ℝ = 1) :
    normSq (plane v) = 1 - (v 0) ^ 2 := by
  rw [inner_coordinates] at hv
  simp only [normSq_apply, mul_re, star_def, conj_re, conj_im] at hv ⊢
  linarith

private lemma sum_legendre_nonneg {α : Type*} (S : Finset α) (v : α → V)
    (hv : ∀ i ∈ S, ⟪v i, v i⟫_ℝ = 1) (k : ℕ)
    (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 9) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, legendreDerivative k 0 ⟪v i, v j⟫_ℝ := by
  have heq (i : α) (hi : i ∈ S) (j : α) (hj : j ∈ S) :
      legendreDerivative k 0 ⟪v i, v j⟫_ℝ =
        ∑ m ∈ Finset.range (k + 1), legendreFactor k m *
          (legendreDerivative k m (v i 0) * legendreDerivative k m (v j 0) *
            realPower (plane (v i) * star (plane (v j))).re
              (normSq (plane (v i) * star (plane (v j)))) m) := by
    rw [inner_coordinates, legendre_addition k hk, normSq_mul, star_def, normSq_conj,
      plane_normSq _ (hv i hi), plane_normSq _ (hv j hj)]
  simp_rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (heq i hi)]
  simp_rw [Finset.sum_comm (s := S) (t := Finset.range (k + 1))]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  exact mul_nonneg (legendreFactor_nonneg k m)
    (sum_realPower_nonneg S (fun i ↦ plane (v i)) (fun i ↦ legendreDerivative k m (v i 0)) m)

private lemma boundPoly_expansion (x : ℝ) :
    boundPoly x = 1 + (8 / 5 : ℝ) * legendreDerivative 1 0 x +
      (87 / 25 : ℝ) * legendreDerivative 2 0 x + (33 / 20 : ℝ) * legendreDerivative 3 0 x +
      (49 / 25 : ℝ) * legendreDerivative 4 0 x + (1 / 10 : ℝ) * legendreDerivative 5 0 x +
      (8 / 25 : ℝ) * legendreDerivative 9 0 x := by
  unfold boundPoly
  simp only [legendreDerivative]
  ring

private lemma sum_boundPoly_lower (S : Finset V) (hv : ∀ v ∈ S, ⟪v, v⟫_ℝ = 1) :
    (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, ∑ y ∈ S, boundPoly ⟪x, y⟫_ℝ := by
  have h₁ := sum_legendre_nonneg S id hv 1 (by decide)
  have h₂ := sum_legendre_nonneg S id hv 2 (by decide)
  have h₃ := sum_legendre_nonneg S id hv 3 (by decide)
  have h₄ := sum_legendre_nonneg S id hv 4 (by decide)
  have h₅ := sum_legendre_nonneg S id hv 5 (by decide)
  have h₉ := sum_legendre_nonneg S id hv 9 (by decide)
  simp only [id] at h₁ h₂ h₃ h₄ h₅ h₉
  simp_rw [boundPoly_expansion, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← pow_two]
  linarith only [h₁, h₂, h₃, h₄, h₅, h₉]

private lemma boundPoly_nonpos_interval_1 (x : ℝ) (ha : (-59 / 100 : ℝ) ≤ x)
    (hb : x ≤ (-363 / 800 : ℝ)) : boundPoly x ≤ 0 := by
  apply neg_nonneg.mp
  let u := x - (-59 / 100)
  let v := (-363 / 800) - x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb
  calc
    0 ≤ (147600980379480801411072 / 10859466397211546945 : ℝ) * v ^ 9
        + (30124727886616319457492992 / 10859466397211546945 : ℝ) * u * v ^ 8
        + (164335135280532102771638272 / 10859466397211546945 : ℝ) * u ^ 2 * v ^ 7
        + (377370720993362906026934272 / 10859466397211546945 : ℝ) * u ^ 3 * v ^ 6
        + (467187852836809284635308032 / 10859466397211546945 : ℝ) * u ^ 4 * v ^ 5
        + (335734048115626952699401728 / 10859466397211546945 : ℝ) * u ^ 5 * v ^ 4
        + (142438357444574377167150208 / 10859466397211546945 : ℝ) * u ^ 6 * v ^ 3
        + (36902475576693600151288528 / 10859466397211546945 : ℝ) * u ^ 7 * v ^ 2
        + (14094921942228951689794381 / 21718932794423093890 : ℝ) * u ^ 8 * v
        + (16385679185196761910471413 / 173751462355384751120 : ℝ) * u ^ 9 := by positivity
    _ = -boundPoly x := by dsimp [u, v]; unfold boundPoly; ring

private lemma boundPoly_nonpos_interval_2 (x : ℝ) (ha : (-363 / 800 : ℝ) ≤ x)
    (hb : x ≤ (-127 / 400 : ℝ)) : boundPoly x ≤ 0 := by
  apply neg_nonneg.mp
  let u := x - (-363 / 800)
  let v := (-127 / 400) - x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb
  calc
    0 ≤ (16385679185196761910471413 / 173751462355384751120 : ℝ) * v ^ 9
        + (91091424897855050435065193 / 86875731177692375560 : ℝ) * u * v ^ 8
        + (71614212705632843827176197 / 10859466397211546945 : ℝ) * u ^ 2 * v ^ 7
        + (273079197642578730562203194 / 10859466397211546945 : ℝ) * u ^ 3 * v ^ 6
        + (633614769498503661607292278 / 10859466397211546945 : ℝ) * u ^ 4 * v ^ 5
        + (912579210140576709844427324 / 10859466397211546945 : ℝ) * u ^ 5 * v ^ 4
        + (821017100729453762760710928 / 10859466397211546945 : ℝ) * u ^ 6 * v ^ 3
        + (449387917786154215804555296 / 10859466397211546945 : ℝ) * u ^ 7 * v ^ 2
        + (137027594404664789934013392 / 10859466397211546945 : ℝ) * u ^ 8 * v
        + (17864698613753172967145504 / 10859466397211546945 : ℝ) * u ^ 9 := by positivity
    _ = -boundPoly x := by dsimp [u, v]; unfold boundPoly; ring

private lemma boundPoly_nonpos_interval_3 (x : ℝ) (ha : (-127 / 400 : ℝ) ≤ x)
    (hb : x ≤ (-9 / 200 : ℝ)) : boundPoly x ≤ 0 := by
  apply neg_nonneg.mp
  let u := x - (-127 / 400)
  let v := (-9 / 200) - x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb
  calc
    0 ≤ (558271831679786655223297 / 173751462355384751120 : ℝ) * v ^ 9
        + (3254557402531345160076591 / 86875731177692375560 : ℝ) * u * v ^ 8
        + (1969510723782685522931097 / 10859466397211546945 : ℝ) * u ^ 2 * v ^ 7
        + (5147806961411066773906662 / 10859466397211546945 : ℝ) * u ^ 3 * v ^ 6
        + (7944803273044982832896062 / 10859466397211546945 : ℝ) * u ^ 4 * v ^ 5
        + (7460195040302924232870308 / 10859466397211546945 : ℝ) * u ^ 5 * v ^ 4
        + (4234076762326218640928848 / 10859466397211546945 : ℝ) * u ^ 6 * v ^ 3
        + (1390157758496314093916128 / 10859466397211546945 : ℝ) * u ^ 7 * v ^ 2
        + (239105600394051896198288 / 10859466397211546945 : ℝ) * u ^ 8 * v
        + (17078921466057047320288 / 10859466397211546945 : ℝ) * u ^ 9 := by positivity
    _ = -boundPoly x := by dsimp [u, v]; unfold boundPoly; ring

private lemma boundPoly_nonpos_interval_4 (x : ℝ) (ha : (-9 / 200 : ℝ) ≤ x)
    (hb : x ≤ (73 / 800 : ℝ)) : boundPoly x ≤ 0 := by
  apply neg_nonneg.mp
  let u := x - (-9 / 200)
  let v := (73 / 800) - x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb
  calc
    0 ≤ (8744407790621208227987456 / 10859466397211546945 : ℝ) * v ^ 9
        + (56838471472509025651068928 / 10859466397211546945 : ℝ) * u * v ^ 8
        + (151704819717318645367107584 / 10859466397211546945 : ℝ) * u ^ 2 * v ^ 7
        + (220135600116011699952284672 / 10859466397211546945 : ℝ) * u ^ 3 * v ^ 6
        + (216525899552195531051107456 / 10859466397211546945 : ℝ) * u ^ 4 * v ^ 5
        + (212008070558985700700640992 / 10859466397211546945 : ℝ) * u ^ 5 * v ^ 4
        + (224154717809903921015835696 / 10859466397211546945 : ℝ) * u ^ 6 * v ^ 3
        + (172799764275314809150942788 / 10859466397211546945 : ℝ) * u ^ 7 * v ^ 2
        + (293708419315839442982263791 / 43437865588846187780 : ℝ) * u ^ 8 * v
        + (204395412546284570988543497 / 173751462355384751120 : ℝ) * u ^ 9 := by positivity
    _ = -boundPoly x := by dsimp [u, v]; unfold boundPoly; ring

private lemma boundPoly_nonpos_interval_5 (x : ℝ) (ha : (73 / 800 : ℝ) ≤ x)
    (hb : x ≤ (91 / 400 : ℝ)) : boundPoly x ≤ 0 := by
  apply neg_nonneg.mp
  let u := x - (73 / 800)
  let v := (91 / 400) - x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb
  calc
    0 ≤ (204395412546284570988543497 / 173751462355384751120 : ℝ) * v ^ 9
        + (1252141874284882252932363891 / 86875731177692375560 : ℝ) * u * v ^ 8
        + (837524799928518176118779097 / 10859466397211546945 : ℝ) * u ^ 2 * v ^ 7
        + (2555813568144950985112804062 / 10859466397211546945 : ℝ) * u ^ 3 * v ^ 6
        + (4895810673424420947732742862 / 10859466397211546945 : ℝ) * u ^ 4 * v ^ 5
        + (6107492287760240631348241108 / 10859466397211546945 : ℝ) * u ^ 5 * v ^ 4
        + (4966851132705086637659751248 / 10859466397211546945 : ℝ) * u ^ 6 * v ^ 3
        + (2541949114913411559450636128 / 10859466397211546945 : ℝ) * u ^ 7 * v ^ 2
        + (743635890693536389498543888 / 10859466397211546945 : ℝ) * u ^ 8 * v
        + (94824174939456333902491488 / 10859466397211546945 : ℝ) * u ^ 9 := by positivity
    _ = -boundPoly x := by dsimp [u, v]; unfold boundPoly; ring

private lemma boundPoly_nonpos_interval_6 (x : ℝ) (ha : (91 / 400 : ℝ) ≤ x)
    (hb : x ≤ (1 / 2 : ℝ)) : boundPoly x ≤ 0 := by
  apply neg_nonneg.mp
  let u := x - (91 / 400)
  let v := (1 / 2) - x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb
  calc
    0 ≤ (2963255466858010434452859 / 173751462355384751120 : ℝ) * v ^ 9
        + (838266360920506434664205 / 4343786558884618778 : ℝ) * u * v ^ 8
        + (2029807182323340518078000 / 2171893279442309389 : ℝ) * u ^ 2 * v ^ 7
        + (5491272048527540186000000 / 2171893279442309389 : ℝ) * u ^ 3 * v ^ 6
        + (9073218884378052808000000 / 2171893279442309389 : ℝ) * u ^ 4 * v ^ 5
        + (9373525935800696000000000 / 2171893279442309389 : ℝ) * u ^ 5 * v ^ 4
        + (5911917754070400000000000 / 2171893279442309389 : ℝ) * u ^ 6 * v ^ 3
        + (2081618627712000000000000 / 2171893279442309389 : ℝ) * u ^ 7 * v ^ 2
        + (313678636800000000000000 / 2171893279442309389 : ℝ) * u ^ 8 * v
        + (47360000000000000000 / 2171893279442309389 : ℝ) * u ^ 9 := by positivity
    _ = -boundPoly x := by dsimp [u, v]; unfold boundPoly; ring

private lemma boundPoly_nonpos (x : ℝ) (ha : -(59 / 100 : ℝ) ≤ x)
    (hb : x ≤ (1 / 2 : ℝ)) : boundPoly x ≤ 0 := by
  by_cases h1 : x ≤ (-363 / 800 : ℝ)
  · exact boundPoly_nonpos_interval_1 x (by linarith only [ha]) h1
  by_cases h2 : x ≤ (-127 / 400 : ℝ)
  · exact boundPoly_nonpos_interval_2 x (le_of_not_ge h1) h2
  by_cases h3 : x ≤ (-9 / 200 : ℝ)
  · exact boundPoly_nonpos_interval_3 x (le_of_not_ge h2) h3
  by_cases h4 : x ≤ (73 / 800 : ℝ)
  · exact boundPoly_nonpos_interval_4 x (le_of_not_ge h3) h4
  by_cases h5 : x ≤ (91 / 400 : ℝ)
  · exact boundPoly_nonpos_interval_5 x (le_of_not_ge h4) h5
  exact boundPoly_nonpos_interval_6 x (le_of_not_ge h5) hb

private noncomputable def capDerivative (x : ℝ) : ℝ :=
  (-109395 * x ^ 8 + 180180 * x ^ 6 - 91665 * x ^ 4 + 13720 * x ^ 3 + 9960 * x ^ 2 -
    1704 * x - 40) / 400

private lemma capDerivative_nonneg (x : ℝ) (ha : (59 / 100 : ℝ) ≤ x) (hb : x ≤ 1) :
    0 ≤ capDerivative x := by
  let u := x - (59 / 100)
  let v := (1) - x
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hv : 0 ≤ v := sub_nonneg.mpr hb
  calc
    0 ≤ (251947797225820841 / 638794018329680 : ℝ) * v ^ 8
        + (72157057550519990 / 7984925229121 : ℝ) * u * v ^ 7
        + (589587015817948000 / 7984925229121 : ℝ) * u ^ 2 * v ^ 6
        + (2370068236717600000 / 7984925229121 : ℝ) * u ^ 3 * v ^ 5
        + (5255939245246250000 / 7984925229121 : ℝ) * u ^ 4 * v ^ 4
        + (6586006016500000000 / 7984925229121 : ℝ) * u ^ 5 * v ^ 3
        + (4401152925000000000 / 7984925229121 : ℝ) * u ^ 6 * v ^ 2
        + (1250181000000000000 / 7984925229121 : ℝ) * u ^ 7 * v
        + (26400000000000000 / 7984925229121 : ℝ) * u ^ 8 := by positivity
    _ = capDerivative x := by dsimp [u, v]; unfold capDerivative; ring

private lemma capPoly_deriv (x : ℝ) : HasDerivAt capPoly (capDerivative x) x := by
  have h : capPoly = fun y : ℝ ↦
      (-12155 * y ^ 9 + 25740 * y ^ 7 - 18333 * y ^ 5 + 3430 * y ^ 4 + 3320 * y ^ 3 -
        852 * y ^ 2 - 40 * y - 2) / 400 := by
    funext y
    unfold capPoly boundPoly
    ring
  rw [h]
  have h₉ := ((hasDerivAt_id x).pow 9).const_mul (-12155 : ℝ)
  have h₇ := ((hasDerivAt_id x).pow 7).const_mul (25740 : ℝ)
  have h₅ := ((hasDerivAt_id x).pow 5).const_mul (18333 : ℝ)
  have h₄ := ((hasDerivAt_id x).pow 4).const_mul (3430 : ℝ)
  have h₃ := ((hasDerivAt_id x).pow 3).const_mul (3320 : ℝ)
  have h₂ := ((hasDerivAt_id x).pow 2).const_mul (852 : ℝ)
  have h₁ := (hasDerivAt_id x).const_mul (40 : ℝ)
  have hsum := ((((((h₉.add h₇).sub h₅).add h₄).add h₃).sub h₂).sub h₁).sub_const 2
  convert hsum.div_const 400 using 1
  · funext y
    simp [id]
  · unfold capDerivative
    norm_num [id]
    ring

private lemma capPoly_monotone : MonotoneOn capPoly (Set.Icc (59 / 100 : ℝ) 1) := by
  have hd : Differentiable ℝ capPoly := fun x ↦ (capPoly_deriv x).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn
    hd.differentiableOn fun x hx ↦ ?_
  rw [(capPoly_deriv x).deriv]
  exact capDerivative_nonneg x (interior_subset hx).1 (interior_subset hx).2

private lemma sum_rows_le {α : Type*} (S : Finset α) (f : α → α → ℝ) (B : ℝ)
    (h : ∀ i ∈ S, f i i ≤ B)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i j ≤ 0) :
    ∑ i ∈ S, ∑ j ∈ S, f i j ≤ (S.card : ℝ) * B := by
  classical
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [← Finset.sum_erase_add _ _ hi]
  refine add_le_of_nonpos_of_le (Finset.sum_nonpos fun j hj ↦ ?_) (h i hi)
  exact hoff i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm

/-- A degree-three bound on codes on the unit circle at cutoff one quarter. -/
private lemma circle_card_le_four {α : Type*} (S : Finset α) (w : α → ℂ)
    (hw : ∀ i ∈ S, normSq (w i) = 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (w i * star (w j)).re ≤ 1 / 4) :
    S.card ≤ 4 := by
  let f (t : ℝ) := (t + 4 / 5) ^ 2 * (t - 1 / 4)
  have hnorm (i : α) (hi : i ∈ S) (j : α) (hj : j ∈ S) :
      normSq (w i * star (w j)) = 1 := by
    rw [normSq_mul, star_def, normSq_conj, hw i hi, hw j hj, one_mul]
  have hid (z : ℂ) (hz : normSq z = 1) :
      f z.re = 103 / 200 + (99 / 100) * realPower z.re (normSq z) 1 +
        (27 / 40) * realPower z.re (normSq z) 2 +
        (1 / 4) * realPower z.re (normSq z) 3 := by
    rw [hz]
    simp only [realPower, f]
    ring
  let R (n : ℕ) := ∑ i ∈ S, ∑ j ∈ S,
    realPower (w i * star (w j)).re (normSq (w i * star (w j))) n
  have hR (n : ℕ) : 0 ≤ R n := by
    simpa [R] using sum_realPower_nonneg S w (fun _ ↦ 1) n
  have heq : ∑ i ∈ S, ∑ j ∈ S, f (w i * star (w j)).re =
      (103 / 200) * (S.card : ℝ) ^ 2 + (99 / 100) * R 1 +
        (27 / 40) * R 2 + (1 / 4) * R 3 := by
    have h := Finset.sum_congr rfl fun i hi ↦
      Finset.sum_congr rfl fun j hj ↦ hid (w i * star (w j)) (hnorm i hi j hj)
    rw [h]
    simp_rw [R, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hdiag (i : α) (hi : i ∈ S) : f (w i * star (w i)).re ≤ 243 / 100 := by
    have h : (w i * star (w i)).re = normSq (w i) := by
      simp [mul_re, normSq_apply]
    rw [h, hw i hi]
    norm_num [f]
  have hupper := sum_rows_le S (fun i j ↦ f (w i * star (w j)).re) (243 / 100)
    hdiag fun i hi j hj hij ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (sub_nonpos.mpr (hsep i hi j hj hij))
  rw [heq] at hupper
  by_contra! h
  have hcard : (5 : ℝ) ≤ S.card := by exact_mod_cast h
  nlinarith only [hupper, hR 1, hR 2, hR 3, hcard,
    mul_nonneg (sub_nonneg.mpr hcard) (show 0 ≤ (S.card : ℝ) by positivity)]

private noncomputable def pole : V := EuclideanSpace.single 0 1

private lemma inner_pole (v : V) : ⟪pole, v⟫_ℝ = v 0 := by
  simp [pole, EuclideanSpace.inner_single_left]

private lemma norm_pole : ‖pole‖ = 1 := by simp [pole, PiLp.norm_single]

private lemma re_projection_le (a b r s : ℝ) (ha : 59 / 100 ≤ a) (ha' : a ≤ 1)
    (hb : 59 / 100 ≤ b) (hb' : b ≤ 1)
    (hr : 0 ≤ r) (hr' : r ^ 2 = 1 - a ^ 2)
    (hs : 0 ≤ s) (hs' : s ^ 2 = 1 - b ^ 2) :
    1 / 2 - a * b ≤ r * s / 4 := by
  have radial (x t : ℝ) (hx : 59 / 100 ≤ x) (hx' : x ≤ 1)
      (ht : 0 ≤ t) (ht' : t ^ 2 = 1 - x ^ 2) : (39 / 20) * (1 - x) ≤ t := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ (39 / 20 : ℝ) * (1 - x)) ht).mp
    nlinarith only [ht', mul_nonneg (sub_nonneg.mpr hx')
      (show 0 ≤ 1 + x - (39 / 20 : ℝ) ^ 2 * (1 - x) by linarith)]
  have hm := mul_le_mul (radial a r ha ha' hr hr') (radial b s hb hb' hs hs')
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hb')) hr
  have h₁ := mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ b - (39 / 20 : ℝ) ^ 2 / 4 * (1 - b) by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ (59 / 100 : ℝ) - (39 / 20 : ℝ) ^ 2 / 4 * (1 - 59 / 100) by norm_num)
  nlinarith only [hm, h₁, h₂]

/-- At most four separated unit vectors can have height at least 59 / 100 above the equator. -/
private lemma cap_card_le_four {α : Type*} (S : Finset α) (v : α → V) (c : V)
    (hc : ‖c‖ = 1) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪v i, v j⟫_ℝ ≤ 1 / 2)
    (hcap : ∀ i ∈ S, 59 / 100 ≤ ⟪c, v i⟫_ℝ) : S.card ≤ 4 := by
  classical
  let R := (ℝ ∙ (c - pole))ᗮ.reflection
  have hR : R c = pole := Submodule.reflection_sub (hc.trans norm_pole.symm)
  let u (i : α) := R (v i)
  have hu (i : α) (hi : i ∈ S) : ⟪u i, u i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [u, hv i hi]
  have ht (i : α) (hi : i ∈ S) : (59 / 100 : ℝ) ≤ u i 0 := by
    rw [← inner_pole, ← hR]
    simp only [u, R.inner_map_map]
    exact hcap i hi
  have ht' (i : α) (hi : i ∈ S) : u i 0 ≤ 1 := by
    rw [← inner_pole, ← hR]
    simp only [u, R.inner_map_map]
    simpa [hc, hv i hi] using (le_abs_self ⟪c, v i⟫_ℝ).trans (abs_real_inner_le_norm c (v i))
  have hrad (i : α) (hi : i ∈ S) : normSq (plane (u i)) = 1 - (u i 0) ^ 2 :=
    plane_normSq _ (hu i hi)
  have hsep' (i : α) (hi : i ∈ S) (j : α) (hj : j ∈ S) (hij : i ≠ j) :
      u i 0 * u j 0 + (plane (u i) * star (plane (u j))).re ≤ 1 / 2 := by
    rw [← inner_coordinates]
    simp only [u, R.inner_map_map]
    exact hsep i hi j hj hij
  by_cases hzero : ∃ i ∈ S, normSq (plane (u i)) = 0
  · obtain ⟨i, hi, hz⟩ := hzero
    have hp : plane (u i) = 0 := normSq_eq_zero.mp hz
    have ht1 : u i 0 = 1 := by nlinarith only [hrad i hi, hz, ht i hi]
    have hsub : S ⊆ {i} := by
      intro j hj
      rw [Finset.mem_singleton]
      by_contra hji
      have h := hsep' i hi j hj (Ne.symm hji)
      simp only [hp, zero_mul, zero_re, ht1, one_mul, add_zero] at h
      linarith [ht j hj]
    exact (Finset.card_le_card hsub).trans (by simp)
  let r (i : α) := Real.sqrt (normSq (plane (u i)))
  have hrsq (i : α) : r i ^ 2 = normSq (plane (u i)) := Real.sq_sqrt (normSq_nonneg _)
  have hr (i : α) (hi : i ∈ S) : 0 < r i :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (normSq_nonneg _) (fun hh ↦ hzero ⟨i, hi, hh.symm⟩))
  let w (i : α) := (↑(r i) : ℂ)⁻¹ * plane (u i)
  have hw (i : α) (hi : i ∈ S) : normSq (w i) = 1 := by
    simp only [w, normSq_mul, normSq_inv, normSq_ofReal, ← pow_two, ← hrsq]
    exact inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt (hr i hi)))
  refine circle_card_le_four S w hw fun i hi j hj hij ↦ ?_
  have hid : (w i * star (w j)).re =
      (plane (u i) * star (plane (u j))).re / (r i * r j) := by
    have hh : w i * star (w j) = (↑((r i * r j)⁻¹) : ℂ) *
        (plane (u i) * star (plane (u j))) := by
      simp only [w, star_mul', star_inv₀, star_def, conj_ofReal, ofReal_inv, ofReal_mul,
        mul_inv_rev]
      ring
    rw [hh, div_eq_mul_inv]
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    ring
  rw [hid, div_le_iff₀ (mul_pos (hr i hi) (hr j hj))]
  have h := re_projection_le (u i 0) (u j 0) (r i) (r j) (ht i hi) (ht' i hi)
    (ht j hj) (ht' j hj) (hr i hi).le ((hrsq i).trans (hrad i hi))
    (hr j hj).le ((hrsq j).trans (hrad j hj))
  linarith only [hsep' i hi j hj hij, h]


/-- The projection of a positively weighted sum is bounded by its squared norm. -/
private lemma weighted_height {n : ℕ} {v : Fin n → V} {c : V} (hc : ‖c‖ = 1)
    (hv : ∀ i, ‖v i‖ = 1) (hs : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ ≤ 1 / 2)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    2 * (∑ i, w i * ⟪c, v i⟫_ℝ) ^ 2 ≤ (∑ i, w i) ^ 2 + ∑ i, w i ^ 2 := by
  classical
  let z := ∑ i, w i • v i
  have hc' : ⟪c, c⟫_ℝ = 1 := by simp [hc]
  have hcs := real_inner_mul_inner_self_le c z
  rw [hc', one_mul] at hcs
  have hz : ⟪c, z⟫_ℝ = ∑ i, w i * ⟪c, v i⟫_ℝ := by
    simp only [z, inner_sum, inner_smul_right]
  rw [hz, ← pow_two] at hcs
  have hd (i : Fin n) : ⟪v i, v i⟫_ℝ = 1 := by
    simp [hv i]
  have hzz : ⟪z, z⟫_ℝ = ∑ i, ∑ j, w i * w j * ⟪v i, v j⟫_ℝ := by
    simp only [z, sum_inner, inner_sum, real_inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (v j) (v i)]; ring
  have hbound : ⟪z, z⟫_ℝ ≤ ((∑ i, w i) ^ 2 + ∑ i, w i ^ 2) / 2 := by
    rw [hzz]
    calc
      _ ≤ ∑ i, ∑ j, (w i * w j / 2 + if i = j then w j ^ 2 / 2 else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        by_cases h : i = j
        · subst j
          rw [hd, mul_one, ite_eq_left rfl]
          nlinarith only []
        · simp only [ite_eq_right h, add_zero]
          have hh := mul_le_mul_of_nonneg_left (hs i j h) (mul_nonneg (hw i) (hw j))
          rwa [mul_one_div] at hh
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp_rw [← Finset.sum_div]
        rw [← Finset.sum_mul_sum, ← pow_two, add_div]
  linarith only [hcs, hbound]

/-- Exact numerator of the cap polynomial at the right endpoint of grid cell `b`. -/
private def cellNumerator (b : ℕ) : ℤ :=
  let j : ℤ := (b : ℤ) + 1
  (-12155) * j ^ 9 + 25740 * j ^ 7 * 200 ^ 2 - 18333 * j ^ 5 * 200 ^ 4 + 3430 * j ^ 4 * 200 ^ 5 +
    3320 * j ^ 3 * 200 ^ 6 - 852 * j ^ 2 * 200 ^ 7 - 40 * j * 200 ^ 8 - 2 * 200 ^ 9

private def scoreDenominator : ℕ := 400 * 200 ^ 9

private lemma cellNumerator_eq (b : ℕ) :
    capPoly ((b + 1 : ℝ) / 200) = (cellNumerator b : ℝ) / scoreDenominator := by
  unfold capPoly boundPoly cellNumerator scoreDenominator
  push_cast
  ring

/-- Upper bounds at the grid endpoints, in units of one hundred-thousandth. -/
private def cellUpperTable : Array ℕ :=
  #[0, 151, 354, 592, 866, 1180, 1536, 1938, 2389, 2892, 3450, 4067, 4746, 5490,
    6303, 7189, 8151, 9192, 10317, 11530, 12832, 14230, 15725, 17322, 19024, 20835,
    22758, 24797, 26955, 29236, 31642, 34176, 36841, 39640, 42576, 45651, 48866, 52224,
    55726, 59373, 63167, 67108, 71196, 75432, 79814, 84342, 89014, 93828, 98782, 103873,
    109098, 114451, 119927, 125522, 131229, 137040, 142948, 148943, 155015, 161155,
    167349, 173585, 179849, 186126, 192400, 198651, 204862, 211013, 217080, 223041,
    228870, 234542, 240027, 245295, 250315, 255052, 259471, 263532, 267197, 270422,
    273163, 275373, 277000]

private def cellUpper (b : ℕ) : ℕ := cellUpperTable[b - 117]?.getD 0

private lemma cellUpper_checked : ∀ i : Fin 83,
    100000 * cellNumerator (117 + i) ≤ (cellUpper (117 + i) : ℤ) * scoreDenominator := by
  decide +kernel

private lemma cellUpper_spec {b : ℕ} (ha : 117 ≤ b) (hb : b ≤ 199) :
    capPoly ((b + 1 : ℝ) / 200) ≤ (cellUpper b : ℝ) / 100000 := by
  have h := cellUpper_checked ⟨b - 117, by omega⟩
  change 100000 * cellNumerator (117 + (b - 117)) ≤
    (cellUpper (117 + (b - 117)) : ℤ) * scoreDenominator at h
  rw [Nat.add_sub_of_le ha] at h
  have h' : 100000 * (cellNumerator b : ℝ) ≤ (cellUpper b : ℝ) * scoreDenominator := by
    exact_mod_cast h
  rw [cellNumerator_eq, div_le_div_iff₀ (by norm_num [scoreDenominator]) (by norm_num)]
  simpa only [mul_comm] using h'

/-- Positive weights obtained by subtracting a common threshold from prefix heights. -/
private def cellWeights {n : ℕ} (a : Fin n → ℕ) (k : Fin (n + 1)) (i : Fin n) : ℕ :=
  if i.val < k.val then
    (k.val + 1) * a i - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val), a j
  else 0

private def weightAllows {n : ℕ} (a w : Fin n → ℕ) : Prop :=
  2 * (∑ i, w i * a i) ^ 2 ≤ 200 ^ 2 * ((∑ i, w i) ^ 2 + ∑ i, w i ^ 2)

private instance instDecidableWeightAllows {n : ℕ} (a w : Fin n → ℕ) :
    Decidable (weightAllows a w) :=
  inferInstanceAs (Decidable (_ ≤ _))

private lemma weightAllows_of_height {n : ℕ} {v : Fin n → V} {c : V} (hc : ‖c‖ = 1)
    (hv : ∀ i, ‖v i‖ = 1) (hs : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ ≤ 1 / 2)
    (a w : Fin n → ℕ) (ha : ∀ i, (a i : ℝ) / 200 ≤ ⟪c, v i⟫_ℝ) :
    weightAllows a w := by
  have h := weighted_height hc hv hs (fun i ↦ (w i : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
  have hle : (∑ i, (w i : ℝ) * a i) / 200 ≤ ∑ i, (w i : ℝ) * ⟪c, v i⟫_ℝ := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ha i) (Nat.cast_nonneg _)
  have hnonneg : 0 ≤ (∑ i, (w i : ℝ) * a i) / 200 := by positivity
  have hsq := (sq_le_sq₀ hnonneg (hnonneg.trans hle)).mpr hle
  have hb : 2 * (∑ i, (w i : ℝ) * a i) ^ 2 ≤
      200 ^ 2 * ((∑ i, (w i : ℝ)) ^ 2 + ∑ i, (w i : ℝ) ^ 2) := by
    rw [div_pow] at hsq
    linarith only [hsq, h]
  unfold weightAllows
  exact_mod_cast hb

/-- Select an axis along which the upper bound on the summand varies most. -/
private def splitAxis {n : ℕ} (a b : Fin n → ℕ) : Option (Fin n) :=
  (List.finRange n).foldl (fun best i ↦
    if a i < b i then
      match best with
      | none => some i
      | some j =>
        if cellUpper (b j) - cellUpper (a j - 1) < cellUpper (b i) - cellUpper (a i - 1)
        then some i else best
    else best) none

private def leftUpper {n : ℕ} (b : Fin n → ℕ) (i : Fin n) (m : ℕ) (j : Fin n) : ℕ :=
  if i ≤ j then min (b j) m else b j

private def rightLower {n : ℕ} (a : Fin n → ℕ) (i : Fin n) (m : ℕ) (j : Fin n) : ℕ :=
  if j ≤ i then max (a j) (m + 1) else a j

/-- Verify a box by polynomial bounds, a weighted height obstruction, or subdivision. -/
private def checkBox {n : ℕ} (a b : Fin n → ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if ∃ i : Fin n, b i + 1 < a i then true
    else if (∑ i, cellUpper (b i)) ≤ 288900 then true
    else if ∃ k : Fin (n + 1), ¬ weightAllows a (cellWeights a k) then true
    else
      match splitAxis a b with
      | none => false
      | some i =>
        let m := (a i + b i) / 2
        checkBox a (leftUpper b i m) fuel &&
          checkBox (rightLower a i m) b fuel

private lemma checkBox_sound {n : ℕ} {v : Fin n → V} {c : V} (hc : ‖c‖ = 1)
    (hv : ∀ i, ‖v i‖ = 1) (hs : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ ≤ 1 / 2)
    (horder : Antitone fun i ↦ ⟪c, v i⟫_ℝ)
    (hcap : ∀ i, ⟪c, v i⟫_ℝ ∈ Set.Icc (59 / 100 : ℝ) 1)
    (fuel : ℕ) (a b : Fin n → ℕ) (hcheck : checkBox a b fuel = true)
    (ha : ∀ i, (a i : ℝ) / 200 ≤ ⟪c, v i⟫_ℝ)
    (hb : ∀ i, ⟪c, v i⟫_ℝ ≤ (b i + 1 : ℝ) / 200)
    (hb' : ∀ i, b i ≤ 199) :
    ∑ i, capPoly ⟪c, v i⟫_ℝ ≤ 2889 / 1000 := by
  induction fuel generalizing a b with
  | zero => simp [checkBox] at hcheck
  | succ fuel ih =>
    simp only [checkBox] at hcheck
    split at hcheck
    · rename_i hh
      obtain ⟨i, hba⟩ := hh
      have hlt : (b i + 1 : ℝ) < a i := by exact_mod_cast hba
      linarith only [hlt, ha i, hb i]
    split at hcheck
    · rename_i hh
      have hle (i : Fin n) : capPoly ⟪c, v i⟫_ℝ ≤ (cellUpper (b i) : ℝ) / 100000 := by
        have hlow := (hcap i).1.trans (hb i)
        have hlo : (117 : ℝ) ≤ b i := by linarith only [hlow]
        have hhi : (b i : ℝ) ≤ 199 := by exact_mod_cast hb' i
        exact (capPoly_monotone (hcap i) ⟨hlow, by linarith only [hhi]⟩ (hb i)).trans
          (cellUpper_spec (by exact_mod_cast hlo) (hb' i))
      refine (Finset.sum_le_sum fun i _ ↦ hle i).trans ?_
      rw [← Finset.sum_div]
      have hh' : (∑ i, (cellUpper (b i) : ℝ)) ≤ 288900 := by exact_mod_cast hh
      linarith only [hh']
    split at hcheck
    · rename_i hh
      obtain ⟨k, hk⟩ := hh
      exact (hk (weightAllows_of_height hc hv hs a _ ha)).elim
    split at hcheck
    · contradiction
    · rename_i i _
      simp only [Bool.and_eq_true] at hcheck
      let m := (a i + b i) / 2
      by_cases hleft : ⟪c, v i⟫_ℝ ≤ (m + 1 : ℝ) / 200
      · refine ih a (leftUpper b i m) hcheck.1 ha ?_ ?_
        · intro j
          unfold leftUpper
          split
          · rename_i hij
            by_cases h : b j ≤ m
            · rw [min_eq_left h]
              exact hb j
            · rw [min_eq_right (le_of_not_ge h)]
              exact (horder hij).trans hleft
          · exact hb j
        · intro j
          unfold leftUpper
          split
          · exact (min_le_left _ _).trans (hb' j)
          · exact hb' j
      · refine ih (rightLower a i m) b hcheck.2 ?_ hb hb'
        intro j
        unfold rightLower
        split
        · rename_i hji
          by_cases h : m + 1 ≤ a j
          · rw [max_eq_left h]
            exact ha j
          · rw [max_eq_right (le_of_not_ge h), Nat.cast_add, Nat.cast_one]
            exact (le_of_not_ge hleft).trans (horder hji)
        · exact ha j

private lemma checkBox_split {n fuel : ℕ} {a b : Fin n → ℕ} (fallback : Fin n)
    (h : (splitAxis a b).isSome)
    (hl : let i := (splitAxis a b).getD fallback
      checkBox a (leftUpper b i ((a i + b i) / 2)) fuel = true)
    (hr : let i := (splitAxis a b).getD fallback
      checkBox (rightLower a i ((a i + b i) / 2)) b fuel = true) :
    checkBox a b (fuel + 1) = true := by
  rcases hi : splitAxis a b with _ | i
  · simp [hi] at h
  · simp [hi] at hl hr
    simp [checkBox, hi, hl, hr]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- The exact subdivision check performs thousands of integer comparisons.
private lemma initial_box_checked (n : ℕ) (hn : n ≤ 4) :
    checkBox (fun _ : Fin n ↦ 118) (fun _ ↦ 199) 32 = true := by
  interval_cases n
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · iterate 3
      all_goals refine checkBox_split 0 (by decide +kernel) ?_ ?_
    all_goals decide +kernel
  · iterate 5
      all_goals refine checkBox_split 0 (by decide +kernel) ?_ ?_
    all_goals decide +kernel

private lemma cap_sum_le {S : Finset V} {c : V} (hc : ‖c‖ = 1)
    (hv : ∀ x ∈ S, ‖x‖ = 1)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x, y⟫_ℝ ≤ 1 / 2)
    (hcap : ∀ x ∈ S, 59 / 100 ≤ ⟪c, x⟫_ℝ) :
    ∑ x ∈ S, capPoly ⟪c, x⟫_ℝ ≤ 2889 / 1000 := by
  classical
  have hs₄ := cap_card_le_four S id c hc hv hs hcap
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let σ := Tuple.sort (fun i ↦ -⟪c, (e i : V)⟫_ℝ)
  let v (i : Fin S.card) := (e (σ i) : V)
  have hnorm (i : Fin S.card) : ‖v i‖ = 1 := hv _ (e (σ i)).property
  have hsep (i j : Fin S.card) (hij : i ≠ j) : ⟪v i, v j⟫_ℝ ≤ 1 / 2 :=
    hs _ (e (σ i)).property _ (e (σ j)).property
      (fun h ↦ hij (σ.injective (e.injective (Subtype.ext h))))
  have hord : Antitone fun i ↦ ⟪c, v i⟫_ℝ := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i ↦ -⟪c, (e i : V)⟫_ℝ) hij)
  have hcap' (i : Fin S.card) : ⟪c, v i⟫_ℝ ∈ Set.Icc (59 / 100 : ℝ) 1 := by
    refine ⟨hcap _ (e (σ i)).property, ?_⟩
    simpa [hc, hnorm i] using
      (le_abs_self ⟪c, v i⟫_ℝ).trans (abs_real_inner_le_norm c (v i))
  have h := checkBox_sound hc hnorm hsep hord hcap' 32 _ _
    (initial_box_checked S.card hs₄) (fun i ↦ by norm_num; exact (hcap' i).1)
    (fun i ↦ by norm_num; exact (hcap' i).2) (fun _ ↦ le_rfl)
  have heq := (σ.trans e).sum_comp (fun x : S ↦ capPoly ⟪c, (x : V)⟫_ℝ)
  change ∑ i, capPoly ⟪c, v i⟫_ℝ = _ at heq
  rw [← Finset.sum_coe_sort S (fun x : V ↦ capPoly ⟪c, x⟫_ℝ), ← heq]
  exact h

private lemma row_le {C : Finset V} (hc : IsSphericalCode (1 / 2) C)
    {x : V} (hx : x ∈ C) : ∑ y ∈ C, boundPoly ⟪x, y⟫_ℝ ≤ (12999 / 1000 : ℝ) := by
  classical
  obtain ⟨hn, hs⟩ := isSphericalCode_iff.mp hc
  let S := (C.erase x).filter (fun y ↦ 59 / 100 ≤ ⟪-x, y⟫_ℝ)
  have hmem (y : V) (hy : y ∈ S) : y ∈ C :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1
  have hsum := cap_sum_le (c := -x) (by simpa using hn x hx)
    (fun y hy ↦ hn y (hmem y hy))
    (fun y hy z hz hyz ↦ hs (hmem y hy) (hmem z hz) hyz)
    (fun y hy ↦ (Finset.mem_filter.mp hy).2)
  simp only [capPoly, inner_neg_left, neg_neg] at hsum
  have hcomp : ∑ y ∈ C.erase x, boundPoly ⟪x, y⟫_ℝ ≤ 2889 / 1000 := by
    apply le_trans _ hsum
    dsimp only [S]
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    split
    · exact le_rfl
    · rename_i hy'
      apply boundPoly_nonpos
      · rw [inner_neg_left] at hy'
        linarith only [le_of_not_ge hy']
      · exact hs hx (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
  have hdiag : boundPoly 1 = 1011 / 100 := by norm_num [boundPoly]
  rw [← Finset.sum_erase_add _ _ hx, real_inner_self_eq_norm_sq, hn x hx, one_pow, hdiag]
  linarith only [hcomp]

private lemma sphericalCodeMaximum_le_twelve : sphericalCodeMaximum 3 (1 / 2) ≤ 12 := by
  refine sphericalCodeMaximum_le_iff.mpr fun C hc ↦ ?_
  have hnorm (x : V) (hx : x ∈ C) : ⟪x, x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (isSphericalCode_iff.mp hc).1 x hx, one_pow]
  have hu : ∑ x ∈ C, ∑ y ∈ C, boundPoly ⟪x, y⟫_ℝ ≤
      (C.card : ℝ) * (12999 / 1000) := by
    calc
      _ ≤ ∑ _x ∈ C, (12999 / 1000 : ℝ) := Finset.sum_le_sum fun _ hx ↦ row_le hc hx
      _ = _ := by simp [nsmul_eq_mul]
  have hcard : C.card ≤ 12 := by
    by_contra! hh
    have hh' : (13 : ℝ) ≤ C.card := by exact_mod_cast hh
    nlinarith only [hu, sum_boundPoly_lower C hnorm, hh',
      mul_nonneg (sub_nonneg.mpr hh') (show 0 ≤ (C.card : ℝ) by positivity)]
  exact_mod_cast hcard

/-- **The kissing number in dimension three is twelve.** The supremum of the sizes of the
finite sets of unit vectors in `ℝ^3` whose distinct members have inner product at most `1/2`
is `12`: `sphericalCodeMaximum 3 (1 / 2) = 12`.

Source: K. Schütte and B. L. van der Waerden, *Das Problem der dreizehn Kugeln*, Math. Ann.
**125** (1953), 325–334, as cited in S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and
A. Nixon, arXiv:2407.10700 (2024), proof of Lemma 3.3. -/
public theorem sphericalCodeMaximum_three_half :
    MathlibExt.Geometry.SphericalCode.sphericalCodeMaximum 3 (1 / 2) = 12
    := le_antisymm sphericalCodeMaximum_le_twelve twelve_le

end MathlibExt.Geometry.KissingNumberThreeWanted
