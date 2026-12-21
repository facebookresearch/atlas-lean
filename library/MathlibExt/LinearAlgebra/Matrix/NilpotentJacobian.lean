/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp

/-! # The nilpotent-Jacobian criterion for spectrally arbitrary sign patterns -/

namespace Matrix

open Filter Polynomial Set
open scoped Topology Matrix.Norms.Elementwise

variable {n : ℕ}

local notation "Mat[" k "]" => Matrix (Fin k) (Fin k) ℝ

-- Principal minors make both smoothness and the distinct scaling weights explicit.
private lemma minor_formula (M : Mat[n]) (i : Fin n) :
    M.charpoly.coeff i = (-1 : ℝ) ^ (n - i) * ∑ s ∈ Finset.univ.powersetCard (n - i),
      (M.submatrix (Subtype.val : s → Fin n) Subtype.val).det := by
  have h := M.charpoly_coeff_eq_sum_minors (n - i) (by simp)
  simpa only [Fintype.card_fin, Nat.sub_sub_self i.isLt.le] using h

private lemma smooth_coeffs :
    ContDiff ℝ 1 (fun M : Mat[n] => fun i : Fin n => M.charpoly.coeff i) := by
  apply contDiff_pi.mpr
  intro i
  simp only [minor_formula, det_apply, submatrix_apply]
  fun_prop

private lemma coeff_smul (r : ℝ) (M : Mat[n]) (i : Fin n) :
    (r • M).charpoly.coeff i = r ^ (n - i) * M.charpoly.coeff i := by
  classical
  rw [minor_formula, minor_formula, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp [submatrix_smul, (Finset.mem_powersetCard.mp hs).2]

private lemma sign_stable (A : Mat[n]) :
    ∀ᶠ M in 𝓝 A, ∀ i j, A i j ≠ 0 → SignType.sign (M i j) = SignType.sign (A i j) := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases h : A i j = 0
  · simp [h]
  have hc : Continuous (fun M : Mat[n] => M i j) := by fun_prop
  rcases lt_or_gt_of_ne h with hn | hp
  · filter_upwards [hc.continuousAt.eventually_lt_const hn] with M hM using
      fun _ => (sign_neg hM).trans (sign_neg hn).symm
  · filter_upwards [hc.continuousAt.eventually_const_lt hp] with M hM using
      fun _ => (sign_pos hM).trans (sign_pos hp).symm

/-- **Nilpotent-Jacobian criterion for spectral arbitrariness of sign superpatterns.**
Let $A$ be a nilpotent real square matrix of order $n$. Suppose the Jacobian of its $n$
nonleading characteristic-polynomial coefficients has rank $n$ when only nonzero entries of
$A$ may vary. Prescribe any signs at the zero entries and retain the original signs elsewhere.
Then every monic real polynomial of degree $n$ is the characteristic polynomial of a real
matrix with exactly the prescribed signs, including the prescribed zeros.

Source: M. Cavers, J. Fischer and K. N. Vander Meulen, *Spectral Properties of Sign Patterns*,
Electronic Journal of Linear Algebra 36 (2020), §2, p. 185,
[Theorem 2.1](https://journals.uwyo.edu/index.php/ela/article/download/5057/5039), attributed to
Drew, Johnson, Olesky and van den Driessche. The same theorem is stated in H. Bergsma,
K. N. Vander Meulen and A. Van Tuyl, *Potentially nilpotent patterns and the
nilpotent-Jacobian method*, [arXiv:1010.0018v1](https://arxiv.org/pdf/1010.0018v1#page=7), §5,
Theorem 5.1, p. 7, credited there to J. H. Drew, C. R. Johnson, D. D. Olesky and P. van den
Driessche, *Spectrally arbitrary patterns*, Linear Algebra Appl. 308 (2000), 121–137 (as
attributed; not read). The empty-matrix case is included here. -/
public theorem exists_charpoly_sign_superpattern_of_nilpotent_jacobian (A : Mat[n])
    (hA : IsNilpotent A) (hJ : ∀ y : Fin n → ℝ, ∃ H : Mat[n],
      (∀ i j, A i j = 0 → H i j = 0) ∧
      fderiv ℝ (fun M : Mat[n] => fun k : Fin n => M.charpoly.coeff k) A H = y)
    (S : Matrix (Fin n) (Fin n) SignType) (hS : ∀ i j, A i j ≠ 0 → S i j = SignType.sign (A i j))
    (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree = n) :
    ∃ B : Mat[n], (∀ i j, SignType.sign (B i j) = S i j) ∧ B.charpoly = p := by
  classical
  let Z := {c : Fin n × Fin n // A c.1 c.2 = 0}
  let C := fun M : Mat[n] => fun i : Fin n => M.charpoly.coeff i
  let D := fderiv ℝ C A
  let P : Mat[n] →L[ℝ] (Z → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun M c => M c.val.1 c.val.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let F := fun M : Mat[n] => (C M, P M)
  have hF : HasStrictFDerivAt F (D.prod P) A :=
    (smooth_coeffs.hasStrictFDerivAt (by decide)).prodMk P.hasStrictFDerivAt
  -- Augment the coefficient map by the entries which were initially zero. The augmented
  -- derivative is onto: first fill those entries, then correct the coefficients on the old support.
  have hsur : (D.prod P).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, z⟩
    let H : Mat[n] := of fun i j => if h : A i j = 0 then z ⟨(i,j), h⟩ else 0
    have hP : P H = z := by
      funext c
      change H c.val.1 c.val.2 = z c
      simp [H, c.property]
    obtain ⟨K, hK, hk⟩ := hJ (y - D H)
    have hPK : P K = 0 := by ext c; exact hK _ _ c.prop
    refine ⟨K + H, Prod.ext ?_ ?_⟩
    · change D (K + H) = y
      rw [map_add, show D K = _ from hk, sub_add_cancel]
    · change P (K + H) = z
      rw [map_add, hPK, hP, zero_add]
  have hchar : A.charpoly = X ^ n := by
    simpa using sub_eq_zero.mp (A.isNilpotent_charpoly_sub_pow_of_isNilpotent hA).eq_zero
  have hFA : F A = (0, 0) := by
    apply Prod.ext
    · funext i
      change A.charpoly.coeff i = 0
      simp [hchar, coeff_X_pow, i.isLt.ne]
    · funext c
      exact c.prop
  let U := {M : Mat[n] | ∀ i j, A i j ≠ 0 → SignType.sign (M i j) = SignType.sign (A i j)}
  have hnear : F '' U ∈ 𝓝 (0, 0) := by
    rw [← hFA, ← hF.map_nhds_eq_of_surj hsur]
    exact Filter.image_mem_map (sign_stable A)
  -- Shrink the polynomial roots and the prescribed new entries together. All nonleading
  -- coefficient weights are positive, so these target data approach zero inside the image.
  let path := fun r : ℝ => ((fun i : Fin n => r ^ (n - i) * p.coeff i),
    (fun c : Z => r * (S c.val.1 c.val.2 : ℝ)))
  have hc : Continuous path := by dsimp [path]; fun_prop
  have hzero : path 0 = (0, 0) := by
    apply Prod.ext <;> funext i
    · simp [path, zero_pow (Nat.sub_pos_of_lt i.isLt).ne']
    · simp [path]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ F '' U :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hzero ▸ hnear)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨r, hr, M, hM, hval⟩ := (hpos.and hev).exists
  have hcoeff := congrArg Prod.fst hval
  have hnew := congrArg Prod.snd hval
  refine ⟨r⁻¹ • M, ?_, ?_⟩
  · intro i j
    change SignType.sign (r⁻¹ * M i j) = _
    rw [sign_mul, sign_pos (inv_pos.mpr hr), one_mul]
    by_cases ha : A i j = 0
    · have e := congrFun hnew (⟨(i,j), ha⟩ : Z)
      change M i j = r * (S i j : ℝ) at e
      rw [e, sign_mul, sign_pos hr, one_mul]
      cases S i j <;> norm_num [SignType.cast]
    · exact (hM i j ha).trans (hS i j ha).symm
  · ext k
    obtain hk | rfl | hk := lt_trichotomy k n
    · let i : Fin n := ⟨k, hk⟩
      have hi := congrFun hcoeff i
      change M.charpoly.coeff k = r ^ (n - k) * p.coeff k at hi
      rw [show (r⁻¹ • M).charpoly.coeff k = _ from coeff_smul r⁻¹ M i, hi,
        ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_mul]
    · calc
        _ = 1 := by simpa using (r⁻¹ • M).charpoly_monic.coeff_natDegree
        _ = p.coeff k := by simpa only [hd] using hp.coeff_natDegree.symm
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hk),
        coeff_eq_zero_of_natDegree_lt (hd ▸ hk)]

end Matrix
