/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PowerSeries.LagrangeBurmannCoefficient
public import MathlibExt.Combinatorics.Enumerative.FussCatalanDivisibility
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# The left and right cancellation series of a unital law
-/

namespace PowerSeries
open Finset
variable {R : Type*} [CommRing R]
private noncomputable abbrev phi (m : ℕ) : PowerSeries R :=
  1 + X ^ m

private lemma unitPhi (m : ℕ) (hm : 0 < m) : IsUnit (phi (R := R) m) :=
  isUnit_iff_constantCoeff.mpr (by simp [phi, zero_pow hm.ne'])

private noncomputable def leftS (m : ℕ) (hm : 0 < m) : PowerSeries R :=
  -X * (unitPhi m hm).unit.inv

private lemma leftEq (m : ℕ) (hm : 0 < m) : leftS (R := R) m hm * phi m = -X := by
  unfold leftS
  rw [mul_assoc,
    show (unitPhi (R := R) m hm).unit.inv * phi m = 1 from (unitPhi m hm).unit.inv_val,
    mul_one]

private lemma leftC (m : ℕ) (hm : 0 < m) : constantCoeff (leftS (R := R) m hm) = 0 := by
  simp [leftS]

private lemma leftOne (m : ℕ) (hm : 0 < m) : coeff 1 (leftS (R := R) m hm) = -1 := by
  have e := congrArg (coeff (R := R) 1) (leftEq m hm)
  rw [show leftS (R := R) m hm * phi m = leftS m hm + leftS m hm * X ^ m by
      unfold phi
      ring,
    map_add, coeff_mul_X_pow', map_neg, coeff_X, ite_eq_left rfl] at e
  by_cases le : m ≤ 1
  · have sub : 1 - m = 0 := by omega
    rw [ite_eq_left le, sub, coeff_zero_eq_constantCoeff, leftC, add_zero] at e; exact e
  · rwa [ite_eq_right le, add_zero] at e

private lemma substEq (m : ℕ) (hm : 0 < m) (Y : PowerSeries R)
    (hy : constantCoeff Y = 0) :
    subst Y (leftS (R := R) m hm) = X ↔ X + Y + X * Y ^ m = 0 := by
  have sy := HasSubst.of_constantCoeff_zero' hy; let S := substAlgHom (R := R) sy
  have eq := congrArg S (leftEq (R := R) m hm)
  have mul : subst Y (leftS (R := R) m hm) * (1 + Y ^ m) = -Y := by
    rw [← coe_substAlgHom sy]
    simpa only [phi, S, map_mul, map_add, map_one, map_pow, map_neg, substAlgHom_X] using
      eq
  have unit : IsUnit (1 + Y ^ m) :=
    isUnit_iff_constantCoeff.mpr (by simp [hy, zero_pow hm.ne'])
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h] at mul; linear_combination mul
  · apply unit.mul_left_inj.mp; rw [mul]; linear_combination -h

private lemma both (m : ℕ) (hm : 0 < m) :
    ∃ G : PowerSeries R,
      X + G + X * G ^ m = 0 ∧ (∀ Y : PowerSeries R, X + Y + X * Y ^ m = 0 → Y = G) := by
  have u : IsUnit (coeff 1 (leftS (R := R) m hm)) := by rw [leftOne]; exact isUnit_one.neg
  let G := (leftS (R := R) m hm).substInvOfIsUnit u
  refine
    ⟨G,
      (substEq m hm G (constantCoeff_substInvOfIsUnit ..)).mp
        (subst_substInvOfIsUnit_right _ (leftC ..) u),
      ?_⟩
  intro Y e; have z := congrArg constantCoeff e
  have z' : constantCoeff Y = 0 := by
    simpa only [map_add, map_mul, map_zero, constantCoeff_X, zero_add, zero_mul,
      add_zero] using z
  exact
    eq_substInvOfIsUnit_of_subst_eq_X _ (leftC ..) u (HasSubst.of_constantCoeff_zero' z')
      ((substEq m hm Y z').mpr e)

private abbrev fc (m j : ℕ) :=
  (m * j).choose j / ((m - 1) * j + 1)

private lemma fcMul (m j : ℕ) (hm : 2 ≤ m) :
    (m * j + 1) * fc m j = (m * j + 1).choose j := by
  let a := (m - 1) * j + 1; have ha : 0 < a := Nat.succ_pos _
  have div : a ∣ (m * j).choose j := by
    cases j with
    | zero => simp [a]
    | succ j => exact MetaMathlibExt.fuss_catalan_dvd_choose _ _ hm (by omega)
  have c := Nat.choose_mul_succ_eq (m * j) j
  have one : m * j + 1 - j = a := by
    dsimp only [a]; rw [Nat.sub_mul,one_mul]
    have le : j ≤ m * j := Nat.le_mul_of_pos_left _ (by omega); omega
  apply Nat.eq_of_mul_eq_mul_right ha
  calc
    (m * j + 1) * fc m j * a = (m * j).choose j * (m * j + 1) := by
      change (m * j + 1) * ((m * j).choose j / a) * a = _
      rw [mul_assoc, Nat.div_mul_cancel div, mul_comm]
    _ = _ := by rwa [one] at c

private lemma calcCoeff (m k n : ℕ) (hm : 0 < m) :
    coeff (R := ℤ) k ((phi m) ^ n) = if m ∣ k then (n.choose (k / m) : ℤ) else 0 := by
  classical
  rw [show (phi m : PowerSeries ℤ) = X ^ m + 1 by
  simp [phi, add_comm], add_pow, map_sum]
  have h (j : ℕ) :
    coeff (R := ℤ) k
        (((X : PowerSeries ℤ) ^ m) ^ j * 1 ^ (n - j) * (n.choose j : PowerSeries ℤ)) =
      (if k = m * j then (n.choose j : ℤ) else 0) := by
    simp only [one_pow, mul_one, ← pow_mul, ← map_natCast (C (R := ℤ)), coeff_mul_C,
      coeff_X_pow]
    split_ifs <;> simp
  simp_rw [h]; by_cases dv : m ∣ k
  · obtain ⟨j, rfl⟩ := dv
    rw [ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ hm]
    by_cases mem : j ∈ range (n + 1)
    · rw [sum_eq_single_of_mem j mem
          (fun i _ ne => by
            rw [ite_eq_right (fun e => ne (Nat.eq_of_mul_eq_mul_left hm e.symm))]),
        ite_eq_left rfl]
    · have lt : n < j := by simp only [mem_range, not_lt] at mem; omega
      rw [Nat.choose_eq_zero_of_lt lt, Nat.cast_zero]; apply sum_eq_zero; intro i hi
      rw [ite_eq_right
          (fun (e : m * j = m * i) => mem ((Nat.eq_of_mul_eq_mul_left hm e).symm ▸ hi))]
  · rw [ite_eq_right dv]; apply sum_eq_zero; intro i _
    rw [ite_eq_right (fun e => dv ⟨_, e⟩)]

private lemma leftCoeffs (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    coeff (k + 1) (leftS (R := R) m (by omega)) =
      if m ∣ k then (-1 : R) ^ (k / m + 1) else 0 := by
  let H := leftS (R := R) m (by omega); change coeff (k + 1) H = _
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | pos
    · simpa only [zero_add, dvd_zero, ite_true, Nat.zero_div, pow_one] using
        leftOne (R := R) m (by omega)
    have e := congrArg (coeff (R := R) (k + 1)) (leftEq (R := R) m (by omega))
    change coeff (k + 1) (H * phi m) = _ at e
    rw [show H * phi m = H + H * X ^ m by unfold phi; ring, map_add, coeff_mul_X_pow',
      map_neg, coeff_X, ite_eq_right (by omega : k + 1 ≠ 1), neg_zero] at e
    by_cases le : m ≤ k
    · rw [ite_eq_left (by omega : m ≤ k + 1), show k + 1 - m = k - m + 1 by omega,
        ih (k - m) (by omega)] at e
      simp only [Nat.dvd_sub_iff_left le (dvd_refl m)] at e
      have div : k / m = (k - m) / m + 1 := by
        simpa only [Nat.sub_add_cancel le] using
          Nat.add_div_right (k - m) (by omega : 0 < m)
      split_ifs at e ⊢ <;>
        first
        | rwa [add_zero] at e
        | rw [div, pow_succ, mul_neg_one]; exact eq_neg_of_add_eq_zero_left e
    · rw [ite_eq_right (fun h => le (Nat.le_of_dvd pos h))]; by_cases l : m ≤ k + 1
      · rw [ite_eq_left l, show k + 1 - m = 0 by omega, coeff_zero_eq_constantCoeff,
          show constantCoeff H = 0 from leftC .., add_zero] at e
        exact e
      · rwa [ite_eq_right l, add_zero] at e

private lemma rightCoeffs (m : ℕ) (hm : 2 ≤ m) (G : PowerSeries ℤ)
    (eq : X + G + X * G ^ m = 0) (k : ℕ) :
    coeff (k + 1) G = if m ∣ k then (-1 : ℤ) ^ (k + 1) * fc m (k / m) else 0 := by
  have z : constantCoeff G = 0 := by
    simpa only [map_add, map_mul, map_zero, constantCoeff_X, zero_add, zero_mul,
      add_zero] using congrArg constantCoeff eq
  have sy := HasSubst.of_constantCoeff_zero' z
  have fix : G = X * subst G (-phi (R := ℤ) m) := by
    rw [← coe_substAlgHom sy, map_neg]
    simp only [phi, map_add, map_one, map_pow, substAlgHom_X]; linear_combination eq
  have c := fps_lagrange_burmann_coeff' G (-phi m) X fix (k + 1) (by omega)
  rw [subst_X sy, derivative_X, one_mul, Nat.add_sub_cancel, neg_pow,
    show (-1 : PowerSeries ℤ) ^ (k + 1) = C ((-1 : ℤ) ^ (k + 1)) by simp, coeff_C_mul,
    calcCoeff m k (k + 1) (by omega)] at c
  by_cases dv : m ∣ k
  · obtain ⟨j, rfl⟩ := dv
    rw [ite_eq_left (dvd_mul_right ..),
      Nat.mul_div_cancel_left _ (by omega : 0 < m)] at c ⊢
    have t : ((m * j + 1 : ℕ) : ℤ) * (fc m j : ℤ) = ((m * j + 1).choose j : ℤ) := by
      exact_mod_cast fcMul m j hm
    rw [← t] at c; apply mul_left_cancel₀ (show ((m * j + 1 : ℕ) : ℤ) ≠ 0 by positivity)
    linear_combination c
  · rw [ite_eq_right dv] at c ⊢; rw [mul_zero] at c
    exact (mul_eq_zero.mp c).resolve_left (by positivity)

private lemma fcValues (m : ℕ) (hm : 2 ≤ m) : fc m 0 = 1 ∧ fc m 1 = 1 ∧ fc m 2 = m := by
  have h1 := fcMul m 1 hm; have h2 := fcMul m 2 hm; rw [Nat.choose_one_right] at h1
  rw [Nat.choose_two_right, Nat.add_sub_cancel, ← Nat.mul_assoc,
    Nat.mul_div_cancel _ (by decide : 0 < 2)] at h2
  refine
    ⟨by simp [fc],
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (by simpa only [mul_one] using h1),
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h2⟩

private lemma firstDiff (m : ℕ) (hm : 2 ≤ m) (G : PowerSeries ℤ)
    (eq : X + G + X * G ^ m = 0) :
    let H := leftS (R := ℤ) m (by omega)
    let n := if Even m then m + 1 else 2 * m + 1
    coeff n H ≠ coeff n G ∧ ∀ j < n, coeff j H = coeff j G := by
  intro H n; obtain ⟨z, o, t⟩ := fcValues m hm
  have l (j : ℕ) : coeff (m * j + 1) H = (-1 : ℤ) ^ (j + 1) := by
    rw [leftCoeffs m hm, ite_eq_left (dvd_mul_right ..),
      Nat.mul_div_cancel_left _ (by omega : 0 < m)]
  have g (j : ℕ) : coeff (m * j + 1) G = (-1 : ℤ) ^ (m * j + 1) * fc m j := by
    rw [rightCoeffs m hm G eq, ite_eq_left (dvd_mul_right ..),
      Nat.mul_div_cancel_left _ (by omega : 0 < m)]
  have g0 : coeff 0 G = 0 := by
    rw [coeff_zero_eq_constantCoeff]
    simpa only [map_add, map_mul, map_zero, constantCoeff_X, zero_add, zero_mul,
      add_zero] using congrArg constantCoeff eq
  by_cases par : Even m
  · have ne : coeff (m * 1 + 1) H ≠ coeff (m * 1 + 1) G := by
      rw [l, g, o, mul_one, pow_succ (-1 : ℤ) m, par.neg_one_pow]; norm_num
    refine ⟨by simpa [n, par] using ne, ?_⟩; intro j bound
    simp only [n, ite_eq_left par] at bound
    cases j with
    | zero => rw [g0, coeff_zero_eq_constantCoeff]; exact leftC ..
    | succ k =>
      rw [leftCoeffs m hm, rightCoeffs m hm G eq]; split_ifs with dv
      · obtain ⟨j, rfl⟩ := dv
        have small : j = 0 := by
          by_contra! nz
          have := Nat.mul_le_mul_left m (show 1 ≤ j by omega); omega
        subst j; simp [fc]
      · rfl
  · have ne : coeff (m * 2 + 1) H ≠ coeff (m * 2 + 1) G := by
      rw [l, g, t, pow_succ (-1 : ℤ) (m * 2),
        (show Even (m * 2) from ⟨m, by omega⟩).neg_one_pow]
      norm_num; omega
    refine ⟨by simpa only [n, ite_eq_right par, Nat.mul_comm m 2] using ne, ?_⟩
    intro j bound; simp only [n, ite_eq_right par] at bound
    cases j with
    | zero => rw [g0, coeff_zero_eq_constantCoeff]; exact leftC ..
    | succ k =>
      rw [leftCoeffs m hm, rightCoeffs m hm G eq]; split_ifs with dv
      · obtain ⟨j, rfl⟩ := dv
        have small : j ≤ 1 := by
          by_contra! nz
          have := Nat.mul_le_mul_left m (show 2 ≤ j by omega); omega
        rw [Nat.mul_div_cancel_left _ (by omega : 0 < m)]; interval_cases j
        · rw [z]; norm_num
        · rw [o, mul_one, pow_succ (-1 : ℤ) m, (Nat.not_even_iff_odd.mp par).neg_one_pow]
          norm_num
      · rfl

private lemma leftUniq (m : ℕ) (hm : 0 < m) {Y : PowerSeries R}
    (eq : Y + X + Y * X ^ m = 0) : Y = leftS m hm := by
  apply (unitPhi m hm).mul_left_inj.mp; rw [leftEq]; dsimp only [phi]
  linear_combination eq

/-- **When the left and right formal inverses first differ.**
For the unital law X+Y+XYᵐ, where m is at least two, the unique left inverse is
−T/(1+Tᵐ). The unique right inverse has nonzero coefficients only in degrees mj+1,
where the coefficient is the j-th Fuss–Catalan number times (−1)^(mj+1), interpreted
in the coefficient ring. Over the integers the two inverses first disagree in degree
m+1 for even m and 2m+1 for odd m.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter I, Exercise 2.21, p. 35. The exercise asks for a right inverse of a unital
series. The two-sided comparison and the coefficient formulas are deductions for this
family, for which associativity is not assumed. -/
public theorem unital_series_left_right_catalan_inverses (R : Type*) [CommRing R] (m : ℕ)
    (hm : 2 ≤ m) :
    (∃ H G : PowerSeries R,
        H + X + H * X ^ m = 0 ∧
          X + G + X * G ^ m = 0 ∧
            (∀ Y : PowerSeries R, Y + X + Y * X ^ m = 0 → Y = H) ∧
              (∀ Y : PowerSeries R, X + Y + X * Y ^ m = 0 → Y = G) ∧
                constantCoeff H = 0 ∧
                  constantCoeff G = 0 ∧
                    ∀ k : ℕ,
                      (coeff (k + 1) H = if m ∣ k then (-1 : R) ^ (k / m + 1) else 0) ∧
                        (coeff (k + 1) G =
                          if m ∣ k then
                            (-1 : R) ^ (k + 1) *
                              (((m * (k / m)).choose (k / m) / ((m - 1) * (k / m) + 1) :
                                  ℕ) :
                                R)
                          else 0)) ∧
      (∀ H G : PowerSeries ℤ,
        H + X + H * X ^ m = 0 →
          X + G + X * G ^ m = 0 →
            let n := if Even m then m + 1 else 2 * m + 1
            coeff n H ≠ coeff n G ∧ ∀ j < n, coeff j H = coeff j G) := by
  have pos : 0 < m := by omega
  obtain ⟨G, e, _⟩ := both (R := ℤ) m pos; let f := PowerSeries.map (Int.castRingHom R)
  let H := leftS (R := R) m pos
  have ef : X + f G + X * (f G) ^ m = 0 := by
    simpa only [f, map_add, map_mul, map_pow, map_X, map_zero] using congrArg f e
  have cG : constantCoeff (f G) = 0 := by
    simpa only [map_add, map_mul, map_zero, constantCoeff_X, zero_add, zero_mul,
      add_zero] using congrArg constantCoeff ef
  obtain ⟨G', _, unique⟩ := both (R := R) m pos
  refine
    ⟨⟨H, f G, ?_, ef, fun _ => leftUniq _ pos, fun Y h =>
        (unique Y h).trans (unique _ ef).symm, leftC .., cG, ?_⟩,
      ?_⟩
  · have h := leftEq (R := R) m pos; change H * phi m = -X at h; dsimp only [phi] at h
    linear_combination h
  · intro k; refine ⟨leftCoeffs _ hm k, ?_⟩
    rw [show coeff (k + 1) (f G) = (Int.castRingHom R) (coeff (k + 1) G) from
        coeff_map ..,
      rightCoeffs m hm G e k]
    split_ifs <;>
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_zero, fc]
  · intro H G h g; rw [leftUniq m pos h]; exact firstDiff m hm G g


end PowerSeries
