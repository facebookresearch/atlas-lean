/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Heilbronn sums at the square of five -/

namespace MetaMathlibExt

open Finset Polynomial

private instance primeFiveHeilbronn : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private abbrev Z :=
  ZMod 25

private noncomputable def ζ : ℂ :=
  ZMod.stdAddChar (1 : Z)

private theorem prim : IsPrimitiveRoot ζ 25 := by
  have h := ZMod.stdAddChar_coe (N := 25) (1 : ℤ)
  have e : ζ = Complex.exp (2 * Real.pi * Complex.I / 25) := by simpa [ζ] using h
  rw [e]; exact Complex.isPrimitiveRoot_exp 25 (by decide)

private theorem charPow (x : Z) : ZMod.stdAddChar x = ζ ^ x.val := by
  have e : x.val • (1 : Z) = x := by simp
  exact
    (congrArg ZMod.stdAddChar e.symm).trans
      ((ZMod.stdAddChar : AddChar Z ℂ).map_nsmul_eq_pow x.val (1 : Z))

private abbrev idx (a : Z) :=
  (List.finRange 4).map fun j ↦ (a * ((j.val + 1 : ℕ) : Z) ^ 5).val

private noncomputable def valH (a : Z) :=
  ∑ j : Fin 4, ZMod.stdAddChar (a * ((j.val + 1 : ℕ) : Z) ^ 5)

private def cls (a : Z) : Fin 7 :=
  ![5, 0, 1, 2, 2, 6, 3, 0, 3, 4, 6, 1, 4, 4, 1, 6, 4, 3, 0, 3, 6, 2, 2, 1, 0]
    ⟨a.val, a.val_lt⟩

private def powers (j : Fin 7) : List ℕ :=
  ![[1, 7, 18, 24], [2, 11, 14, 23], [3, 4, 21, 22], [6, 8, 17, 19], [9, 12, 13, 16],
      [0, 0, 0, 0], [5, 10, 15, 20]]
    j

private def period (z : ℂ) (j : Fin 7) :=
  ((powers j).map (z ^ ·)).sum

private theorem table (a : Z) : valH a = period ζ (cls a) := by
  have permutations : ∀ a : Z, (idx a).Perm (powers (cls a)) := by decide +kernel
  have perm := permutations a
  simp only [valH, charPow]; change _ = ((powers (cls a)).map (ζ ^ ·)).sum
  rw [← (perm.map (ζ ^ ·)).sum_eq]
  simp [idx, List.finRange_succ, Fin.sum_univ_succ]; rfl

private theorem rule25 {z : ℂ} (h : IsPrimitiveRoot z 25) :
    z ^ 20 + z ^ 15 + z ^ 10 + z ^ 5 + 1 = 0 := by
  have hs : IsPrimitiveRoot (z ^ 5) 5 := h.pow_of_dvd (by decide) (by decide)
  have e := hs.geom_sum_eq_zero (by decide)
  simp only [show 5 = 4 + 1 by decide, Finset.sum_range_succ, Finset.sum_range_zero] at e
  linear_combination e

private def uper (z : ℂ) (j : Fin 5) :=
  period z j.castSucc.castSucc

private theorem reduced (z : ℂ) (h : IsPrimitiveRoot z 25) :
    ∀ j : Fin 5,
      uper z j =
        ![(z - z ^ 4 + z ^ 7 - z ^ 9 - z ^ 14 + z ^ 18 - z ^ 19),
            (z ^ 2 - z ^ 3 - z ^ 8 + z ^ 11 - z ^ 13 + z ^ 14 - z ^ 18),
            (-z - z ^ 2 + z ^ 3 + z ^ 4 - z ^ 6 - z ^ 7 - z ^ 11 - z ^ 12 - z ^ 16 - z ^ 17),
            (z ^ 6 + z ^ 8 + z ^ 17 + z ^ 19), (z ^ 9 + z ^ 12 + z ^ 13 + z ^ 16)]
          j := by
  have rule := rule25 h
  intro j; fin_cases j <;> simp [uper, period, powers, Fin.castSucc]
  · linear_combination z ^ 4 * rule
  · linear_combination z ^ 3 * rule
  · linear_combination (z + z ^ 2) * rule
  · ring
  · ring

private theorem product5 (z y : ℂ) (h : IsPrimitiveRoot z 25) :
    (∏ j : Fin 5, (y - uper z j)) = y ^ 5 - 10 * y ^ 3 + 5 * y ^ 2 + 10 * y + 1 := by
  simp only [reduced z h, Fin.prod_univ_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_fin_one, Fin.prod_univ_zero, mul_one]
  have rule := rule25 h
  have s0 :
    ((1)) * (y - (z - z ^ 4 + z ^ 7 - z ^ 9 - z ^ 14 + z ^ 18 - z ^ 19)) =
      ((-z + z ^ 4 - z ^ 7 + z ^ 9 + z ^ 14 - z ^ 18 + z ^ 19) + (1) * y ^ 1) :=
    by linear_combination (0) * rule
  have s1 :
    ((-z + z ^ 4 - z ^ 7 + z ^ 9 + z ^ 14 - z ^ 18 + z ^ 19) + (1) * y ^ 1) *
        (y - (z ^ 2 - z ^ 3 - z ^ 8 + z ^ 11 - z ^ 13 + z ^ 14 - z ^ 18)) =
      ((-1 - z ^ 2 + z ^ 3 - z ^ 6 - z ^ 11 + z ^ 13 - z ^ 14 - z ^ 17 + z ^ 18 - z ^ 19) +
          (-z - z ^ 2 + z ^ 3 + z ^ 4 - z ^ 7 + z ^ 8 + z ^ 9 - z ^ 11 + z ^ 13 + z ^ 19) *
            y ^ 1 +
        (1) * y ^ 2) := by
    linear_combination
      ((1 + z ^ 2 - z ^ 4 - z ^ 5 + z ^ 9 - z ^ 10 + 2 * z ^ 12 - z ^ 13 - z ^ 16 + z ^ 17)) *
        rule
  have s2 :
    ((-1 - z ^ 2 + z ^ 3 - z ^ 6 - z ^ 11 + z ^ 13 - z ^ 14 - z ^ 17 + z ^ 18 - z ^ 19) +
            (-z - z ^ 2 + z ^ 3 + z ^ 4 - z ^ 7 + z ^ 8 + z ^ 9 - z ^ 11 + z ^ 13 + z ^ 19) *
              y ^ 1 +
          (1) * y ^ 2) *
        (y -
          (-z - z ^ 2 + z ^ 3 + z ^ 4 - z ^ 6 - z ^ 7 - z ^ 11 - z ^ 12 - z ^ 16 - z ^ 17)) =
      ((-2 - z + z ^ 4 - z ^ 6 - z ^ 7 - z ^ 8 - z ^ 12 - z ^ 13 + z ^ 14 - z ^ 16 - z ^ 17 -
              z ^ 18) +
            (-3 - z - z ^ 2 + z ^ 3 + z ^ 4 - 2 * z ^ 6 - z ^ 7 - z ^ 8 - z ^ 9 - z ^ 11 -
                        2 * z ^ 12 -
                      z ^ 13 -
                    2 * z ^ 16 -
                  2 * z ^ 17 -
                z ^ 19) *
              y ^ 1 +
          (z ^ 6 + z ^ 8 + z ^ 9 + z ^ 12 + z ^ 13 + z ^ 16 + z ^ 17 + z ^ 19) * y ^ 2 +
        (1) * y ^ 3) := by
    linear_combination
      ((2 - z ^ 2 - z ^ 7 - z ^ 8 + z ^ 9 - z ^ 11 - z ^ 13 - z ^ 16) +
          (2 + z - z ^ 2 - 2 * z ^ 3 + 2 * z ^ 5 + z ^ 6 - z ^ 7 - z ^ 8 + z ^ 9 + z ^ 10 +
                z ^ 15 +
              z ^ 16) *
            y ^ 1) *
        rule
  have s3 :
    ((-2 - z + z ^ 4 - z ^ 6 - z ^ 7 - z ^ 8 - z ^ 12 - z ^ 13 + z ^ 14 - z ^ 16 - z ^ 17 -
                z ^ 18) +
              (-3 - z - z ^ 2 + z ^ 3 + z ^ 4 - 2 * z ^ 6 - z ^ 7 - z ^ 8 - z ^ 9 - z ^ 11 -
                          2 * z ^ 12 -
                        z ^ 13 -
                      2 * z ^ 16 -
                    2 * z ^ 17 -
                  z ^ 19) *
                y ^ 1 +
            (z ^ 6 + z ^ 8 + z ^ 9 + z ^ 12 + z ^ 13 + z ^ 16 + z ^ 17 + z ^ 19) * y ^ 2 +
          (1) * y ^ 3) *
        (y - (z ^ 6 + z ^ 8 + z ^ 17 + z ^ 19)) =
      ((2 + 2 * z + z ^ 2 - z ^ 3 - 2 * z ^ 4 + 2 * z ^ 6 + 2 * z ^ 7 + z ^ 8 - z ^ 9 +
                          z ^ 11 +
                        z ^ 12 -
                      z ^ 14 +
                    z ^ 16 +
                  2 * z ^ 17 +
                z ^ 18) +
              (2 + z ^ 2 - z ^ 3 + 3 * z ^ 6 + 2 * z ^ 8 - z ^ 9 + z ^ 11 - z ^ 12 -
                            2 * z ^ 13 +
                          z ^ 14 -
                        z ^ 16 +
                      3 * z ^ 17 -
                    z ^ 18 +
                  3 * z ^ 19) *
                y ^ 1 +
            (-6 - z - 2 * z ^ 2 + 2 * z ^ 3 + z ^ 4 - 2 * z ^ 6 - z ^ 7 - z ^ 9 - 2 * z ^ 11 -
                          2 * z ^ 12 -
                        z ^ 14 -
                      2 * z ^ 16 -
                    2 * z ^ 17 +
                  z ^ 18 -
                z ^ 19) *
              y ^ 2 +
          (z ^ 9 + z ^ 12 + z ^ 13 + z ^ 16) * y ^ 3 +
        (1) * y ^ 4) := by
    linear_combination
      ((-2 - 2 * z - z ^ 2 + z ^ 3 + 2 * z ^ 4 + 2 * z ^ 5 + 2 * z ^ 6 - z ^ 10 - z ^ 11 +
                    z ^ 14 +
                  2 * z ^ 15 +
                z ^ 16 +
              z ^ 17) +
            (-4 - z - z ^ 2 + z ^ 3 + z ^ 4 + 4 * z ^ 5 + z ^ 7 - z ^ 11 + z ^ 12 + z ^ 13 +
                      2 * z ^ 14 +
                    2 * z ^ 15 +
                  3 * z ^ 16 +
                z ^ 18) *
              y ^ 1 +
          (3 + z ^ 2 - z ^ 3 - 3 * z ^ 5 - z ^ 7 + z ^ 11 - z ^ 12 - z ^ 14 - z ^ 15 -
                2 * z ^ 16 -
              z ^ 18) *
            y ^ 2) *
        rule
  have s4 :
    ((2 + 2 * z + z ^ 2 - z ^ 3 - 2 * z ^ 4 + 2 * z ^ 6 + 2 * z ^ 7 + z ^ 8 - z ^ 9 + z ^ 11 +
                          z ^ 12 -
                        z ^ 14 +
                      z ^ 16 +
                    2 * z ^ 17 +
                  z ^ 18) +
                (2 + z ^ 2 - z ^ 3 + 3 * z ^ 6 + 2 * z ^ 8 - z ^ 9 + z ^ 11 - z ^ 12 -
                              2 * z ^ 13 +
                            z ^ 14 -
                          z ^ 16 +
                        3 * z ^ 17 -
                      z ^ 18 +
                    3 * z ^ 19) *
                  y ^ 1 +
              (-6 - z - 2 * z ^ 2 + 2 * z ^ 3 + z ^ 4 - 2 * z ^ 6 - z ^ 7 - z ^ 9 -
                              2 * z ^ 11 -
                            2 * z ^ 12 -
                          z ^ 14 -
                        2 * z ^ 16 -
                      2 * z ^ 17 +
                    z ^ 18 -
                  z ^ 19) *
                y ^ 2 +
            (z ^ 9 + z ^ 12 + z ^ 13 + z ^ 16) * y ^ 3 +
          (1) * y ^ 4) *
        (y - (z ^ 9 + z ^ 12 + z ^ 13 + z ^ 16)) =
      ((1) + (10) * y ^ 1 + (5) * y ^ 2 + (-10) * y ^ 3 + (1) * y ^ 5) := by
    linear_combination
      ((-1 + z ^ 5 - 2 * z ^ 9 - 2 * z ^ 10 - z ^ 11 - z ^ 12 - 2 * z ^ 13 - z ^ 14) +
              (-8 + 2 * z + z ^ 2 - z ^ 3 - 2 * z ^ 4 + 8 * z ^ 5 + z ^ 7 + 2 * z ^ 8 -
                            z ^ 9 -
                          2 * z ^ 11 -
                        2 * z ^ 12 -
                      3 * z ^ 13 +
                    z ^ 14 -
                  3 * z ^ 15) *
                y ^ 1 +
            (-3 + z ^ 2 - z ^ 3 + 3 * z ^ 5 + 3 * z ^ 6 - z ^ 7 + 3 * z ^ 8 + 5 * z ^ 9 +
                        z ^ 10 +
                      3 * z ^ 12 +
                    2 * z ^ 13 -
                  z ^ 14 +
                z ^ 15) *
              y ^ 2 +
          (4 - z - 2 * z ^ 2 + 2 * z ^ 3 + z ^ 4 - 4 * z ^ 5 - z ^ 6 + z ^ 7 - 2 * z ^ 8 -
                2 * z ^ 9 -
              z ^ 12) *
            y ^ 3) *
        rule
  linear_combination
    s0 * (y - (z ^ 2 - z ^ 3 - z ^ 8 + z ^ 11 - z ^ 13 + z ^ 14 - z ^ 18)) *
                  (y -
                    (-z - z ^ 2 + z ^ 3 + z ^ 4 - z ^ 6 - z ^ 7 - z ^ 11 - z ^ 12 - z ^ 16 -
                      z ^ 17)) *
                (y - (z ^ 6 + z ^ 8 + z ^ 17 + z ^ 19)) *
              (y - (z ^ 9 + z ^ 12 + z ^ 13 + z ^ 16)) +
            s1 *
                  (y -
                    (-z - z ^ 2 + z ^ 3 + z ^ 4 - z ^ 6 - z ^ 7 - z ^ 11 - z ^ 12 - z ^ 16 -
                      z ^ 17)) *
                (y - (z ^ 6 + z ^ 8 + z ^ 17 + z ^ 19)) *
              (y - (z ^ 9 + z ^ 12 + z ^ 13 + z ^ 16)) +
          s2 * (y - (z ^ 6 + z ^ 8 + z ^ 17 + z ^ 19)) *
            (y - (z ^ 9 + z ^ 12 + z ^ 13 + z ^ 16)) +
        s3 * (y - (z ^ 9 + z ^ 12 + z ^ 13 + z ^ 16)) +
      s4

private noncomputable def quint (R : Type*) [CommRing R] : R[X] :=
  X ^ 5 - C 10 * X ^ 3 + C 5 * X ^ 2 + C 10 * X + 1

private noncomputable def shifted : ℤ[X] :=
  X ^ 5 - C 5 * X ^ 4 + C 25 * X ^ 2 - C 25 * X + C 5

private theorem qmon (R : Type*) [CommRing R] [Nontrivial R] : (quint R).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 5
  · unfold quint; compute_degree
  · norm_num [quint, coeff_X_pow, coeff_X, coeff_C_mul, Polynomial.coeff_one]

private theorem irred5 : Irreducible (quint ℚ) := by
  have shift : (algEquivAevalXAddC (-1 : ℤ)) (quint ℤ) = shifted := by
    simp only [algEquivAevalXAddC_apply, quint, shifted, map_add, map_sub, map_mul, map_pow,
      map_one, aeval_C, aeval_X, algebraMap_eq];
    norm_num; ring
  have dg : shifted.natDegree = 5 := by unfold shifted; compute_degree!
  have M : shifted.Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one 5 dg.le
    norm_num [shifted, coeff_X_pow, coeff_X, coeff_C_mul]
  have es : shifted.IsEisensteinAt (Ideal.span {(5 : ℤ)}) := by
    constructor
    · rw [M.leadingCoeff, Ideal.mem_span_singleton]; decide
    · intro n hn; rw [dg] at hn; rw [Ideal.mem_span_singleton];
      interval_cases n <;> norm_num [shifted, coeff_X_pow, coeff_X, coeff_C_mul, coeff_C]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; norm_num [shifted]
  have prime : (Ideal.span {(5 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr (by norm_num)
  have ir := es.irreducible prime M.isPrimitive (dg ▸ (by decide : 0 < 5))
  rw [← shift, MulEquiv.irreducible_iff] at ir
  have rat := ((qmon ℤ).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp ir
  have mapQ : (quint ℤ).map (algebraMap ℤ ℚ) = quint ℚ := by simp [quint, Polynomial.C_ofNat]
  rwa [mapQ] at rat

private theorem quint_map : (quint ℚ).map (algebraMap ℚ ℂ) = quint ℂ := by
  simp [quint, Polynomial.C_ofNat]

private theorem inj5 : Function.Injective (uper ζ) := by
  have eq : (∏ j : Fin 5, (X - C (uper ζ j))) = quint ℂ := by
    apply Polynomial.funext
    intro t; simpa [quint, eval_prod] using product5 ζ t prim
  have nd := Polynomial.nodup_roots (irred5.separable.map (f := algebraMap ℚ ℂ))
  rw [quint_map, ← eq, Polynomial.roots_prod _ _ (eq ▸ (qmon ℂ).ne_zero)] at nd
  simp only [roots_X_sub_C, Multiset.bind_singleton] at nd
  intro i j h; exact (Finset.nodup_map_iff_injOn.mp nd) (mem_univ i) (mem_univ j) h

private theorem invcls (a : Z) (ha : IsUnit a) : (cls a).val < 5 := by
  exact (by decide +kernel : ∀ a : Z, IsUnit a → (cls a).val < 5) a ha

private def unitidx (a : Z) (h : IsUnit a) : Fin 5 :=
  ⟨(cls a).val, invcls a h⟩

private theorem atunit (a : Z) (ha : IsUnit a) : valH a = uper ζ (unitidx a ha) := by
  rw [table]; rfl

private theorem repr (j : Fin 5) : valH ((2 : Z) ^ j.val) = uper ζ j := by
  rw [table]
  apply congrArg (period ζ); revert j; decide +kernel

private theorem realH (a : Z) : (valH a).im = 0 := by
  have pair (x : Z) : (ZMod.stdAddChar (-x) : ℂ) = (starRingEnd ℂ) (ZMod.stdAddChar x) := by
    rw [AddChar.map_neg_eq_inv]; exact Complex.inv_eq_conj (Circle.norm_coe (ZMod.toCircle x))
  have em : ∀ a : Z, a * 3 ^ 5 = -(a * 2 ^ 5) ∧ a * 4 ^ 5 = -(a * 1 ^ 5) := by decide +kernel
  have form :
    valH a =
      ZMod.stdAddChar (a * 1 ^ 5) +
        (ZMod.stdAddChar (a * 2 ^ 5) +
          (ZMod.stdAddChar (a * 3 ^ 5) + ZMod.stdAddChar (a * 4 ^ 5))) :=
    by simp [valH, Fin.sum_univ_succ]; norm_num
  rw [form, (em a).1, (em a).2, pair, pair]; simp

private theorem atNon (a : Z) (ha : ¬IsUnit a) : valH a = if a = 0 then (4 : ℂ) else -1 := by
  rw [table]; split_ifs with e
  · subst a; change period ζ 5 = 4; norm_num [period, powers]
  · have h6 : cls a = 6 := (by decide +kernel : ∀ a : Z, ¬IsUnit a → a ≠ 0 → cls a = 6) a ha e
    rw [h6]; change ζ ^ 5 + (ζ ^ 10 + (ζ ^ 15 + (ζ ^ 20 + 0))) = -1
    linear_combination rule25 prim

/-- **The quintic of the five Heilbronn periods modulo twenty-five**

Let $e_{25}(t)=\exp(2\pi i t/25)$ and $H(a)=\sum_{x=1}^4e_{25}(ax^5)$.
The fifth powers of the four nonzero residues modulo five lift to $U=\{1,7,18,24\}$.
For $a$ a unit, $H(a)$ depends exactly on the coset $aU$, with representatives $2^j$
for $0\le j<5$. The five real periods satisfy
$\prod_{j=0}^4(Y-H(2^j))=Y^5-10Y^3+5Y^2+10Y+1$, their common minimal polynomial.
Its translate by $-1$ is $Y^5-5Y^4+25Y^2-25Y+5$, Eisenstein at five.
For the other frequencies $H(0)=4$ and $H(5b)=-1$ if $5\nmid b$.
The auxiliary sum $L_5(x)=\sum_{k=1}^4x^k/k$ takes the values $4,3,4$ at $2,3,4$.

Source: Emmanuel Kowalski, [Exponential sums over finite fields: elementary methods](https://people.math.ethz.ch/~kowalski/exponential-sums-elementary.pdf#page=81),
§§6.1–6.2, pp. 79–81, Definition 6.1 and Proposition 6.4. The quintic is obtained by
collecting fifth powers in the sum at modulus twenty-five. -/
public theorem heilbronn_period_quintic_modulo_twenty_five :
    let H (a : ZMod 25) := ∑ j : Fin 4, ZMod.stdAddChar (a * ((j.val + 1 : ℕ) : ZMod 25) ^ 5)
    let U : Finset (ZMod 25) := { 1, 7, 18, 24 }
    let L (x : ZMod 5) := ∑ j : Fin 4, x ^ (j.val + 1) * ((j.val + 1 : ℕ) : ZMod 5)⁻¹
    (∀ n t : ZMod 25, (n + 5 * t) ^ 5 = n ^ 5) ∧
      (univ.image (fun j : Fin 4 ↦ ((j.val + 1 : ℕ) : ZMod 25) ^ 5) = U) ∧
        (∀ a : ZMod 25, (H a).im = 0) ∧
          (∀ a b : (ZMod 25)ˣ, H a = H b ↔ ((a / b : (ZMod 25)ˣ) : ZMod 25) ∈ U) ∧
            (∀ y : ℂ,
                (∏ j : Fin 5, (y - H ((2 : ZMod 25) ^ j.val))) =
                  y ^ 5 - 10 * y ^ 3 + 5 * y ^ 2 + 10 * y + 1) ∧
              (∀ a : (ZMod 25)ˣ,
                  minpoly ℚ (H a) = X ^ 5 - C 10 * X ^ 3 + C 5 * X ^ 2 + C 10 * X + 1) ∧
                (∀ a : ZMod 25, ¬IsUnit a → H a = if a = 0 then 4 else -1) ∧
                  (L 2, L 3, L 4) = (4, 3, 4) := by
  intro H U L
  refine ⟨by decide +kernel, by decide +kernel, realH, ?_, ?_, ?_, atNon, by decide +kernel⟩
  · intro a b; change valH a = valH b ↔ _;
    rw [atunit _ a.isUnit, atunit _ b.isUnit, inj5.eq_iff]
    exact
      (by decide +kernel :
          ∀ a b : Zˣ,
            unitidx a a.isUnit = unitidx b b.isUnit ↔
              ((a / b : Zˣ) : Z) ∈ ({ 1, 7, 18, 24 } : Finset Z))
        a b
  · intro y; change (∏ j : Fin 5, (y - valH ((2 : Z) ^ j.val))) = _; simp_rw [repr];
    exact product5 _ _ prim
  · intro a; change minpoly ℚ (valH a) = quint ℚ; apply Eq.symm;
    apply minpoly.eq_of_irreducible_of_monic irred5 _ (qmon ℚ)
    have eq := (product5 ζ (valH a) prim).symm
    rw [Finset.prod_eq_zero (mem_univ (unitidx a a.isUnit))
        (sub_eq_zero.mpr (atunit _ a.isUnit))] at eq
    simpa [quint] using eq

end MetaMathlibExt
