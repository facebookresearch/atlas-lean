/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Points of height at most d on curves of degree d (AIM rational points, Problem 27)

AIM workshop Rational and integral points on higher dimensional varieties, Problem 27 (Heath-Brown):
on a plane curve of degree `d` the number of points of height at most `d` is `≪ d³`, and some curves
have `≫ d²`. Can you do better than `≪ d³`? (Remark: `d^{5/2}` is easy.)
-/

namespace MathlibExt.NumberTheory.CurvePointsHeightDegreeAIMAlgebraicNumberTheoryProblem112Wanted

/-!
Source: AIM workshop Rational and integral points on higher dimensional varieties (2002), problem
list, https://aimath.org/WWN/qptsurface2/qptsurface2.pdf, Problem 27 (D. R. Heath-Brown).
UnsolvedMath record UM-20000460 (`AIM-ALGEBRAIC_NUMBER_THEORY-0112`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

Curves are affine plane curves `P(x, y) = 0` with `P ∈ ℚ[x, y]` irreducible of total degree `d` (an
integral curve of degree `d`), the setting of Binyamini, Cluckers and Novikov, Theorem 2.
Irreducibility is needed: a union of `d` lines carries about `d³` points of height at most `d`. A
rational number has height at most `H` when it is `a / b` with `|a|, |b| ≤ H`. The answer is stated
in the paper's quantitative form at `H = d` (`d ≥ 3`; Theorem 2 holds for every `H ≥ 2`): at most
`c d² d^{2/d} (log d)^κ` points, which beats both `d³` and Heath-Brown's `d^{5/2}`.
-/

/-- A rational number has height at most `H` if in lowest terms `a / b` both `|a| ≤ H` and
`b ≤ H`. -/
@[expose] public def RatHeightLE (q : ℚ) (H : ℕ) : Prop :=
  q.num.natAbs ≤ H ∧ q.den ≤ H

/-- The number of rational points `(x, y)` of the plane curve `P = 0` whose coordinates have
height at most `H`. -/
@[expose] public noncomputable def curvePointCount (P : MvPolynomial (Fin 2) ℚ)
    (H : ℕ) : ℕ :=
  Set.ncard {x : Fin 2 → ℚ | MvPolynomial.eval x P = 0 ∧ ∀ i, RatHeightLE (x i) H}

/-- Heath-Brown's question (AIM workshop Rational and integral points on higher dimensional
varieties, Problem 27), in the quantitative form of its answer: there are absolute constants `c`
and `κ` such that every irreducible plane curve `P = 0` over `ℚ` of degree `d ≥ 3` has at most
`c d² d^{2/d} (log d)^κ` rational points whose coordinates have height at most `d`. -/
@[expose] public def planeCurvePointsAtHeightDegree : Prop :=
  ∃ c κ : ℝ, ∀ d : ℕ, 3 ≤ d → ∀ P : MvPolynomial (Fin 2) ℚ, Irreducible P →
    P.totalDegree = d →
      (curvePointCount P d : ℝ) ≤ c * (d : ℝ) ^ 2 * (d : ℝ) ^ ((2 : ℝ) / d) * Real.log d ^ κ

open MvPolynomial

/-- The rational numbers `a / b` with `|a| ≤ H` and `1 ≤ b ≤ H`, as a finite set. -/
noncomputable def ratHeightLEFinset (H : ℕ) : Finset ℚ :=
  (Finset.Icc (-(H : ℤ)) H ×ˢ Finset.Icc 1 H).image fun p => (p.1 : ℚ) / (p.2 : ℚ)

/-- Every rational number of height at most `H` lies in `ratHeightLEFinset H`. -/
theorem mem_ratHeightLEFinset {q : ℚ} {H : ℕ} (hq : RatHeightLE q H) :
    q ∈ ratHeightLEFinset H := by
  refine Finset.mem_image.2 ⟨(q.num, q.den), ?_, Rat.num_div_den q⟩
  obtain ⟨h1, h2⟩ := hq
  have h0 := q.pos
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

/-- There are at most `(2H + 1) H` rational numbers of height at most `H`. -/
theorem card_ratHeightLEFinset_le (H : ℕ) :
    (ratHeightLEFinset H).card ≤ (2 * H + 1) * H := by
  refine Finset.card_image_le.trans ?_
  have h1 : ((H : ℤ) + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
  rw [Finset.card_product, Int.card_Icc, Nat.card_Icc, h1, Nat.add_sub_cancel]

theorem grid_bound (P : MvPolynomial (Fin 2) ℚ) (d : ℕ) :
    curvePointCount P d ≤ ((2 * d + 1) * d) ^ 2 := by
  let S := {x : Fin 2 → ℚ | eval x P = 0 ∧ ∀ i, RatHeightLE (x i) d}
  let A := ratHeightLEFinset d
  have hm : Set.MapsTo (fun x : Fin 2 → ℚ => (x 0, x 1)) S (↑(A ×ˢ A) : Set (ℚ × ℚ)) := by
    intro x hx
    exact Finset.mem_product.mpr ⟨mem_ratHeightLEFinset (hx.2 0), mem_ratHeightLEFinset (hx.2 1)⟩
  have hi : Set.InjOn (fun x : Fin 2 → ℚ => (x 0, x 1)) S := by
    intro x _ y _ he
    have h := Prod.mk.inj he
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  refine (Set.ncard_le_ncard_of_injOn _ hm hi).trans ?_
  rw [Set.ncard_coe_finset, Finset.card_product, ← sq]
  exact Nat.pow_le_pow_left (card_ratHeightLEFinset_le d) _

noncomputable section

open Module LinearMap

abbrev Plane (K : Type) [CommRing K] := MvPolynomial (Fin 2) K
abbrev Point (K : Type) := Fin 2 → K
abbrev Forms (K : Type) [CommRing K] (n : ℕ) := restrictTotalDegree (Fin 2) K n
abbrev Indices (n : ℕ) := {a : Fin 2 →₀ ℕ // a.degree ≤ n}

def translate {K : Type} [CommRing K] (x : Point K) : Plane K →ₐ[K] Plane K :=
  aeval (fun i => X i + C (x i))

def lowOrder {K : Type} [CommRing K] (F : Plane K) (x : Point K) (m : ℕ) : Prop :=
  ∃ a : Indices m, (translate x F).coeff a.val ≠ 0

def scale (d : ℕ) := Nat.log 2 d + 1
def smallDeg (d : ℕ) := 4096 * scale d
def cutoff (d : ℕ) := d / (128 * scale d)
def primeBound (d : ℕ) := (smallDeg d + 2) ^ 6

def integralAt (p : ℕ) (x : Point ℚ) : Prop := ∀ i, ¬p ∣ (x i).den

def reduce (p : ℕ) [Fact p.Prime] (x : Point ℚ) : Point (ZMod p) :=
  fun i => ((x i).num : ZMod p) / ((x i).den : ZMod p)

def fibre (S : Finset (Point ℚ)) (p : ℕ) [Fact p.Prime] (z : Point (ZMod p)) :
    Finset (Point ℚ) := by
  classical
  exact S.filter fun x => integralAt p x ∧ reduce p x = z

/-! ## Bounded-degree polynomials and affine intersections -/

def pad (n : ℕ) : Indices n ≃ {f : Fin 3 → ℕ // ∑ i, f i = n} where
  toFun a := ⟨Fin.cons (n - a.val.degree) a.val, by
    rw [Fin.sum_univ_succ]
    simpa [← Finsupp.degree_eq_sum] using Nat.sub_add_cancel a.property⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i : Fin 2 => f.val i.succ), by
    rw [Finsupp.degree_eq_sum]
    change ∑ i : Fin 2, f.val i.succ ≤ n
    simpa only [← f.property, Fin.sum_univ_succ] using
      Nat.le_add_left (∑ i : Fin 2, f.val i.succ) (f.val 0)⟩
  left_inv a := by ext i; rfl
  right_inv f := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change n - (Finsupp.equivFunOnFinite.symm (fun j : Fin 2 => f.val j.succ)).degree = f.val 0
    rw [Finsupp.degree_eq_sum]
    change n - (∑ j : Fin 2, f.val j.succ) = f.val 0
    have h := f.property
    rw [Fin.sum_univ_succ] at h
    omega

instance (n : ℕ) : Fintype (Indices n) := Fintype.ofEquiv _
  ((Sym.equivNatSumOfFintype (Fin 3) n).trans (pad n).symm)

theorem card_indices (n : ℕ) : 2 * Fintype.card (Indices n) = (n + 1) * (n + 2) := by
  rw [Fintype.card_congr ((pad n).trans (Sym.equivNatSumOfFintype (Fin 3) n).symm),
    Sym.card_sym_eq_choose, Fintype.card_fin, show 3 + n - 1 = 2 + n by omega,
    ← Nat.choose_symm_add, Nat.choose_two_right, show 2 + n - 1 = n + 1 by omega]
  have hd : 2 ∣ (2 + n) * (n + 1) := by
    rcases Nat.even_or_odd n with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨(1 + a) * (a + a + 1), by ring⟩
    · exact ⟨(2 + (2 * a + 1)) * (a + 1), by ring⟩
  rw [Nat.mul_div_cancel' hd]
  ring

theorem dimForms (K : Type) [Field K] (n : ℕ) :
    2 * finrank K (Forms K n) = (n + 1) * (n + 2) := by
  have hc : finrank K (Forms K n) = Nat.card (Indices n) :=
    finrank_eq_nat_card_basis (basisRestrictSupport K {a : Fin 2 →₀ ℕ | a.degree ≤ n})
  rw [hc, Nat.card_eq_fintype_card, card_indices]

theorem deg_form {K : Type} [CommRing K] {n : ℕ} (f : Forms K n) : f.val.totalDegree ≤ n :=
  (mem_restrictTotalDegree _ _ _).mp f.property

theorem affine_interp (S : Finset (Point ℚ)) (f : S → ℚ) :
    ∃ P : Plane ℚ, P.totalDegree ≤ S.card ∧ ∀ x : S, eval x.val P = f x := by
  classical
  have sep (x y : S) : ∃ P : Plane ℚ, P.totalDegree ≤ 1 ∧ eval x.val P = 1 ∧
      (x ≠ y → eval y.val P = 0) := by
    by_cases h : x = y
    · exact ⟨1, by simp, by simp, fun hn => (hn h).elim⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun hxy : x.val = y.val => h (Subtype.ext hxy))
    refine ⟨C ((x.val i - y.val i)⁻¹) * (X i - C (y.val i)), ?_, ?_, ?_⟩
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      exact (totalDegree_sub _ _).trans (by simp)
    · simp [inv_mul_cancel₀ (sub_ne_zero.mpr hi)]
    · simp
  choose L hdeg heval hsep using sep
  refine ⟨∑ x : S, C (f x) * ∏ y : S, L x y, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro x _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun y _ => hdeg x y).trans
      (by simp))
  · intro x
    rw [map_sum, Finset.sum_eq_single x]
    · simp [heval]
    · intro y _ hy
      rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ x) (hsep y x hy), mul_zero]
    · simp

theorem affine_intersection {P Q : Plane ℚ} (hP : Irreducible P) (hQ : Q ≠ 0)
    (hdeg : Q.totalDegree < P.totalDegree) (S : Finset (Point ℚ))
    (hS : ∀ x ∈ S, eval x P = 0 ∧ eval x Q = 0) : S.card ≤ P.totalDegree * Q.totalDegree := by
  classical
  let n := S.card
  let d := P.totalDegree
  let e := Q.totalDegree
  let V := Forms ℚ
  let A : V (n + e) × V (n + d) →ₗ[ℚ] V (n + d + e) :=
    { toFun := fun f => ⟨P * f.1.val + Q * f.2.val, by
        rw [mem_restrictTotalDegree]
        apply (totalDegree_add _ _).trans
        apply max_le
        · exact (totalDegree_mul _ _).trans ((Nat.add_le_add_left (deg_form f.1) _).trans
            (by unfold d; omega))
        · exact (totalDegree_mul _ _).trans ((Nat.add_le_add_left (deg_form f.2) _).trans
            (by unfold e; omega))⟩
      map_add' := by intro x y; ext1; simp [mul_add]; ring
      map_smul' := by intro r x; ext1; simp [smul_add] }
  let B : V n →ₗ[ℚ] V (n + e) × V (n + d) :=
    { toFun := fun f => (⟨-(Q * f.val), by
        rw [mem_restrictTotalDegree, totalDegree_neg]
        exact (totalDegree_mul _ _).trans ((Nat.add_le_add_left (deg_form f) _).trans
          (by unfold e; omega))⟩, ⟨P * f.val, by
        rw [mem_restrictTotalDegree]
        exact (totalDegree_mul _ _).trans ((Nat.add_le_add_left (deg_form f) _).trans
          (by unfold d; omega))⟩)
      map_add' := by
        intro x y
        apply Prod.ext <;> apply Subtype.ext
        · change -(Q * (x.val + y.val)) = -(Q * x.val) + -(Q * y.val)
          ring
        · exact mul_add _ _ _
      map_smul' := by intro r x; apply Prod.ext <;> apply Subtype.ext <;> simp }
  let E : V (n + d + e) →ₗ[ℚ] (S → ℚ) :=
    LinearMap.pi fun x => (aeval x.val).toLinearMap.comp (restrictTotalDegree _ ℚ _).subtype
  have hE : Function.Surjective E := by
    intro y
    obtain ⟨R, hR, hr⟩ := affine_interp S y
    exact ⟨⟨R, (mem_restrictTotalDegree _ _ _).mpr (hR.trans (by unfold n; omega))⟩, funext hr⟩
  have hAE : LinearMap.range A ≤ LinearMap.ker E := by
    rintro _ ⟨f, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext x
    change eval x.val (P * f.1.val + Q * f.2.val) = 0
    simp [(hS _ x.property).1, (hS _ x.property).2]
  have hAB : LinearMap.ker A ≤ LinearMap.range B := by
    intro f hf
    have heq : P * f.1.val + Q * f.2.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hf)
    have hs : Q * f.2.val = P * (-f.1.val) := by
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans heq)
    have hpd : ¬P ∣ Q := fun h => (not_le.mpr hdeg) (totalDegree_le_of_dvd_of_isDomain h hQ)
    obtain ⟨R, hR⟩ := (hP.prime.dvd_or_dvd (show P ∣ Q * f.2.val from ⟨_, hs⟩)).resolve_left hpd
    have hr : R.totalDegree ≤ n := by
      by_cases hz : R = 0
      · simp [hz]
      have ht := deg_form f.2
      rw [hR, totalDegree_mul_of_isDomain hP.ne_zero hz] at ht
      unfold d at ht
      omega
    refine ⟨⟨R, (mem_restrictTotalDegree _ _ _).mpr hr⟩,
      Prod.ext (Subtype.ext ?_) (Subtype.ext hR.symm)⟩
    change -(Q * R) = f.1.val
    apply mul_left_cancel₀ hP.ne_zero
    rw [mul_neg, mul_left_comm, ← hR]
    exact neg_eq_of_add_eq_zero_left heq
  have hu := (Submodule.finrank_mono hAB).trans (LinearMap.finrank_range_le B)
  have hv := Submodule.finrank_mono hAE
  have h1 := LinearMap.finrank_range_add_finrank_ker A
  have h2 := LinearMap.finrank_range_add_finrank_ker E
  rw [finrank_prod] at h1
  rw [LinearMap.range_eq_top.mpr hE, finrank_top, finrank_pi, Fintype.card_coe] at h2
  change S.card ≤ d * e
  unfold V at hu h1 h2
  linarith [dimForms ℚ n, dimForms ℚ (n + e), dimForms ℚ (n + d), dimForms ℚ (n + d + e)]

theorem clear_coeffs (P : Plane ℚ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∃ F : Plane ℤ, map (Int.castRingHom ℚ) F = C (c : ℚ) * P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, by positivity, C a.num, ?_⟩
    rw [map_C, ← map_mul]
    exact congrArg C (by simp [mul_comm])
  | add P Q hp hq =>
    obtain ⟨a, ha, A, hA⟩ := hp
    obtain ⟨b, hb, B, hB⟩ := hq
    refine ⟨a * b, mul_ne_zero ha hb, C (b : ℤ) * A + C (a : ℤ) * B, ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, hA, hB, Nat.cast_mul, map_mul]
    simp only [Int.coe_castRingHom, Int.cast_natCast]
    ring
  | mul_X P i hp =>
    obtain ⟨a, ha, A, hA⟩ := hp
    exact ⟨a, ha, A * X i, by rw [map_mul, hA, map_X, mul_assoc]⟩

theorem integral_model (P : Plane ℚ) (hP : P ≠ 0) (p : ℕ) [hp : Fact p.Prime] :
    ∃ F : Plane ℤ, F.totalDegree ≤ P.totalDegree ∧ map (Int.castRingHom (ZMod p)) F ≠ 0 ∧
      ∀ x : Point ℚ, eval x P = 0 → eval x (map (Int.castRingHom ℚ) F) = 0 := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp (mt (MvPolynomial.ext P 0) hP)
  change P.coeff i ≠ 0 at hi
  let Good (n : ℕ) := ∃ (F : Plane ℤ) (c : ℚ), c ≠ 0 ∧
    map (Int.castRingHom ℚ) F = C c * P ∧ (F.coeff i).natAbs = n
  have hex : ∃ n, Good n := by
    obtain ⟨c, hc, F, hF⟩ := clear_coeffs P
    exact ⟨_, F, c, by exact_mod_cast hc, hF, rfl⟩
  obtain ⟨F, c, hc, hF, hiF⟩ := Nat.find_spec hex
  refine ⟨F, ?_, ?_, fun x hx => by rw [hF, map_mul, hx, mul_zero]⟩
  · have hs : (map (Int.castRingHom ℚ) F).support = F.support :=
      support_map_of_injective F (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
    unfold totalDegree
    rw [← hs, hF]
    exact (totalDegree_mul (C c) P).trans (by rw [totalDegree_C, zero_add]; exact le_rfl)
  · intro hz
    have hdiv := (C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod p)) (p : ℤ)
      (fun a => ZMod.intCast_zmod_eq_zero_iff_dvd a p) F).mpr hz
    obtain ⟨G, hG⟩ := hdiv
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hmap : map (Int.castRingHom ℚ) G = C (c / p) * P := by
      apply mul_left_cancel₀ (show C (p : ℚ) ≠ (0 : Plane ℚ) by simpa using hpq)
      simp only [hG, map_mul, map_C, Int.coe_castRingHom, Int.cast_natCast] at hF
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hpq, hF]
    have hmin := Nat.find_min' hex (show Good (G.coeff i).natAbs from
      ⟨G, c / p, div_ne_zero hc hpq, hmap, rfl⟩)
    have hne : G.coeff i ≠ 0 := by
      intro h0
      have h := congrArg (fun Q : Plane ℚ => Q.coeff i) hmap
      simp [coeff_map, coeff_C_mul, h0, hi, hc, hpq] at h
    rw [← hiF, hG, coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast] at hmin
    exact (not_le.mpr (lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hne) hp.out.one_lt)) hmin

/-! ## Multiplicities and interpolation -/

section Multiplicity

variable {K : Type} [Field K]

theorem degree_translate (x : Point K) (F : Plane K) :
    (translate x F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun a ha => ?_
  rw [translate, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  refine le_trans (b := a.degree) (Finset.sum_le_sum fun i _ => ?_) (Finset.le_sup ha)
  apply (totalDegree_pow _ _).trans
  have h : (X i + C (x i) : Plane K).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (by simp)
  exact (Nat.mul_le_mul_left (a i) h).trans (by simp)

theorem translate_injective (x : Point K) (F : Plane K) : translate (-x) (translate x F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [translate, MvPolynomial.algebraMap_eq]
  | add P Q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X P i hp => rw [map_mul, map_mul, hp]; simp [translate, MvPolynomial.algebraMap_eq]

theorem eval_translate {R : Type} [CommRing R] (x y : Point R) (F : Plane R) :
    eval y (translate x F) = eval (y + x) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [translate, MvPolynomial.algebraMap_eq]
  | add P Q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X P i hp => rw [map_mul, map_mul, map_mul, hp]; simp [translate]

def ord (F : Plane K) := (F : MvPowerSeries (Fin 2) K).order

theorem ord_mul (F G : Plane K) : ord (F * G) = ord F + ord G := by
  rw [ord, MvPolynomial.coe_mul, MvPowerSeries.order_mul]; rfl

theorem ord_le_deg {F : Plane K} (hF : F ≠ 0) : ord F ≤ F.totalDegree := by
  obtain ⟨a, ha⟩ := not_forall.mp (mt (MvPolynomial.ext F 0) hF)
  change F.coeff a ≠ 0 at ha
  have hm : a ∈ F.support := mem_support_iff.mpr ha
  exact (MvPowerSeries.order_le (f := (F : MvPowerSeries (Fin 2) K)) (d := a) ha).trans
    (Nat.cast_le.mpr (show a.degree ≤ F.totalDegree from Finset.le_sup hm))

theorem ord_translate_zero (x : Point K) (F : Plane K) (h : eval x F ≠ 0) :
    ord (translate x F) = 0 := by
  have ha : (translate x F).coeff 0 ≠ 0 := by
    rw [← constantCoeff_eq, ← eval_zero, eval_translate, zero_add]
    exact h
  simpa [ord] using MvPowerSeries.order_le (f := (translate x F : MvPowerSeries (Fin 2) K))
    (d := 0) ha

theorem ord_translate_pow (x : Point K) (F : Plane K) (h : eval x F = 0) (n : ℕ) :
    ↑n ≤ ord (translate x (F ^ n)) := by
  rw [ord, map_pow, MvPolynomial.coe_pow]
  apply MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero
  change constantCoeff (translate x F) = 0
  rw [← eval_zero, eval_translate, zero_add, h]

theorem ord_sum {ι : Type} (S : Finset ι) (f : ι → Plane K) {m : ℕ} (h : ∀ i ∈ S, ↑m ≤ ord (f i)) :
    ↑m ≤ ord (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ord]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, ord, MvPolynomial.coe_add]
    apply le_trans _ MvPowerSeries.min_order_le_add
    exact le_min (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem separate_jets {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (x : ι → Point K) (L : ι → Plane K) (F G : Plane K) (H : ι → Forms K m)
    (hL : ∀ i j, eval (x j) (L i) = if i = j then 1 else 0)
    (ho : ∀ i, ¬lowOrder F (x i) m)
    (h : F * G + ∑ i, L i ^ (m + 1) * (H i).val = 0) : H = 0 := by
  funext i
  apply Subtype.ext
  change (H i).val = 0
  by_contra hn
  have ht : translate (x i) (H i).val ≠ 0 := by
    intro he
    apply hn
    rw [← translate_injective (x i) (H i).val, he, map_zero]
  have hl : ord (translate (x i) (L i ^ (m + 1) * (H i).val)) ≤ m := by
    rw [map_mul, ord_mul, ord_translate_zero _ _ (by simp [hL]), zero_add]
    exact (ord_le_deg ht).trans (Nat.cast_le.mpr
      ((degree_translate _ _).trans (deg_form (H i))))
  have h1 : ↑(m + 1 : ℕ) ≤ ord (translate (x i) F) := by
    refine MvPowerSeries.nat_le_order fun a ha => ?_
    change (translate (x i) F).coeff a = 0
    exact not_not.mp fun hne => ho i ⟨⟨a, Nat.le_of_lt_succ ha⟩, hne⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_left_comm] at h
  have hh := eq_neg_of_add_eq_zero_left h
  have coeneg (R : Plane K) : ((-R : Plane K) : MvPowerSeries (Fin 2) K) = -R :=
    map_neg MvPolynomial.coeToMvPowerSeries.ringHom R
  rw [hh, map_neg, map_add, map_mul, map_sum, ord, coeneg,
    MvPowerSeries.order_neg, MvPolynomial.coe_add] at hl
  have h2 : ↑(m + 1 : ℕ) ≤ ord (∑ j ∈ Finset.univ.erase i,
      translate (x i) (L j ^ (m + 1) * (H j).val)) := by
    refine ord_sum _ _ fun j hj => ?_
    rw [map_mul, ord_mul]
    exact le_add_right (ord_translate_pow _ _ (by simp [hL, (Finset.mem_erase.mp hj).1]) _)
  have h3 : ↑(m + 1 : ℕ) ≤ ord (translate (x i) F * translate (x i) G) := by
    rw [ord_mul]
    exact le_add_right h1
  have hcontra := (le_min h3 h2).trans (MvPowerSeries.min_order_le_add.trans hl)
  exact (not_le.mpr (Nat.lt_succ_self m)) (Nat.cast_le.mp hcontra)

end Multiplicity

theorem lowOrder_of_interpolation {K : Type} [Field K] {e m d : ℕ} (he : 1 ≤ e)
    (h : 32 * d ≤ e * (m + 1)) (F : Plane K) (hF : F ≠ 0) (hdeg : F.totalDegree ≤ d)
    (x : Indices e → Point K)
    (hx : ∀ i, ∃ L : Plane K, L.totalDegree ≤ e ∧ ∀ j, eval (x j) L = if i = j then 1 else 0) :
    ∃ i, lowOrder F (x i) m := by
  classical
  by_contra! ho
  choose L hdegL hL using hx
  let b := e * (m + 1) + m - d
  have hb : b + d = e * (m + 1) + m := Nat.sub_add_cancel (by omega)
  let J : Forms K b × (Indices e → Forms K m) →ₗ[K] Forms K (b + d) :=
    { toFun := fun z => ⟨F * z.1.val + ∑ i, L i ^ (m + 1) * (z.2 i).val, by
        rw [mem_restrictTotalDegree]
        refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_finsetSum_le fun i _ => ?_))
        · exact (totalDegree_mul _ _).trans ((Nat.add_le_add hdeg (deg_form _)).trans
            (by rw [add_comm]))
        · refine (totalDegree_mul _ _).trans ?_
          rw [hb, mul_comm e]
          exact Nat.add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hdegL i)))
            (deg_form _)⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        simp [mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro a b
        apply Subtype.ext
        simp [smul_add, Finset.smul_sum] }
  have hj : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have hz' : F * z.1.val + ∑ i, L i ^ (m + 1) * (z.2 i).val = 0 := congrArg Subtype.val hz
    have heq := separate_jets x L F z.1.val z.2 hL ho hz'
    rw [heq] at hz'
    exact Prod.ext (by simpa [hF] using hz') heq
  have hr := LinearMap.finrank_le_finrank_of_injective hj
  rw [finrank_prod, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hr
  have hc := card_indices e
  have hm := dimForms K m
  have h1 : e ^ 2 * (m + 1) ^ 2 ≤ 4 * Fintype.card (Indices e) * finrank K (Forms K m) := by
    have hle₁ : e ^ 2 ≤ 2 * Fintype.card (Indices e) := by rw [hc]; nlinarith
    have hle₂ : (m + 1) ^ 2 ≤ 2 * finrank K (Forms K m) := by rw [hm]; nlinarith
    nlinarith only [Nat.mul_le_mul hle₁ hle₂]
  have h2 : 2 * b + d + 3 ≤ 7 * (e * (m + 1)) := by nlinarith
  have h3 := Nat.mul_le_mul h h2
  have h4 : 0 < e ^ 2 * (m + 1) ^ 2 := by positivity
  nlinarith only [h1, h3, h4, hr, dimForms K b, dimForms K (b + d)]

/-! ## Polynomial congruences on a residue class -/

section Auxiliary

def ofCoeffs {R : Type} [CommRing R] {n : ℕ} (c : Indices n → R) : Plane R :=
  ∑ a, monomial a.val (c a)

theorem degree_ofCoeffs {R : Type} [CommRing R] {n : ℕ} (c : Indices n → R) :
    (ofCoeffs c).totalDegree ≤ n :=
  totalDegree_finsetSum_le fun a _ => (totalDegree_monomial_le _ _).trans a.property

theorem coeff_ofCoeffs {R : Type} [CommRing R] {n : ℕ} (c : Indices n → R) (a : Indices n) :
    (ofCoeffs c).coeff a.val = c a := by
  classical
  rw [ofCoeffs, coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    exact (coeff_monomial _ _ _).trans (ite_eq_right (fun h => hb (Subtype.ext h)))
  · simp

theorem deg_map {R K : Type} [CommRing R] [CommRing K] (f : R →+* K) (F : Plane R) :
    (map f F).totalDegree ≤ F.totalDegree := Finset.sup_mono (support_map_subset f F)

theorem jet_cancel {p m n : ℕ} [hp : Fact p.Prime] (F : Plane ℤ)
    (ho : ord (map (Int.castRingHom (ZMod p)) F) ≤ m) (h : m ≤ n)
    (s : ℕ) (G : Plane ℤ) (hG : G.totalDegree ≤ n - m)
    (hjet : ∀ a : Indices n, (p : ℤ) ^ s ∣ (F * G).coeff a.val) :
    ∀ a, (p : ℤ) ^ s ∣ G.coeff a := by
  induction s generalizing G with
  | zero => simp
  | succ s ih =>
    let f := Int.castRingHom (ZMod p)
    have hz : map f G = 0 := by
      by_contra hn
      have h1 : ↑(n + 1 : ℕ) ≤ ord (map f (F * G)) := by
        apply MvPowerSeries.nat_le_order
        intro a ha
        change (map f (F * G)).coeff a = 0
        rw [coeff_map]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
          (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) (hjet ⟨a, Nat.le_of_lt_succ ha⟩))
      rw [map_mul, ord_mul] at h1
      have h2 : ord (map f G) ≤ ↑(n - m) :=
        (ord_le_deg hn).trans (Nat.cast_le.mpr ((deg_map _ G).trans hG))
      have h3 := h1.trans (add_le_add ho h2)
      rw [← Nat.cast_add, Nat.add_sub_of_le h] at h3
      exact (not_le.mpr (Nat.lt_succ_self n)) (Nat.cast_le.mp h3)
    obtain ⟨H, rfl⟩ := (C_dvd_iff_map_hom_eq_zero f (p : ℤ)
      (fun a => ZMod.intCast_zmod_eq_zero_iff_dvd a p) G).mpr hz
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hd : H.totalDegree ≤ n - m := by
      by_cases hn : H = 0
      · simp [hn]
      rw [totalDegree_mul_of_isDomain (by simpa using hpz) hn, totalDegree_C, zero_add] at hG
      exact hG
    have hv (a : Indices n) : (p : ℤ) ^ s ∣ (F * H).coeff a.val := by
      have hx := hjet a
      rw [mul_left_comm, coeff_C_mul, pow_succ'] at hx
      exact (mul_dvd_mul_iff_left hpz).mp hx
    intro a
    rw [pow_succ', coeff_C_mul]
    exact mul_dvd_mul_left _ (ih H hd hv a)

def pigeonSize (d : ℕ) := 8 * d * scale d

theorem pigeon_arith {d : ℕ} (hd : 3 ≤ d) :
    let t := pigeonSize d
    let m := cutoff d
    m ≤ 2 * t ∧
      2 * t * Fintype.card (Indices (2 * t)) <
        t * Fintype.card (Indices (d - 1)) + 2 * t * Fintype.card (Indices (2 * t - m)) := by
  dsimp only
  set m := cutoff d
  set t := pigeonSize d
  have ht : 0 < t := by unfold t pigeonSize scale; positivity
  have hml : m * (128 * scale d) ≤ d := Nat.div_mul_le_self _ _
  have hmd : m ≤ d := Nat.div_le_self _ _
  have hd' : d ≤ t := by unfold t pigeonSize scale; nlinarith
  have hm : m ≤ 2 * t := by omega
  refine ⟨hm, ?_⟩
  have hn : 16 * t * m ≤ d ^ 2 := by
    unfold t pigeonSize
    nlinarith only [Nat.mul_le_mul_left d hml]
  have hc := card_indices (2 * t - m)
  have hc' := card_indices (d - 1)
  rw [show d - 1 + 1 = d by omega, show d - 1 + 2 = d + 1 by omega] at hc'
  have hx : 2 * Fintype.card (Indices (2 * t)) <
      Fintype.card (Indices (d - 1)) + 2 * Fintype.card (Indices (2 * t - m)) := by
    zify [hm] at hc hc' hn hmd hd ht hd' ⊢
    have hy := card_indices (2 * t)
    zify at hy
    nlinarith [show (m : ℤ) ≤ t by omega, sq_nonneg ((m : ℤ) - 2)]
  nlinarith only [Nat.mul_lt_mul_of_pos_left hx ht]

theorem box_inj {B : ℕ} (a b : Fin B) (h : (B : ℤ) ∣ ((a.val : ℤ) - b.val)) : a = b := by
  have hp := a.isLt
  have hq := b.isLt
  have hl : |(a.val : ℤ) - b.val| < B := by rw [abs_lt]; omega
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
  exact Fin.ext (by omega)

def boxPoly {n B : ℕ} (c : Indices n → Fin B) : Plane ℤ :=
  ofCoeffs fun a => (c a).val

theorem pigeon_jet {d : ℕ} (hd : 3 ≤ d) (p : ℕ) [hp : Fact p.Prime] (F : Plane ℤ)
    (ho : ord (map (Int.castRingHom (ZMod p)) F) ≤ cutoff d) (z : Point ℤ) :
    let s := 2 * pigeonSize d
    let B := p ^ pigeonSize d
    ∃ a b : Indices (d - 1) → Fin B, a ≠ b ∧ ∃ G : Plane ℤ,
      ∀ i : Indices s, (p : ℤ) ^ s ∣
        (translate z (boxPoly a - boxPoly b) + F * G).coeff i.val := by
  classical
  intro s B
  let m := cutoff d
  let U := Indices (d - 1) → Fin B
  let W := Indices (s - m) → Fin (p ^ s)
  let code (u : U × W) : Indices s → Fin (p ^ s) := fun i =>
    ⟨((translate z (boxPoly u.1) + F * boxPoly u.2).coeff i.val : ZMod (p ^ s)).val,
      ZMod.val_lt _⟩
  obtain ⟨hm, hc⟩ := pigeon_arith hd
  have hlt : Fintype.card (Indices s → Fin (p ^ s)) < Fintype.card (U × W) := by
    simp only [U, W, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, B, ← pow_mul, ← pow_add]
    exact Nat.pow_lt_pow_right hp.out.one_lt hc
  obtain ⟨a, b, hn, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt code hlt
  let G := boxPoly a.2 - boxPoly b.2
  have hv (i : Indices s) : (p : ℤ) ^ s ∣
      (translate z (boxPoly a.1 - boxPoly b.1) + F * G).coeff i.val := by
    have he := congrArg Fin.val (congrFun hab i)
    have he' := ZMod.val_injective (n := p ^ s) he
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [map_sub, show translate z (boxPoly a.1) - translate z (boxPoly b.1) + F * G =
        (translate z (boxPoly a.1) + F * boxPoly a.2) -
        (translate z (boxPoly b.1) + F * boxPoly b.2) by unfold G; ring,
      coeff_sub, Int.cast_sub]
    exact sub_eq_zero.mpr he'
  refine ⟨a.1, b.1, ?_, G, hv⟩
  intro he
  have hg : G.totalDegree ≤ s - m :=
    (totalDegree_sub _ _).trans (max_le (degree_ofCoeffs _) (degree_ofCoeffs _))
  have hz := jet_cancel F ho hm s G hg (by simpa [he] using hv)
  apply hn
  apply Prod.ext he
  funext i
  apply box_inj
  simpa only [G, boxPoly, coeff_sub, coeff_ofCoeffs, Nat.cast_pow] using hz i.val

def weight (x : Point ℚ) (n : ℕ) : ℤ := ∏ i, ((x i).den : ℤ) ^ (n + 1)

def entry (x : Point ℚ) {n : ℕ} (a : Indices n) : ℤ :=
  ∏ i, (x i).num ^ a.val i * ((x i).den : ℤ) ^ (n + 1 - a.val i)

theorem exp_le {n : ℕ} (a : Indices n) (j : Fin 2) : a.val j ≤ n := by
  have h := a.property
  rw [Finsupp.degree_eq_sum] at h
  exact (Finset.single_le_sum (f := fun i => a.val i) (fun i _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans h

theorem weight_unit {R : Type} [CommRing R] {x : Point ℚ} (n : ℕ)
    (h : ∀ i, IsUnit ((x i).den : R)) : IsUnit (weight x n : R) := by
  simp only [weight, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
  rw [Fin.prod_univ_two]
  exact ((h 0).pow _).mul ((h 1).pow _)

theorem weight_ne (x : Point ℚ) (n : ℕ) : (weight x n : ℚ) ≠ 0 :=
  (weight_unit n (x := x) fun i => isUnit_iff_ne_zero.mpr (by positivity)).ne_zero

theorem entry_eq {R : Type} [CommRing R] {x : Point ℚ} {y : Point R}
    (h : ∀ i, y i * ((x i).den : R) = ((x i).num : R)) {n : ℕ} (a : Indices n) :
    (entry x a : R) = (weight x n : R) * ∏ i, y i ^ a.val i := by
  simp only [entry, weight, Int.cast_prod, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← h i, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_succ_of_le (exp_le a i)),
    mul_comm]

theorem eval_ofCoeffs {R : Type} [CommRing R] {x : Point ℚ} {y : Point R}
    (h : ∀ i, y i * ((x i).den : R) = ((x i).num : R)) {n : ℕ} (c : Indices n → R) :
    (weight x n : R) * eval y (ofCoeffs c) = ∑ a, (entry x a : R) * c a := by
  rw [ofCoeffs, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), entry_eq h]
  ring

theorem entry_bound {d n : ℕ} {x : Point ℚ} (hh : ∀ i, RatHeightLE (x i) d) (a : Indices n) :
    |entry x a| ≤ (d : ℤ) ^ (2 * (n + 1)) := by
  rw [entry, Finset.abs_prod]
  calc
    _ ≤ ∏ _ : Fin 2, (d : ℤ) ^ (n + 1) := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
      intro i _
      have h₁ : |(x i).num| ≤ (d : ℤ) := by
        rw [← Int.natCast_natAbs, Int.ofNat_le]
        exact (hh i).1
      have h₂ : ((x i).den : ℤ) ≤ d := by exact_mod_cast (hh i).2
      rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (Int.natCast_nonneg _)]
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h₁ _)
        (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity)).trans
          (by rw [← pow_add, Nat.add_sub_of_le (Nat.le_succ_of_le (exp_le a i))])
    _ = _ := by simp [← pow_mul, mul_comm]

theorem ofCoeffs_coeff {R : Type} [CommRing R] {n : ℕ} (F : Plane R) (h : F.totalDegree ≤ n) :
    ofCoeffs (fun a : Indices n => F.coeff a.val) = F := by
  apply MvPolynomial.ext
  intro i
  by_cases hi : i.degree ≤ n
  · exact coeff_ofCoeffs _ ⟨i, hi⟩
  · have hz (G : Plane R) (hg : G.totalDegree ≤ n) : G.coeff i = 0 := by
      by_contra hn
      exact hi ((show i.degree ≤ G.totalDegree from
        Finset.le_sup (mem_support_iff.mpr hn)).trans hg)
    rw [hz _ (degree_ofCoeffs _), hz _ h]

theorem scaled_eval {R : Type} [CommRing R] {x : Point ℚ} {y : Point R}
    (h : ∀ i, y i * ((x i).den : R) = ((x i).num : R)) {n : ℕ} (F : Plane ℤ)
    (hf : F.totalDegree ≤ n) :
    (weight x n : R) * eval y (map (Int.castRingHom R) F) =
      ((∑ a : Indices n, entry x a * F.coeff a.val : ℤ) : R) := by
  have he := eval_ofCoeffs h (fun a : Indices n => (map (Int.castRingHom R) F).coeff a.val)
  rw [ofCoeffs_coeff _ ((deg_map _ F).trans hf)] at he
  simpa only [Int.cast_sum, Int.cast_mul, coeff_map, Int.coe_castRingHom] using he

theorem map_eval_zero {R : Type} [CommRing R] {x : Point ℚ} {y : Point R}
    (h : ∀ i, y i * ((x i).den : R) = ((x i).num : R)) (hu : ∀ i, IsUnit ((x i).den : R))
    (F : Plane ℤ) (hf : eval x (map (Int.castRingHom ℚ) F) = 0) :
    eval y (map (Int.castRingHom R) F) = 0 := by
  have hq := scaled_eval (x := x) (y := x) (fun i => Rat.mul_den_eq_num (x i)) F le_rfl
  rw [hf, mul_zero] at hq
  have hz : (∑ a : Indices F.totalDegree, entry x a * F.coeff a.val) = 0 := by
    exact_mod_cast hq.symm
  apply (weight_unit F.totalDegree hu).mul_right_inj.mp
  rw [scaled_eval h F le_rfl, hz, Int.cast_zero, mul_zero]

theorem translate_map {R : Type} [CommRing R] (z : Point ℤ) (F : Plane ℤ) :
    map (Int.castRingHom R) (translate z F) =
      translate (fun i => (z i : R)) (map (Int.castRingHom R) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [translate]
  | add P Q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X P i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp [translate]

theorem jet_eval {s p : ℕ} (F : Plane ℤ)
    (h : ∀ a : Indices s, (p : ℤ) ^ s ∣ F.coeff a.val)
    (y : Point (ZMod (p ^ s))) (hy : ∀ i, (p : ZMod (p ^ s)) ∣ y i) :
    eval y (map (Int.castRingHom (ZMod (p ^ s))) F) = 0 := by
  rw [F.as_sum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_monomial, eval_monomial]
  by_cases ha : a.degree ≤ s
  · have he : (F.coeff a : ZMod (p ^ s)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
      exact h ⟨a, ha⟩
    simp [he]
  · have he : (p : ZMod (p ^ s)) ^ s ∣ a.prod fun i k => y i ^ k := by
      refine dvd_trans (pow_dvd_pow _ (le_of_not_ge ha)) ?_
      rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow_of_dvd (hy i) _)
    rw [← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff] at he
    rw [he, mul_zero]

theorem lift_to_power {s p : ℕ} [hp : Fact p.Prime] (hs : 0 < s)
    (x : Point ℚ) (hx : integralAt p x) (z : Point ℤ) (hz : ∀ i, reduce p x i = (z i : ZMod p)) :
    ∃ y : Point (ZMod (p ^ s)), (∀ i, y i * (x i).den = ((x i).num : ZMod (p ^ s))) ∧
      ∀ i, (p : ZMod (p ^ s)) ∣ y i - z i := by
  have hu (i : Fin 2) : IsUnit ((x i).den : ZMod (p ^ s)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hs).mpr (hx i)
  let y : Point (ZMod (p ^ s)) := fun i => (x i).num * ↑(hu i).unit⁻¹
  have hy (i : Fin 2) : y i * (x i).den = ((x i).num : ZMod (p ^ s)) := by
    unfold y
    rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  refine ⟨y, hy, fun i => ?_⟩
  have hd : ((x i).den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp (hx i)
  have he : (p : ℤ) ∣ (x i).num - z i * (x i).den := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      sub_eq_zero]
    exact (div_eq_iff hd).mp (hz i)
  apply (hu i).dvd_mul_right.mp
  rw [sub_mul, hy]
  simpa only [map_sub, map_mul, map_natCast, Int.coe_castRingHom, Int.cast_natCast] using
    map_dvd (Int.castRingHom (ZMod (p ^ s))) he

theorem local_arith {d p : ℕ} (hd : 3 ≤ d) (hp : p.Prime) :
    Fintype.card (Indices (d - 1)) * (d ^ (2 * d) * p ^ pigeonSize d) < p ^ (2 * pigeonSize d) := by
  have hc := card_indices (d - 1)
  rw [show d - 1 + 1 = d by omega, show d - 1 + 2 = d + 1 by omega] at hc
  have hn : Fintype.card (Indices (d - 1)) ≤ d ^ 2 := by nlinarith
  have hs : d ≤ p ^ scale d := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le.trans
    (Nat.pow_le_pow_left hp.two_le _)
  have ht : scale d * (2 + 2 * d) < pigeonSize d := by unfold pigeonSize scale; nlinarith
  have h : Fintype.card (Indices (d - 1)) * d ^ (2 * d) < p ^ pigeonSize d := by
    calc
      _ ≤ d ^ 2 * d ^ (2 * d) := Nat.mul_le_mul_right _ hn
      _ = d ^ (2 + 2 * d) := (pow_add _ _ _).symm
      _ ≤ (p ^ scale d) ^ (2 + 2 * d) := Nat.pow_le_pow_left hs _
      _ < _ := by rw [← pow_mul]; exact Nat.pow_lt_pow_right hp.one_lt ht
  rw [← mul_assoc, two_mul (pigeonSize d), pow_add]
  exact Nat.mul_lt_mul_of_pos_right h (pow_pos hp.pos _)

theorem small_eval {d p : ℕ} [hp : Fact p.Prime] (hd : 3 ≤ d) (x : Point ℚ)
    (hh : ∀ i, RatHeightLE (x i) d) (y : Point (ZMod (p ^ (2 * pigeonSize d))))
    (hy : ∀ i, y i * (x i).den = ((x i).num : ZMod (p ^ (2 * pigeonSize d))))
    (Q : Plane ℤ) (hq : Q.totalDegree ≤ d - 1)
    (hc : ∀ a : Indices (d - 1), |Q.coeff a.val| ≤ (p : ℤ) ^ pigeonSize d)
    (hz : eval y (map (Int.castRingHom _) Q) = 0) : eval x (map (Int.castRingHom ℚ) Q) = 0 := by
  let A := ∑ a : Indices (d - 1), entry x a * Q.coeff a.val
  have hm : (↑(p ^ (2 * pigeonSize d)) : ℤ) ∣ A := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold A
    rw [← scaled_eval hy Q hq, hz, mul_zero]
  have hlt : |A| < (↑(p ^ (2 * pigeonSize d)) : ℤ) := by
    apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
    apply lt_of_le_of_lt (b := ∑ _ : Indices (d - 1), (d : ℤ) ^ (2 * d) * (p : ℤ) ^ pigeonSize d)
    · refine Finset.sum_le_sum fun a _ => ?_
      rw [abs_mul]
      have hb := entry_bound hh a
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hb
      exact mul_le_mul hb (hc a) (abs_nonneg _) (by positivity)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact_mod_cast local_arith hd hp.out
  have h0 : A = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hm (by
    rw [Int.natAbs_natCast, ← Int.ofNat_lt, Int.natCast_natAbs]
    exact hlt)
  unfold A at h0
  apply mul_left_cancel₀ (weight_ne x (d - 1))
  rw [scaled_eval (x := x) (y := x) (fun i => Rat.mul_den_eq_num (x i)) Q hq, h0,
    Int.cast_zero, mul_zero]

end Auxiliary

/-! ## Interpolation modulo a small prime -/

theorem primorial_bound (n : ℕ) (hn : 16 ≤ n) : 2 ^ (2 * n ^ 4) < primorial (n ^ 6) := by
  have hx : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < (n : ℝ) := by linarith
  have hcheb := Chebyshev.theta_ge (n ^ 6)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at hcheb
  push_cast at hcheb
  have hsqrt : Real.sqrt ((n : ℝ) ^ 6) = (n : ℝ) ^ 3 := by
    rw [show (n : ℝ) ^ 6 = ((n : ℝ) ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsqrt, Real.log_pow] at hcheb
  have hlog : Real.log ((n : ℝ) ^ 6 + 1) ≤ 7 * (n : ℝ) := by
    have hle : (n : ℝ) ^ 6 + 1 ≤ (n : ℝ) ^ 7 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hx (pow_nonneg hx0.le 6)]
    apply (Real.log_le_log (by positivity) hle).trans
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hx0]
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by decide)
  have h6 : 256 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := by
    have h2 : (256 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (pow_nonneg hx0.le 4)]
  suffices h : Real.log ((2 : ℝ) ^ (2 * n ^ 4)) < Real.log (primorial (n ^ 6)) by
    exact_mod_cast (Real.log_lt_log_iff (by positivity) (by exact_mod_cast primorial_pos _)).mp h
  rw [Real.log_pow]
  push_cast
  norm_num at hcheb
  have hl : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ha := mul_le_mul_of_nonneg_right hl (show 0 ≤ (n : ℝ) ^ 6 - 2 * (n : ℝ) ^ 4 by linarith)
  have hb := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx0)
    (show 0 ≤ (n : ℝ) ^ 3 by positivity)
  linarith [pow_nonneg hx0.le 3]

theorem det_bound {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    {B : ℕ} (h : ∀ i j, |A i j| ≤ B) :
    A.det.natAbs ≤ Fintype.card ι ^ Fintype.card ι * B ^ Fintype.card ι := by
  let N := Fintype.card ι
  have hb : |A.det| ≤ (N.factorial : ℤ) * (B : ℤ) ^ N := by
    rw [Matrix.det_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Equiv.Perm ι, (B : ℤ) ^ N := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hu : |(↑(Equiv.Perm.sign σ) : ℤ)| = 1 := by
          rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h <;> simp [h]
        rw [Units.smul_def, smul_eq_mul, abs_mul, hu, one_mul, Finset.abs_prod]
        simpa [N] using (Finset.prod_le_prod₀ (s := Finset.univ)
          (f := fun i => |A (σ i) i|) (g := fun _ => (B : ℤ))
          (fun _ _ => abs_nonneg _) fun i _ => h _ i)
      _ = _ := by simp [Fintype.card_perm, N]
  have hle : A.det.natAbs ≤ N.factorial * B ^ N := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, Nat.cast_mul, Nat.cast_pow]
    exact hb
  exact hle.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _))

theorem prime_for_minor {d e : ℕ} (he : e = smallDeg d) (hd : e < d)
    (A : Matrix (Indices e) (Indices e) ℤ) (ha : A.det ≠ 0)
    (hb : ∀ i j, |A i j| ≤ (d : ℤ) ^ (2 * (e + 1))) :
    ∃ p : ℕ, ∃ _hp : Fact p.Prime, p ≤ primeBound d ∧ (A.det : ZMod p) ≠ 0 := by
  let N := Fintype.card (Indices e)
  let n := e + 2
  have hN : N ≤ (e + 1) ^ 2 := by unfold N; nlinarith [card_indices e]
  have hNd : N ≤ d ^ 2 := hN.trans (Nat.pow_le_pow_left hd _)
  have hNn : N ≤ n ^ 2 := hN.trans (Nat.pow_le_pow_left (by unfold n; omega) _)
  have hs : scale d ≤ n := by unfold n; rw [he]; unfold smallDeg; omega
  have hu : d ≤ 2 ^ n := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le.trans
    (Nat.pow_le_pow_right (by decide) hs)
  have hn : 16 ≤ n := by unfold n; rw [he]; unfold smallDeg scale; omega
  have hlt : A.det.natAbs < primorial (primeBound d) := by
    have h₁ := det_bound A (B := d ^ (2 * (e + 1))) fun i j => by exact_mod_cast hb i j
    calc
      _ ≤ N ^ N * (d ^ (2 * (e + 1))) ^ N := h₁
      _ ≤ (d ^ 2) ^ N * (d ^ (2 * (e + 1))) ^ N := by gcongr
      _ = d ^ (2 * n * N) := by rw [← mul_pow, ← pow_add, ← pow_mul]; unfold n; ring_nf
      _ ≤ (2 ^ n) ^ (2 * n * (n ^ 2)) := by gcongr; exact Nat.one_le_pow _ _ (by decide)
      _ = 2 ^ (2 * n ^ 4) := by rw [← pow_mul]; ring_nf
      _ < primorial (primeBound d) := by unfold primeBound; rw [← he]; exact primorial_bound n hn
  by_contra! hc
  apply (not_le.mpr hlt)
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr ha)
  unfold primorial
  apply Finset.prod_primes_dvd
  · exact fun a h => (Finset.mem_filter.mp h).2.prime
  intro p hp
  obtain ⟨hm, hpr⟩ := Finset.mem_filter.mp hp
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (hc p ⟨hpr⟩ (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
  simpa using Int.natAbs_dvd_natAbs.mpr hv

theorem select_rows {I J : Type} [Fintype I] [Finite J] [DecidableEq I]
    (A : Matrix J I ℚ) (h : Function.Injective A.mulVec) :
    ∃ f : I → J, (Matrix.of fun i j => A (f i) j).det ≠ 0 := by
  classical
  let := Fintype.ofFinite J
  have hli := Matrix.mulVec_injective_iff.mp h
  have hr := Matrix.vecMul_surjective_iff_rank_eq_card.mp hli.vecMul_surjective
  rw [Matrix.rank_eq_finrank_span_row] at hr
  obtain ⟨b, hb, hsp, hind⟩ := exists_linearIndependent ℚ (Set.range A.row)
  have := hind.finite_of_isNoetherian
  let := Fintype.ofFinite b
  have he : Fintype.card b = Fintype.card I := by
    have hv := linearIndependent_iff_card_eq_finrank_span.mp hind
    rw [Subtype.range_val] at hv
    exact hv.trans ((congrArg (fun W : Submodule ℚ (I → ℚ) => finrank ℚ W) hsp).trans hr)
  let e := Fintype.equivOfCardEq he.symm
  choose f hf using fun i => (show (e i).val ∈ Set.range A.row from hb (e i).property)
  refine ⟨f, ?_⟩
  have hmat : LinearIndependent ℚ (Matrix.of fun i j => A (f i) j).row := by
    have heq : (Matrix.of fun i j => A (f i) j).row = (Subtype.val : b → I → ℚ) ∘ e :=
      funext fun i => hf i
    rw [heq]
    exact hind.comp e e.injective
  have hu := Matrix.linearIndependent_row_iff_isUnit.mp hmat
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem select_minor {e : ℕ} (S : Finset (Point ℚ))
    (hS : ∀ Q : Plane ℚ, Q.totalDegree ≤ e → (∀ x ∈ S, eval x Q = 0) → Q = 0) :
    ∃ x : Indices e → Point ℚ, (∀ i, x i ∈ S) ∧
      (Matrix.of fun i j : Indices e => entry (x i) j).det ≠ 0 := by
  let A : Matrix S (Indices e) ℚ := Matrix.of fun x a => (entry x.val a : ℚ)
  have hinj : Function.Injective A.mulVec := by
    intro a b hab
    have hz : ofCoeffs (a - b) = 0 := by
      refine hS _ (degree_ofCoeffs _) fun x hx => ?_
      apply mul_left_cancel₀ (weight_ne x e)
      rw [eval_ofCoeffs (x := x) (y := x) (fun i => Rat.mul_den_eq_num (x i)), mul_zero]
      change A.mulVec (a - b) ⟨x, hx⟩ = 0
      rw [Matrix.mulVec_sub, hab, sub_self, Pi.zero_apply]
    funext i
    have hi := coeff_ofCoeffs (a - b) i
    rw [hz] at hi
    exact sub_eq_zero.mp hi.symm
  obtain ⟨f, hf⟩ := select_rows A hinj
  refine ⟨fun i => (f i).val, fun i => (f i).property, fun hn => hf ?_⟩
  have hm := congrArg (Int.castRingHom ℚ) hn
  rw [RingHom.map_det, map_zero] at hm
  exact hm

theorem interpolate_mod {e p : ℕ} [Fact p.Prime] (x : Indices e → Point ℚ)
    (h : ((Matrix.of fun i j : Indices e => entry (x i) j).det : ZMod p) ≠ 0) :
    (∀ i, integralAt p (x i)) ∧ ∀ i, ∃ L : Plane (ZMod p), L.totalDegree ≤ e ∧
      ∀ j, eval (reduce p (x j)) L = if i = j then 1 else 0 := by
  let A : Matrix (Indices e) (Indices e) (ZMod p) := Matrix.of fun i j => (entry (x i) j : ZMod p)
  have ha : A.det ≠ 0 := by
    change (Int.castRingHom (ZMod p)) _ ≠ 0 at h
    rw [RingHom.map_det] at h
    exact h
  have hi (i : Indices e) : integralAt p (x i) := by
    intro k hk
    apply ha
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    have hn : ((x i k).den : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hk
    change (entry (x i) j : ZMod p) = 0
    rw [entry, Int.cast_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast, hn,
      zero_pow (by have := exp_le j k; omega), mul_zero]
  refine ⟨hi, fun i => ?_⟩
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha))
  obtain ⟨c, hc⟩ := hs fun j => (weight (x j) e : ZMod p) * if i = j then 1 else 0
  refine ⟨ofCoeffs c, degree_ofCoeffs c, fun j => ?_⟩
  have hden (k : Fin 2) : ((x j k).den : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (hi j k)
  apply (weight_unit e (x := x j) (fun k => isUnit_iff_ne_zero.mpr (hden k))).mul_right_inj.mp
  rw [eval_ofCoeffs (x := x j) (y := reduce p (x j)) (fun k => div_mul_cancel₀ _ (hden k))]
  exact congrFun hc j

theorem good_reduction {d : ℕ} (he : smallDeg d < d)
    (S : Finset (Point ℚ)) (hh : ∀ x ∈ S, ∀ i, RatHeightLE (x i) d)
    (hS : ∀ Q : Plane ℚ, Q.totalDegree ≤ smallDeg d → (∀ x ∈ S, eval x Q = 0) → Q = 0) :
    ∃ p : ℕ, ∃ _hp : Fact p.Prime, p ≤ primeBound d ∧
      ∃ x : Indices (smallDeg d) → Point ℚ, (∀ i, x i ∈ S ∧ integralAt p (x i)) ∧
        ∀ i, ∃ L : Plane (ZMod p), L.totalDegree ≤ smallDeg d ∧
          ∀ j, eval (reduce p (x j)) L = if i = j then 1 else 0 := by
  obtain ⟨x, hx, hdet⟩ := select_minor S hS
  obtain ⟨p, hp, hpb, hmod⟩ := prime_for_minor rfl he _ hdet
    (fun i j => entry_bound (hh _ (hx i)) j)
  obtain ⟨hi, hl⟩ := interpolate_mod x hmod
  exact ⟨p, hp, hpb, x, fun i => ⟨hx i, hi i⟩, hl⟩

/-! ## Counting rational points -/

theorem auxiliary_on_fibre {d : ℕ} (hd : 3 ≤ d) (p : ℕ) [Fact p.Prime] (z : Point (ZMod p))
    (S : Finset (Point ℚ)) (hh : ∀ x ∈ S, ∀ i, RatHeightLE (x i) d)
    (F : Plane ℤ) (hvan : ∀ x ∈ S, eval x (map (Int.castRingHom ℚ) F) = 0)
    (hord : lowOrder (map (Int.castRingHom (ZMod p)) F) z (cutoff d)) :
    ∃ Q : Plane ℚ, Q ≠ 0 ∧ Q.totalDegree < d ∧ ∀ x ∈ fibre S p z, eval x Q = 0 := by
  classical
  let Z : Point ℤ := fun i => (z i).val
  have hZ (i : Fin 2) : (Z i : ZMod p) = z i := by simp [Z]
  have ho : ord (map (Int.castRingHom (ZMod p)) (translate Z F)) ≤ cutoff d := by
    rw [translate_map, show (fun i => (Z i : ZMod p)) = z from funext hZ]
    obtain ⟨i, hi⟩ := hord
    exact (MvPowerSeries.order_le (f := (translate z (map (Int.castRingHom (ZMod p)) F) :
      MvPowerSeries (Fin 2) (ZMod p))) (d := i.val) hi).trans (Nat.cast_le.mpr i.property)
  obtain ⟨a, b, hn, G, hjet⟩ := pigeon_jet hd p (translate Z F) ho Z
  let Q := boxPoly a - boxPoly b
  have hq : Q.totalDegree ≤ d - 1 :=
    (totalDegree_sub _ _).trans (max_le (degree_ofCoeffs _) (degree_ofCoeffs _))
  have hcoeff (i : Indices (d - 1)) : Q.coeff i.val = ↑(a i).val - (b i).val := by
    simp only [Q, boxPoly, coeff_sub, coeff_ofCoeffs]
  refine ⟨map (Int.castRingHom ℚ) Q, ?_, lt_of_le_of_lt ((deg_map _ _).trans hq) (by omega), ?_⟩
  · intro hz
    have h0 := (map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)))
      (hz.trans (map_zero _).symm)
    apply hn
    funext i
    have h := hcoeff i
    rw [h0] at h
    change (0 : ℤ) = _ at h
    exact Fin.ext (by omega)
  intro x hx
  obtain ⟨hxs, hi, hr⟩ := Finset.mem_filter.mp hx
  have hs : 0 < 2 * pigeonSize d := by unfold pigeonSize scale; positivity
  obtain ⟨y, hy, hv⟩ := lift_to_power hs x hi Z (by intro i; rw [hr, hZ])
  refine small_eval hd x (hh x hxs) y hy Q hq (fun i => ?_) ?_
  · rw [hcoeff, ← Nat.cast_pow, abs_le]
    have := (a i).isLt
    have := (b i).isLt
    omega
  · let R := ZMod (p ^ (2 * pigeonSize d))
    have hf := map_eval_zero hy (fun i => (ZMod.isUnit_natCast_iff_not_dvd_pow
      (Fact.out : p.Prime) hs).mpr (hi i)) F (hvan x hxs)
    have ht := jet_eval (translate Z Q + translate Z F * G) hjet
      (y - (fun i => (Z i : R))) hv
    rw [map_add, map_mul, translate_map, translate_map, map_add, map_mul,
      eval_translate, eval_translate, sub_add_cancel, hf, zero_mul, add_zero] at ht
    exact ht

theorem small_fibre_meets {d : ℕ} (hd : 3 ≤ d) (he : smallDeg d < d)
    {P : Plane ℚ} (hP : Irreducible P) (hPd : P.totalDegree = d)
    (S : Finset (Point ℚ)) (hS : ∀ x ∈ S, eval x P = 0 ∧ ∀ i, RatHeightLE (x i) d)
    (T : Finset (Point ℚ)) (ht : T ⊆ S) (hT : d ^ 2 < T.card) :
    ∃ p : ℕ, ∃ _hp : Fact p.Prime, p ≤ primeBound d ∧ ∃ z : Point (ZMod p),
      (fibre S p z).card ≤ d ^ 2 ∧ ∃ x ∈ T, x ∈ fibre S p z := by
  classical
  have hi : ∀ Q : Plane ℚ, Q.totalDegree ≤ smallDeg d → (∀ x ∈ T, eval x Q = 0) → Q = 0 := by
    intro Q hQ hv
    by_contra hn
    have hl := affine_intersection hP hn (by omega) T fun x hx => ⟨(hS x (ht hx)).1, hv x hx⟩
    rw [hPd] at hl
    exact (not_le.mpr hT) (hl.trans (by rw [sq]; gcongr; omega))
  obtain ⟨p, hp, hpb, x, hx, hL⟩ := good_reduction he T (fun y hy => (hS y (ht hy)).2) hi
  obtain ⟨F, hF, hFp, hvan⟩ := integral_model P hP.ne_zero p
  have hdeg : (map (Int.castRingHom (ZMod p)) F).totalDegree ≤ d := by
    rw [← hPd]
    apply le_trans _ hF
    exact Finset.sup_mono (support_map_subset (Int.castRingHom (ZMod p)) F)
  have hcut : 32 * d ≤ smallDeg d * (cutoff d + 1) := by
    have hdiv := Nat.lt_mul_div_succ d (show 0 < 128 * scale d by unfold scale; positivity)
    unfold smallDeg cutoff
    nlinarith
  obtain ⟨i, hi⟩ := lowOrder_of_interpolation (by unfold smallDeg scale; omega) hcut _ hFp hdeg
    (fun j => reduce p (x j)) hL
  refine ⟨p, hp, hpb, reduce p (x i), ?_, x i, (hx i).1, ?_⟩
  · obtain ⟨Q, hn, hq, hv⟩ := auxiliary_on_fibre hd p _ S (fun y hy => (hS y hy).2) F
      (fun y hy => hvan y (hS y hy).1) hi
    have hl := affine_intersection hP hn (by omega) (fibre S p (reduce p (x i)))
      fun y hy => ⟨(hS y (Finset.mem_filter.mp hy).1).1, hv y hy⟩
    rw [hPd] at hl
    exact hl.trans (by rw [sq]; gcongr)
  · exact Finset.mem_filter.mpr ⟨ht (hx i).1, (hx i).2, rfl⟩

theorem count_by_small_fibres {d : ℕ} (hd : 3 ≤ d) (he : smallDeg d < d)
    {P : Plane ℚ} (hP : Irreducible P) (hPd : P.totalDegree = d) :
    curvePointCount P d ≤ ((primeBound d + 1) ^ 3 + 1) * d ^ 2 := by
  classical
  let S₀ := {x : Point ℚ | eval x P = 0 ∧ ∀ i, RatHeightLE (x i) d}
  have hf : S₀.Finite := by
    refine (Set.Finite.pi' fun _ : Fin 2 => (ratHeightLEFinset d).finite_toSet).subset ?_
    intro x hx i
    exact mem_ratHeightLEFinset (hx.2 i)
  let S := hf.toFinset
  have hS : ∀ x ∈ S, eval x P = 0 ∧ ∀ i, RatHeightLE (x i) d :=
    fun x hx => hf.mem_toFinset.mp hx
  generalize hN : primeBound d = N
  let A (p : ℕ) [Fact p.Prime] (z : Point (ZMod p)) :=
    if (fibre S p z).card ≤ d ^ 2 then fibre S p z else ∅
  let B (p : ℕ) := if hp : Fact p.Prime then Finset.univ.biUnion (A p) else ∅
  let U := (Finset.range (N + 1)).biUnion B
  have hB (p : ℕ) (hp : p ∈ Finset.range (N + 1)) : (B p).card ≤ (N + 1) ^ 2 * d ^ 2 := by
    unfold B
    split
    · refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _ : Point (ZMod p), d ^ 2 := by
          refine Finset.sum_le_sum fun z _ => ?_
          unfold A
          split
          · assumption
          · simp
        _ = p ^ 2 * d ^ 2 := by simp [Point, ZMod.card]
        _ ≤ _ := by gcongr; exact (Finset.mem_range.mp hp).le
    · simp
  have hu : U.card ≤ (N + 1) ^ 3 * d ^ 2 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum hB).trans ?_)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact le_of_eq (by ring)
  have ht : (S \ U).card ≤ d ^ 2 := by
    by_contra! h
    obtain ⟨p, hp, hpb, z, hz, x, hx, hxf⟩ := small_fibre_meets hd he hP hPd S hS
      (S \ U) Finset.sdiff_subset h
    rw [hN] at hpb
    apply (Finset.mem_sdiff.mp hx).2
    unfold U
    rw [Finset.mem_biUnion]
    refine ⟨p, Finset.mem_range.mpr (Nat.lt_succ_of_le hpb), ?_⟩
    rw [show B p = Finset.univ.biUnion (A p) from dite_eq_left hp]
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, by simpa [A, hz] using hxf⟩
  change S₀.ncard ≤ _
  have hc : S₀.ncard = S.card := Set.ncard_eq_toFinset_card _ hf
  rw [hc, add_mul, one_mul]
  have hsub : S ⊆ U ∪ (S \ U) := by
    intro x hx
    rw [Finset.mem_union]
    exact or_iff_not_imp_left.mpr fun hn => Finset.mem_sdiff.mpr ⟨hx, hn⟩
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hu ht))

end

/--
Resolved true: Binyamini, Cluckers and Novikov proved that an integral affine curve of degree `d`
has at most `c d² H^{2/d} (log H)^κ` rational points with coordinates of height at most `H ≥ 2`
(not proved here for general `H`); at `H = d` this is the statement, `O(d² (log d)^κ)`, better
than `d³` and than Heath-Brown's easy `d^{5/2}`. Source:
AIM workshop Rational and integral points on higher dimensional varieties (2002), problem list,
https://aimath.org/WWN/qptsurface2/qptsurface2.pdf, Problem 27 (D. R. Heath-Brown); resolution: G.
Binyamini, R. Cluckers and D. Novikov, Bounds for rational points on algebraic curves, optimal in
the degree, and dimension growth, Int. Math. Res. Not. IMRN 2024 (2024), no. 11, 9256-9265,
arXiv:2302.04209, Theorem 2: for an integral algebraic curve C in A^n_K of degree d > 0 (K a
subfield of C) there are c = c(n) and an absolute κ with #C(Q, H) ≤ c d^2 H^{2/d} (log H)^κ for
every H ≥ 2; here n = 2, K = Q, H = d, https://doi.org/10.1093/imrn/rnae034.
-/
public theorem planeCurvePointsAtHeightDegree_holds : planeCurvePointsAtHeightDegree := by
  refine ⟨10 * 13000 ^ 18, 18, fun d hd P hP hPd => ?_⟩
  let N := smallDeg d + 2
  have hN : 1 ≤ N := by unfold N; omega
  have hc : curvePointCount P d ≤ 10 * N ^ 18 * d ^ 2 := by
    by_cases he : smallDeg d < d
    · apply (count_by_small_fibres hd he hP hPd).trans
      apply Nat.mul_le_mul_right
      change (N ^ 6 + 1) ^ 3 + 1 ≤ _
      have h1 : 1 ≤ N ^ 6 := Nat.one_le_pow _ _ hN
      have h2 : 1 ≤ N ^ 18 := Nat.one_le_pow _ _ hN
      calc
        _ ≤ (2 * N ^ 6) ^ 3 + 1 := by gcongr; omega
        _ ≤ 10 * N ^ 18 := by nlinarith
    · apply (grid_bound P d).trans
      rw [mul_pow]
      have hn : d ^ 2 ≤ N ^ 18 := by
        have hl : d ≤ N := by unfold N; omega
        gcongr; omega
      apply Nat.mul_le_mul_right
      nlinarith
  have hlog : 1 ≤ Real.log d := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith [Real.exp_one_lt_d9]
  have hle : (N : ℝ) ≤ 13000 * Real.log d := by
    have hpow : (2 : ℝ) ^ Nat.log 2 d ≤ d := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : d ≠ 0)
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hl
    unfold N smallDeg scale
    push_cast
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 d)]
  rw [show (18 : ℝ) = ↑(18 : ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ 10 * (N : ℝ) ^ 18 * d ^ 2 := by exact_mod_cast hc
    _ ≤ 10 * (13000 * Real.log d) ^ 18 * d ^ 2 := by gcongr
    _ = (10 * 13000 ^ 18 : ℝ) * d ^ 2 * 1 * Real.log d ^ 18 := by ring
    _ ≤ _ := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      have hE : 1 ≤ (d : ℝ) ^ ((2 : ℝ) / d) := Real.one_le_rpow hd1 (by positivity)
      gcongr

end MathlibExt.NumberTheory.CurvePointsHeightDegreeAIMAlgebraicNumberTheoryProblem112Wanted
