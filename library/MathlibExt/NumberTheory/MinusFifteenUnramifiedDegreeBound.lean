/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.ClassNumber
import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic

/-!
# A degree obstruction for unramified extensions of the minus-fifteen field

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 4.
-/

open Ideal IntermediateField Algebra Polynomial Module NumberField.InfinitePlace
open scoped NumberField IntermediateField nonZeroDivisors
namespace NumberField
private lemma binomialLower (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    1 + (m : ℝ) * x + (m : ℝ) * (m - 1) / 2 * x ^ 2 ≤ (1 + x) ^ m := by
  induction m with
  | zero => simp
  | succ m
    ih =>
    have term : 0 ≤ (m : ℝ) * (m - 1) := by
      cases m with
      | zero => simp
      | succ m => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have H := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + x by linarith)
    rw [pow_succ (1 + x) m]; push_cast; nlinarith [mul_nonneg term (pow_nonneg hx 3)]

private lemma ratio (m : ℕ) (hm : 2 ≤ m) :
    (5 : ℝ) * (2 * (m : ℝ)) ^ (2 * m) ≤ (2 * (m : ℝ) + 2) ^ (2 * m) := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have pos : (0 : ℝ) < m := by linarith
  let r := 1 + (m : ℝ)⁻¹
  have key : (9 : ℝ) / 4 ≤ r ^ m := by
    apply le_trans _ (binomialLower _ (inv_nonneg.mpr pos.le) m)
    field_simp; nlinarith
  have gain : (5 : ℝ) ≤ r ^ (2 * m) := by
    rw [Nat.mul_comm, pow_mul]
    nlinarith [sq_nonneg (r ^ m - 9 / 4)]
  have H :=
    mul_le_mul_of_nonneg_right gain
      (pow_nonneg (show (0 : ℝ) ≤ 2 * m by positivity) (2 * m))
  rw [← mul_pow, show r * (2 * (m : ℝ)) = 2 * m + 2 by
  dsimp [r]; field_simp] at H
  exact H

private lemma factorialBound (m : ℕ) (hm : 6 ≤ m) :
    ((2 * m).factorial : ℝ) * 5 ^ m < (2 * (m : ℝ)) ^ (2 * m) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    have h := ratio m (by omega)
    have pm : 0 < (2 * (m : ℝ) + 1) * (2 * m + 2) * 5 := by positivity
    have mul := mul_lt_mul_of_pos_right ih pm
    have top := mul_le_mul_of_nonneg_right h (sq_nonneg (2 * (m : ℝ) + 2))
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.factorial_succ, Nat.factorial_succ,
      pow_succ (5 : ℝ), pow_add]
    push_cast
    calc
      _ < (2 * (m : ℝ)) ^ (2 * m) * ((2 * m + 1) * (2 * m + 2) * 5) := by
        convert mul using 1; ring
      _ ≤ 5 * (2 * (m : ℝ)) ^ (2 * m) * (2 * m + 2) ^ 2 := by
        nlinarith [mul_nonneg (pow_nonneg (show (0 : ℝ) ≤ 2 * m by positivity) (2 * m))
            (show 0 ≤ 2 * (m : ℝ) + 2 by positivity)]
      _ ≤ _ := by convert top using 1; ring

private lemma complexNeg {F : Type*} [Field F] (t : F) (h : t ^ 2 = -15) :
    IsTotallyComplex F := by
  constructor; intro v; apply InfinitePlace.not_isReal_iff_isComplex.mp; intro hr
  let e := (InfinitePlace.isReal_iff.mp hr).embedding
  have eq := congrArg e h; rw [map_pow, map_neg, map_ofNat] at eq
  nlinarith [sq_nonneg (e t)]

private lemma degreeLimit {F E : Type*} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsScalarTower ℚ F E] (rank : finrank ℚ F = 2) (t : F)
    (ht : t ^ 2 = -15)
    (hu : ∀ (P : Ideal (𝓞 E)) [P.IsPrime], P.IsMaximal → Algebra.IsUnramifiedAt (𝓞 F) P) :
    (discr E).natAbs = 15 ^ (finrank F E) ∧ finrank F E ≤ 5 := by
  classical
  have td : discr F = -15 := by
    have h :=
      discr_eq_of_sq_eq rank (m := -15) (by simpa using ht)
        (Int.squarefree_natAbs.mp (by decide +kernel)) (by decide)
    norm_num at h; exact h
  let _minusFifteenFractionAlgebra := FractionRing.liftAlgebra (𝓞 F) (FractionRing (𝓞 E))
  have diff : differentIdeal (𝓞 F) (𝓞 E) = ⊤ := by
    by_contra h; obtain ⟨P, hP, le⟩ := Ideal.exists_le_maximal _ h
    let _minusFifteenPrime : P.IsPrime := hP.isPrime
    exact (not_dvd_differentIdeal_iff.mpr (hu P hP)) (Ideal.dvd_iff_le.mpr le)
  have de := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) E (𝓞 E)
  rw [diff, td] at de; norm_num at de
  refine ⟨de, ?_⟩
  let _minusFifteenBaseComplex := complexNeg t ht
  let _minusFifteenExtComplex := isTotallyComplex_of_algebra F E
  let m := finrank F E
  have dim : finrank ℚ E = 2 * m := by rw [← finrank_mul_finrank ℚ F E, rank]
  obtain ⟨I, _, bd⟩ := exists_ideal_in_class_of_norm_le (1 : ClassGroup (𝓞 E))
  have g : m = nrComplexPlaces E := by
    have e := IsTotallyComplex.finrank (K := E)
    rw [dim] at e; omega
  have absD : |(discr E : ℝ)| = (15 : ℝ) ^ m := by
    calc
      _ = ((discr E).natAbs : ℝ) := by simp only [Nat.cast_natAbs, Int.cast_abs]
      _ = _ := by rw [de]; push_cast; rfl
  have sq : Real.sqrt |(discr E : ℝ)| = (Real.sqrt 15) ^ m := by
    rw [absD]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [← pow_mul, Nat.mul_comm m 2, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [← g, dim, sq] at bd
  have norm1 : (1 : ℝ) ≤ (Ideal.absNorm (I : Ideal (𝓞 E)) : ℝ) := by
    exact_mod_cast (absNorm_pos_of_nonZeroDivisors I)
  have le := norm1.trans bd
  rw [show
      (4 / Real.pi) ^ m *
          ((((2 * m).factorial : ℝ) / (↑(2 * m : ℕ) : ℝ) ^ (2 * m)) *
            (Real.sqrt 15) ^ m) =
        ((2 * m).factorial : ℝ) * (4 / Real.pi * Real.sqrt 15) ^ m /
          (↑(2 * m : ℕ) : ℝ) ^ (2 * m)
      by rw [mul_pow]; ring] at le
  by_contra! large
  have dpos : (0 : ℝ) < ↑(2 * m : ℕ) := by
    exact_mod_cast (show 0 < 2 * m by dsimp [m]; omega)
  have bound := (le_div_iff₀ (pow_pos dpos (2 * m))).mp le
  have lt : 4 / Real.pi * Real.sqrt 15 ≤ 5 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    have s : Real.sqrt 15 < 31 / 8 :=
      (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith [Real.pi_gt_d2]
  have h' :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lt m)
      (Nat.cast_nonneg (α := ℝ) (2 * m).factorial)
  have bad := factorialBound m (by dsimp [m]; omega); push_cast at bound; linarith

private lemma sqrt_degree {L : Type*} [Field L] [NumberField L] {x : L} {m : ℤ}
    (hx : x ^ 2 = m) (hm : ¬IsSquare (m : ℚ)) : finrank ℚ ℚ⟮x⟯ = 2 := by
  let f : ℚ[X] := X ^ 2 - C (m : ℚ)
  have irr : Irreducible f :=
    (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr
      (by intro b h; exact hm ⟨b, by simpa [pow_two] using h.symm⟩)
  have mon : f.Monic := monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
  have root : aeval x f = 0 := by simp [f, hx]
  rw [adjoin.finrank ⟨f, mon, root⟩, ← minpoly.eq_of_irreducible_of_monic irr root mon]
  exact natDegree_X_pow_sub_C _

private theorem baseGauss {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    (hD : discr K < 0) : classNumber K = MetaMathlibExt.gaussClassNumber (discr K) := by
  obtain ⟨δ, hδ⟩ := exists_sq_eq_discr hK
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let s : ℂ := Complex.I * (Real.sqrt |(discr K : ℝ)| : ℂ)
  have hs : s ^ 2 = (discr K : ℂ) := by
    have hr : (Real.sqrt |(discr K : ℝ)|) ^ 2 = -(discr K : ℝ) := by
      rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg (by exact_mod_cast hD)]
    simp only [s, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hr, Complex.ofReal_neg,
      Complex.ofReal_intCast, neg_mul, one_mul, neg_neg]
  have hσ : σ δ ^ 2 = s ^ 2 := by rw [hs, ← map_pow, hδ, map_intCast]
  obtain ⟨γ, hγ, hpos⟩ : ∃ γ : K, γ ^ 2 = discr K ∧ σ γ = s := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hσ with h | h
    · exact ⟨δ, hδ, h⟩
    · exact ⟨-δ, by simpa using hδ, by simp [h]⟩
  rw [classNumber, ← Nat.card_eq_fintype_card]
  exact
    natCard_classGroup_integralClosure_eq_gaussClassNumber hD σ hγ hpos
      (mem_integralClosure_iff_of_sq_eq_discr hK hγ)

private lemma quarticClass {H : Type*} [Field H] [NumberField H] (rank : finrank ℚ H = 4)
    (disc : (discr H).natAbs = 225) (s : H) (hs : s ^ 2 = 5) (neg : IsTotallyComplex H) :
    classNumber H = 1 := by
  classical
  let w : H := (1 + s) / 2
  have eq : w ^ 2 - w - 1 = 0 := by dsimp [w]; linear_combination (1 / 4 : H) * hs
  have int : IsIntegral ℤ w := ⟨(X ^ 2 - X - 1 : ℤ[X]), by monicity!, by simpa using eq⟩
  let z : 𝓞 H := ⟨w, int⟩
  have rz : z ^ 2 - z - 1 = 0 :=
    RingOfIntegers.ext (by change w ^ 2 - w - 1 = 0; exact eq)
  have impossible (J : Ideal (𝓞 H)) (hj : J.absNorm = 2) : False := by
    have card : Nat.card ((𝓞 H) ⧸ J) = 2 := J.absNorm_eq_natCard.symm.trans hj
    let _minusFifteenResidueFinite :=
      Nat.finite_of_card_ne_zero (card ▸ (by decide : (2 : ℕ) ≠ 0))
    let _minusFifteenResidueFintype := Fintype.ofFinite ((𝓞 H) ⧸ J)
    let e :=
      ZMod.ringEquivOfPrime ((𝓞 H) ⧸ J) Nat.prime_two
        ((Nat.card_eq_fintype_card).symm.trans card)
    let f := e.symm.toRingHom.comp (Ideal.Quotient.mk J)
    have h := congrArg f rz; rw [map_sub, map_sub, map_pow, map_one, map_zero] at h
    exact (by decide +kernel : ∀ a : ZMod 2, a ^ 2 - a - 1 ≠ 0) _ h
  have cm : nrComplexPlaces H = 2 := by
    have h := IsTotallyComplex.finrank (K := H)
    rw [rank] at h; omega
  have ab : |(discr H : ℝ)| = 225 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, disc]; norm_num
  rw [classNumber_eq_one_iff]
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le; intro I bound
  rw [rank, cm, ab] at bound; norm_num [Nat.factorial] at bound
  have small : (4 / Real.pi) ^ 2 * ((24 : ℝ) / 4 ^ 4 * 15) < 3 := by
    field_simp
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  have lim : (I : Ideal (𝓞 H)).absNorm < 3 := by
    exact_mod_cast
      (show (Ideal.absNorm (I : Ideal (𝓞 H)) : ℝ) < 3 from
        lt_of_le_of_lt bound (by convert small using 1; norm_num))
  have pos : 0 < I.val.absNorm := absNorm_pos_of_nonZeroDivisors I
  change I.val.absNorm < 3 at lim
  have i2 : I.val.absNorm ≠ 2 := impossible I.val
  have i1 : I.val.absNorm = 1 := by omega
  rw [absNorm_eq_one_iff.mp i1]; infer_instance

private lemma firstStep (L : Type*) [Field L] [NumberField L] (i s : L) (hi : i ^ 2 = -3)
    (hs : s ^ 2 = 5) (gen : ℚ⟮i⟯ ⊔ ℚ⟮s⟯ = ⊤) :
    let F := ℚ⟮i * s⟯
    discr F = -15 ∧
      finrank F L = 2 ∧
        (discr L).natAbs = 225 ∧
          differentIdeal (𝓞 F) (𝓞 L) = ⊤ ∧ classNumber F = 2 ∧ classNumber L = 1 := by
  classical
  intro F; let A := ℚ⟮i⟯; let B := ℚ⟮s⟯
  have ht : (i * s) ^ 2 = -15 := by rw [mul_pow, hi, hs]; norm_num
  have ra : finrank ℚ A = 2 := sqrt_degree (m := -3) (by simpa using hi) (by norm_num)
  have rb : finrank ℚ B = 2 := sqrt_degree (m := 5) (by simpa using hs) (by norm_num)
  have rf : finrank ℚ F = 2 := sqrt_degree (m := -15) (by simpa using ht) (by norm_num)
  have da : discr A = -3 := by
    have e :=
      discr_eq_of_sq_eq (K := A) ra (θ := AdjoinSimple.gen ℚ i) (m := -3)
        (Subtype.ext (by change i ^ 2 = ((-3 : ℤ) : L); exact_mod_cast hi))
        (Int.squarefree_natAbs.mp (by decide +kernel)) (by decide)
    norm_num at e; exact e
  have db : discr B = 5 := by
    have e :=
      discr_eq_of_sq_eq (K := B) rb (θ := AdjoinSimple.gen ℚ s) (m := 5)
        (Subtype.ext (by change s ^ 2 = ((5 : ℤ) : L); exact_mod_cast hs))
        (Int.squarefree_natAbs.mp (by decide +kernel)) (by decide)
    norm_num at e; exact e
  have df : discr F = -15 := by
    have e :=
      discr_eq_of_sq_eq (K := F) rf (θ := AdjoinSimple.gen ℚ (i * s)) (m := -15)
        (Subtype.ext (by change (i * s) ^ 2 = ((-15 : ℤ) : L); exact_mod_cast ht))
        (Int.squarefree_natAbs.mp (by decide +kernel)) (by decide)
    norm_num at e; exact e
  let _minusFifteenQuadraticLeft : IsQuadraticExtension ℚ A := ⟨ra⟩
  have cop : IsCoprime (discr A) (discr B) := by rw [da, db]; exact ⟨-2, -1, by decide⟩
  have dis := linearDisjoint_of_isGalois_isCoprime_discr L A B cop
  have dl :=
    natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow L A B dis gen
      (isCoprime_differentIdeal_of_isCoprime_discr L cop)
  rw [da, db, ra, rb] at dl; norm_num at dl
  have rd := dis.finrank_sup; rw [gen, finrank_top', ra, rb] at rd
  have dim : finrank ℚ L = 4 := rd
  have mul := finrank_mul_finrank ℚ F L; rw [dim, rf] at mul
  have d2 : finrank F L = 2 := by omega
  have tow := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  rw [dl, df, d2] at tow
  change 225 = Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) * 225 at tow
  have one : differentIdeal (𝓞 F) (𝓞 L) = ⊤ := Ideal.absNorm_eq_one_iff.mp (by omega)
  have hc : classNumber F = 2 := by rw [baseGauss rf (by omega), df]; decide +kernel
  exact ⟨df, d2, dl, one, hc, quarticClass dim dl s hs (complexNeg (i * s) ht)⟩

/-- **The degree of an unramified extension of the minus-fifteen field is at most five.**
For a finite extension unramified at every finite prime, the absolute value of the discriminant over
the rationals is fifteen to the relative degree. The Minkowski bound rules out every relative degree
from six onwards; the extension need not be Galois. The compositum of the square-root-of-minus-three
and square-root-of-five fields is an unramified quadratic step of absolute discriminant 225. The
class numbers of the base and of that compositum are two and one, respectively.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Theorem 4.3, p. 70, Theorem 4.9 and Remark 4.12, pp. 72–73. The degree obstruction
and the arithmetic of this specialization are derived here. -/
public theorem minus_fifteen_unramified_degree_bound_and_first_tower_step :
    (∀ (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
        [IsScalarTower ℚ F E],
        finrank ℚ F = 2 →
          ∀ t : F,
            t ^ 2 = -15 →
              (∀ (P : Ideal (𝓞 E)) [P.IsPrime],
                  P.IsMaximal → Algebra.IsUnramifiedAt (𝓞 F) P) →
                (discr E).natAbs = 15 ^ (finrank F E) ∧ finrank F E ≤ 5) ∧
      (∀ (L : Type*) [Field L] [NumberField L] (i s : L),
        i ^ 2 = -3 →
          s ^ 2 = 5 →
            ℚ⟮i⟯ ⊔ ℚ⟮s⟯ = ⊤ →
              let F := ℚ⟮i * s⟯
              discr F = -15 ∧
                finrank F L = 2 ∧
                  (discr L).natAbs = 225 ∧
                    differentIdeal (𝓞 F) (𝓞 L) = ⊤ ∧
                      classNumber F = 2 ∧ classNumber L = 1) := by
  constructor
  · intro F E _ _ _ _ _ _ rank t ht hu; exact degreeLimit rank t ht hu
  · intro L _ _ i s hi hs gen; exact firstStep L i s hi hs gen


end NumberField
