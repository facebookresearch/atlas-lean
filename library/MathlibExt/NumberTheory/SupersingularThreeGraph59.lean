/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.SupersingularJSet
public import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangePoint
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.QuadraticAlgebra.AlgHom
public import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.Tactic
namespace MetaMathlibExt
namespace ThreeGraph59
open WeierstrassCurve Affine Polynomial
private instance prime59 : Fact (Nat.Prime 59) := ⟨by decide⟩
private abbrev F := ZMod 59
private abbrev L := QuadraticAlgebra F (-1) 0
private instance noRoot : Fact (∀ r : F, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide⟩
private instance finL : Fintype L := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (-1 : F) 0).symm
private abbrev K := AlgebraicClosure F
private def js : Fin 6 → F := ![0, 15, 17, 28, 47, 48]
private def adj : Fin 6 → Fin 6 → ℕ := ![![1, 0, 0, 0, 0, 3], ![0, 1, 1, 2, 0, 0], ![0, 2,
    0, 0, 2, 0],
  ![0, 2, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 2], ![1, 0, 0, 1, 2, 0]]
private def W {R : Type*} [Field R] (a b : R) : WeierstrassCurve R := ⟨0, 0, 0, a, b⟩
private def A (j : L) : L := if j = 0 then 0 else if j = 1728 then 1 else 3 * (j / (1728 - j))
private def B (j : L) : L := if j = 0 then 1 else if j = 1728 then 0 else 2 * (j / (1728 - j))
private def recurrence {R : Type*} [Add R] [Sub R] [Mul R] [Pow R ℕ]
    (k : ℕ → R) (a b x : R) : R :=
  let h2 := (k 4 * (x ^ 3 + a * x + b)) ^ 2
  let r1 : R := k 1
  let r2 : R := k 1
  let r3 := k 3 * x ^ 4 + k 6 * a * x ^ 2 + k 12 * b * x - a ^ 2
  let r4 := k 2 * x ^ 6 + k 10 * a * x ^ 4 + k 40 * b * x ^ 3 - k 10 * a ^ 2 * x ^ 2 -
      k 8 * a * b * x - k 2 * a ^ 3 - k 16 * b ^ 2
  let r5 := r4 * r2 ^ 3 * h2 - r1 * r3 ^ 3
  let r6 := r2 ^ 2 * r3 * r5 - r1 * r3 * r4 ^ 2
  let r7 := r5 * r3 ^ 3 - r2 * r4 ^ 3 * h2
  let r8 := r3 ^ 2 * r4 * r6 - r2 * r4 * r5 ^ 2
  let r9 := r6 * r4 ^ 3 * h2 - r3 * r5 ^ 3
  let r10 := r4 ^ 2 * r5 * r7 - r3 * r5 * r6 ^ 2
  let r12 := r5 ^ 2 * r6 * r8 - r4 * r6 * r7 ^ 2
  let r13 := r8 * r6 ^ 3 * h2 - r5 * r7 ^ 3
  let r14 := r6 ^ 2 * r7 * r9 - r5 * r7 * r8 ^ 2
  let r15 := r9 * r7 ^ 3 - r6 * r8 ^ 3 * h2
  let r16 := r7 ^ 2 * r8 * r10 - r6 * r8 * r9 ^ 2
  let r17 := r10 * r8 ^ 3 * h2 - r7 * r9 ^ 3
  let r28 := r13 ^ 2 * r14 * r16 - r12 * r14 * r15 ^ 2
  let r29 := r16 * r14 ^ 3 * h2 - r13 * r15 ^ 3
  let r30 := r14 ^ 2 * r15 * r17 - r13 * r15 * r16 ^ 2
  let r31 := r17 * r15 ^ 3 - r14 * r16 ^ 3 * h2
  let r59 := r31 * r29 ^ 3 - r28 * r30 ^ 3 * h2
  r59
private abbrev calc59 {R : Type*} [CommRing R] (a b x : R) : R :=
  recurrence Nat.cast a b x

-- Arithmetic uses base - 59 natural digits. The kernel only reduces small natural products and
-- remainders; the comparison lemmas interpret them in the quadratic field.
private structure Digit where
  val : ℕ
deriving DecidableEq
private def pk (u v : ℕ) : Digit := ⟨u % 59 + 59 * (v % 59)⟩
private def reD (a : Digit) := a.val % 59
private def imD (a : Digit) := a.val / 59 % 59
private instance addD : Add Digit := ⟨fun a b => pk (reD a + reD b) (imD a + imD b)⟩
private instance subD : Sub Digit := ⟨fun a b => pk (reD a + (59 - reD b)) (imD a + (59 - imD b))⟩
private instance mulD : Mul Digit := ⟨fun a b =>
  pk (reD a * reD b + imD a * (59 - imD b)) (reD a * imD b + imD a * reD b)⟩
private def natD (k : ℕ) : Digit := pk k 0
private def powD (a : Digit) : ℕ → Digit
  | 0 => natD 1
  | n + 1 => powD a n * a
private instance powInst : Pow Digit ℕ := ⟨powD⟩
private def pack (z : L) : Digit := pk z.re.val z.im.val
private def unpack (a : Digit) : L := ⟨(reD a : ℕ), (imD a : ℕ)⟩
private lemma dp (u v : ℕ) : unpack (pk u v) = ⟨(u : ℕ), (v : ℕ)⟩ := by
  apply QuadraticAlgebra.ext <;> simp [unpack, reD, imD, pk, Nat.add_mul_div_left,
      Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 59)), ZMod.natCast_mod]
private lemma up (z : L) : unpack (pack z) = z := by rw [pack, dp]; simp
private lemma pd (u v : ℕ) : pack (unpack (pk u v)) = pk u v := by
  rw [dp]; dsimp [pack]; simp only [ZMod.val_natCast, pk, Nat.mod_mod]
private lemma dec_add (x y : Digit) : unpack (x + y) = unpack x + unpack y := by
  change unpack (pk _ _) = _; rw [dp]; apply QuadraticAlgebra.ext <;> simp [unpack]
private lemma dec_sub (x y : Digit) : unpack (x - y) = unpack x - unpack y := by
  have h (n : ℕ) : n % 59 ≤ 59 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
  change unpack (pk _ _) = _; rw [dp]; apply QuadraticAlgebra.ext
  all_goals simp [unpack, Nat.cast_sub (h _), reD, imD, show (59 : F) = 0 by decide]; ring
private lemma dec_mul (x y : Digit) : unpack (x * y) = unpack x * unpack y := by
  have h (n : ℕ) : n % 59 ≤ 59 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
  change unpack (pk _ _) = _; rw [dp]; apply QuadraticAlgebra.ext
  all_goals simp [unpack, Nat.cast_sub (h _), reD, imD, show (59 : F) = 0 by decide]
private lemma dec_nat (k : ℕ) : unpack (natD k) = (k : L) := by rw [natD, dp]; ext <;> simp
private lemma dec_pow (x : Digit) (n : ℕ) : unpack (x ^ n) = (unpack x) ^ n := by
  change unpack (powD x n) = _; induction n with
  | zero => simp [powD, dec_nat]
  | succ n h => rw [powD, dec_mul, h, pow_succ]
private def fast (a b x : L) : Digit := recurrence natD (pack a) (pack b) (pack x)
private lemma dec_fast (a b x : L) : unpack (fast a b x) = calc59 a b x := by
  simp only [fast, calc59, recurrence, dec_add, dec_mul, dec_pow, dec_nat, dec_sub, up]
private lemma norm_fast (a b x : L) : pack (unpack (fast a b x)) = fast a b x := by
  change pack (unpack (pk _ _)) = pk _ _; exact pd ..
private lemma fastEq (a b x y : L) : fast a b x = fast a b y ↔ calc59 a b x = calc59 a b y := by
  rw [←dec_fast, ←dec_fast]; constructor
  · exact congrArg unpack
  · intro h; simpa only [norm_fast] using congrArg pack h
private lemma eval59 {R : Type*} [Field R] (a b x : R) :
    ((W a b).preΨ' 59).eval x = calc59 a b x := by
  let V := W a b
  have e1 := congrArg (Polynomial.eval x) V.preΨ'_one
  have e2 := congrArg (Polynomial.eval x) V.preΨ'_two
  have e3 : (V.preΨ' 3).eval x = 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2 := by
    simp [V, W, preΨ'_three, Ψ₃, b₂, b₄, b₆, b₈]; ring
  have e4 : (V.preΨ' 4).eval x = 2 * x ^ 6 + 10 * a * x ^ 4 + 40 * b * x ^ 3 - 10 * a ^ 2 *
      x ^ 2 - 8 * a * b * x - 2 * a ^ 3 - 16 * b ^ 2 := by
    simp [V, W, preΨ'_four, preΨ₄, b₂, b₄, b₆, b₈]; ring
  have sq : V.Ψ₂Sq.eval x = 4 * (x ^ 3 + a * x + b) := by simp [V, W, Ψ₂Sq, b₂, b₄, b₆]; ring
  have e5 := congrArg (Polynomial.eval x) (V.preΨ'_odd 0)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e5
  have e6 := congrArg (Polynomial.eval x) (V.preΨ'_even 0)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e6
  have e7 := congrArg (Polynomial.eval x) (V.preΨ'_odd 1)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e7
  have e8 := congrArg (Polynomial.eval x) (V.preΨ'_even 1)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e8
  have e9 := congrArg (Polynomial.eval x) (V.preΨ'_odd 2)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e9
  have e10 := congrArg (Polynomial.eval x) (V.preΨ'_even 2)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e10
  have e12 := congrArg (Polynomial.eval x) (V.preΨ'_even 3)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e12
  have e13 := congrArg (Polynomial.eval x) (V.preΨ'_odd 4)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e13
  have e14 := congrArg (Polynomial.eval x) (V.preΨ'_even 4)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e14
  have e15 := congrArg (Polynomial.eval x) (V.preΨ'_odd 5)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e15
  have e16 := congrArg (Polynomial.eval x) (V.preΨ'_even 5)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e16
  have e17 := congrArg (Polynomial.eval x) (V.preΨ'_odd 6)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e17
  have e28 := congrArg (Polynomial.eval x) (V.preΨ'_even 11)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e28
  have e29 := congrArg (Polynomial.eval x) (V.preΨ'_odd 12)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e29
  have e30 := congrArg (Polynomial.eval x) (V.preΨ'_even 12)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e30
  have e31 := congrArg (Polynomial.eval x) (V.preΨ'_odd 13)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e31
  have e59 := congrArg (Polynomial.eval x) (V.preΨ'_odd 27)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, eval_sub, eval_mul, eval_pow, reduceIte,
      even_iff_two_dvd, Nat.reduceDvd, ite_true, ite_false, eval_one, mul_one] at e59
  change (V.preΨ' 59).eval x = _
  simp only [e59, e31, e30, e29, e28, e17, e16, e15, e14, e13, e12, e10, e9, e8, e7, e6,
      e5, e4, e3, e2, e1, sq, eval_one, calc59, recurrence, Nat.cast_ofNat, Nat.cast_one]
private lemma coeffMap {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (a b x : R) :
    g (calc59 a b x) = calc59 (g a) (g b) (g x) := by
      simp only [calc59, recurrence, map_pow, map_mul, map_add, map_sub, map_natCast]
private def special (j : L) := ∃ i, algebraMap F L (js i) = j
private instance dspecial (j : L) : Decidable (special j) := by unfold special; infer_instance
private def witness (j : L) := ([1, 2, 3, 4, 5, 6, 7] : List L).any
  (fun x => fast (A j) (B j) x ≠ fast (A j) (B j) 0)
private noncomputable def emb : L →ₐ[F] K := IsAlgClosed.lift
private lemma sizeL : Fintype.card L = 3481 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-1 : F) 0)]; simp
set_option maxRecDepth 12000 in
-- The splitting polynomial uses the full field cardinality as exponent.
private lemma liftImage {v : K} (hv : v ^ 3481 = v) : ∃ a : L, emb a = v := by
  classical
  let Q : K[X] := X ^ 3481 - X
  have q : Q ≠ 0 := X_pow_sub_X_ne_zero (by decide)
  have eq : (Finset.univ.image emb) = Q.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · rintro x hx; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      apply Multiset.mem_toFinset.mpr; apply (mem_roots q).mpr
      change Q.eval (emb a) = 0
      simp only [Q, eval_sub, eval_pow, eval_X, ←map_pow, ←sizeL, FiniteField.pow_card, sub_self]
    · rw [Finset.card_image_of_injective _ (show Function.Injective (fun a : L => emb a)
        from emb.injective), Finset.card_univ, sizeL]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' Q).trans_eq
          (natDegree_X_pow_sub_X (by decide)))
  have h : v ∈ Q.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots q).mpr (by simp
      [Q, IsRoot.def, hv]))
  rw [←eq] at h; exact (Finset.mem_image.mp h).imp fun _ a => a.2
private abbrev model (j : L) := W (A j) (B j)
private noncomputable abbrev geom (j : L) := (model j).map emb.toRingHom
-- The two exceptional invariants have nonsingular models by direct calculation. For the
-- remaining invariants use the discriminant of the short equation, not a field-wide search.
private lemma baseModel (j : L) : (model j).Δ ≠ 0 ∧ (model j).Δ⁻¹ * (model j).c₄ ^ 3 = j := by
  by_cases h0 : j = 0
  · subst j; decide +kernel
  by_cases h1 : j = 1728
  · subst j; decide +kernel
  let t := j / (1728 - j)
  have hden : 1728 - j ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have k : 1728 + (0 : L) ≠ 0 := by decide +kernel
  have h : t * (1728 - j) = j := div_mul_cancel₀ _ hden
  have e : t + 1 ≠ 0 := by
    intro he; have eq := eq_neg_of_add_eq_zero_left he; rw [eq] at h
    apply k; linear_combination -h
  have tt : t ≠ 0 := div_ne_zero h0 hden
  have D : (model j).Δ= -1728 * t ^ 2 * (t + 1) := by
    simp [model, W, A, B, h0, h1, Δ, b₂, b₄, b₆, b₈, t]; ring
  have C : (model j).c₄ = -144 * t := by simp [model, W, A, B, h0, h1, c₄, b₂, b₄, t]; ring
  have dn : -1728 * t ^ 2 * (t + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by simpa using k)) (pow_ne_zero _ tt)) e
  rw [D, C]; refine ⟨dn,?_⟩
  apply (mul_left_cancel₀ dn); rw [←mul_assoc, mul_inv_cancel₀ dn, one_mul]
  have k59 : (144 : L) ^ 3 = 1728 ^ 2 := by decide +kernel
  linear_combination -1728 * t ^ 2 * h - t ^ 3 * k59
private instance ellGeom (j : L) : (geom j).IsElliptic := by
  have e : (model j).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (baseModel j).1⟩
  infer_instance
private lemma jGeom (j : L) : (geom j).j = emb j := by
  let e : (model j).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (baseModel j).1⟩
  rw [WeierstrassCurve.map_j, WeierstrassCurve.j_eq, (baseModel j).2]; rfl
-- A polynomial of degree at most 1740 is determined on any 1741 distinct arguments.
-- Thirty complete rows already contain 1770, so the other rows need no constancy check.
private def sample (i : Fin 30 × F) : L := ⟨(i.1.val : F), i.2⟩
private lemma smallVal (i : Fin 30) : ((i.val : F)).val = i.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]; omega
private lemma sampleInj : Function.Injective sample := by
  intro i j eq; apply Prod.ext
  · apply Fin.ext; simpa only [sample, smallVal] using congrArg (fun z : L => z.re.val) eq
  · exact congrArg QuadraticAlgebra.im eq
private lemma eqConst (j : L)
    (h : ∀ x : L, x.re.val < 30 → calc59 (A j) (B j) x = calc59 (A j) (B j) 0) :
    (model j).preΨ' 59 = C (calc59 (A j) (B j) 0) := by
  classical
  let P := (model j).preΨ' 59 - C (calc59 (A j) (B j) 0)
  have low : ((model j).preΨ' 59).natDegree ≤ 1740 := by
    convert (model j).natDegree_preΨ'_le 59 using 1; decide
  apply sub_eq_zero.mp
  by_contra hn
  have sub : Finset.univ.image sample ⊆ P.roots.toFinset := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    apply Multiset.mem_toFinset.mpr; apply (mem_roots hn).mpr
    change P.eval (sample i) = 0
    have hr : (sample i).re.val < 30 := (smallVal i.1).trans_lt i.1.isLt
    unfold P; rw [eval_sub, eval_C, eval59, h _ hr, sub_self]
  have card := (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (card_roots' P))
  rw [Finset.card_image_of_injective _ sampleInj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, ZMod.card] at card
  have bound := natDegree_sub_le ((model j).preΨ' 59) (C (calc59 (A j) (B j) 0))
  simp only [natDegree_C, max_eq_left (Nat.zero_le _)] at bound
  change P.natDegree ≤ _ at bound; omega
open scoped Classical in
private lemma pTorsion (j : L) {x y : K} (h : (geom j).toAffine.Nonsingular x y) :
    (59 : ℕ) • Point.some x y h = 0 ↔ ((geom j).preΨ' 59).eval x = 0 := by
  classical
  change (59 : ℤ) • Point.some x y h = 0 ↔ _; rw [Point.smul_some_eq_zero_iff]
  have sq := evalEval_ψ_sq (geom j) h.1 (59 : ℤ)
  rw [show (59 : ℤ) = (59 : ℕ) by rfl, ΨSq_ofNat] at sq
  norm_num only [show ¬Even (59 : ℕ) by decide, ite_false, mul_one, eval_pow] at sq
  exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).symm.trans ((congrArg (· = 0)
      sq).to_iff.trans (pow_eq_zero_iff (by decide)))
private lemma crit (j : L)
    (hc : special j → ∀ x : L, x.re.val < 30 → calc59 (A j) (B j) x = calc59 (A j) (B j) 0)
    (nz : special j → calc59 (A j) (B j) 0 ≠ 0) (hw : ¬special j → witness j = true) :
    (geom j).toAffine.IsSupersingular ↔ special j := by
  classical
  have mapped := (model j).map_preΨ' emb.toRingHom 59
  constructor
  · intro hs; by_contra ex
    obtain ⟨u, _, hu⟩ := List.any_eq_true.mp (hw ex); have neq := of_decide_eq_true hu
    have pd : ((geom j).preΨ' 59).degree ≠ 0 := by
      intro de
      have le := natDegree_le_of_degree_le (show ((geom j).preΨ' 59).degree ≤ (0 : ℕ) from de.le)
      have const := eq_C_of_natDegree_le_zero le
      have e0 := congrArg (Polynomial.eval (emb 0)) const
      have eu := congrArg (Polynomial.eval (emb u)) const
      simp only [mapped, eval_C] at e0 eu
      have tr (w : L) : ((model j).preΨ' 59 |>.map emb.toRingHom).eval (emb w) = emb
          (calc59 (A j) (B j) w) := by
        rw [←eval59, eval_map]; exact eval₂_at_apply ..
      rw [tr] at e0 eu
      exact neq ((fastEq ..).mpr (emb.injective (eu.trans e0.symm)))
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ pd
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + emb (A j) * x + emb (B j)) (by
        decide : 0 < 2)
    have hns : (geom j).toAffine.Nonsingular x y := equation_iff_nonsingular.mp (by simpa
        [geom, model, W, WeierstrassCurve.map, Affine.equation_iff] using hy)
    exact Point.some_ne_zero hns (hs _ ((pTorsion j hns).mpr hx.eq_zero))
  · intro h P kill; cases P with
    | zero => rfl
    | some x y hxy =>
      have root := (pTorsion j hxy).mp kill
      rw [mapped, eqConst j (hc h), Polynomial.map_C, eval_C] at root
      exact False.elim ((emb.injective.ne (nz h)) (root.trans (map_zero emb).symm))
private lemma actual
    (hc : ∀ j, special j → ∀ x : L, x.re.val < 30 → calc59 (A j) (B j) x = calc59 (A j) (B j) 0)
    (nz : ∀ j, special j → calc59 (A j) (B j) 0 ≠ 0) (hw : ∀ j, ¬special j → witness j = true)
    (v : K) : v ∈ ModularCurve.ssJSet 59 ↔ ∃ i, algebraMap F K (js i) = v := by
  classical
  constructor
  · intro h
    have root := WeierstrassCurve.j_pow_q_sq_eq_j_of_forall_q_zsmul_eq_zero 59
        (WeierstrassCurve.ofJ v)
      (fun P hp => (ModularCurve.mem_ssJSet_iff.mp h) _ (WeierstrassCurve.ofJ_j v) P (by
          rwa [natCast_zsmul] at hp))
    rw [WeierstrassCurve.ofJ_j] at root
    obtain ⟨j, rfl⟩ := liftImage root
    obtain ⟨i, e⟩ := (crit j (hc j) (nz j) (hw j)).mp ((ModularCurve.mem_ssJSet_iff.mp h) _
        (jGeom j))
    exact ⟨i, by rw [←e, AlgHom.commutes]⟩
  · rintro ⟨i, rfl⟩ V inst he
    let j := algebraMap F L (js i)
    have jj : (geom j).j = V.j := by rw [jGeom, he]; exact emb.commutes _
    have s := (crit j (hc j) (nz j) (hw j)).mpr ⟨i, rfl⟩
    obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq _ _ jj
    subst V; let e := Point.variableChangeAddEquiv C (geom j)
    intro P hp
    apply e.injective
    rw [map_zero]
    exact s (e P) (by rw [←map_nsmul, hp, map_zero])

-- Coefficients at the six exceptional invariants are in the prime field. Conjugation
-- changes only the sign of the imaginary coordinate, so one representative of each pair
-- suffices in a row.
private lemma reflectVal (i : Fin 6) (u v : F) :
    let j := algebraMap F L (js i)
    calc59 (A j) (B j) ⟨u, -v⟩ = calc59 (A j) (B j) 0 →
    calc59 (A j) (B j) ⟨u, v⟩ = calc59 (A j) (B j) 0 := by
  intro j h
  let σ := starRingEnd L
  have ab : ∀ i : Fin 6, let j := algebraMap F L (js i)
      σ (A j) = A j ∧ σ (B j) = B j := by decide +kernel
  have hx : σ ⟨u, -v⟩ = ⟨u, v⟩ := by change star _ = _; simp [QuadraticAlgebra.star_mk]
  have hr := congrArg σ h
  rw [coeffMap, coeffMap, (ab i).1, (ab i).2, hx, map_zero] at hr
  exact hr
private def vals (i : Fin 6) (u v : F) : Prop :=
  let j := algebraMap F L (js i)
  fast (A j) (B j) ⟨u, v⟩ = fast (A j) (B j) 0
private instance dv (i : Fin 6) (u v : F) : Decidable (vals i u v) := by
  unfold vals; infer_instance
private def check (u : F) := (∀ v : F, let j : L := ⟨u, v⟩; ¬special j → witness j = true) ∧
  (u.val < 30 → ∀ i : Fin 6, ∀ v : F, v.val < 30 → vals i u v)
private instance dcheck (u : F) : Decidable (check u) := by unfold check; infer_instance
private lemma row0 : check 0 := by decide +kernel
private lemma row1 : check 1 := by decide +kernel
private lemma row2 : check 2 := by decide +kernel
private lemma row3 : check 3 := by decide +kernel
private lemma row4 : check 4 := by decide +kernel
private lemma row5 : check 5 := by decide +kernel
private lemma row6 : check 6 := by decide +kernel
private lemma row7 : check 7 := by decide +kernel
private lemma row8 : check 8 := by decide +kernel
private lemma row9 : check 9 := by decide +kernel
private lemma row10 : check 10 := by decide +kernel
private lemma row11 : check 11 := by decide +kernel
private lemma row12 : check 12 := by decide +kernel
private lemma row13 : check 13 := by decide +kernel
private lemma row14 : check 14 := by decide +kernel
private lemma row15 : check 15 := by decide +kernel
private lemma row16 : check 16 := by decide +kernel
private lemma row17 : check 17 := by decide +kernel
private lemma row18 : check 18 := by decide +kernel
private lemma row19 : check 19 := by decide +kernel
private lemma row20 : check 20 := by decide +kernel
private lemma row21 : check 21 := by decide +kernel
private lemma row22 : check 22 := by decide +kernel
private lemma row23 : check 23 := by decide +kernel
private lemma row24 : check 24 := by decide +kernel
private lemma row25 : check 25 := by decide +kernel
private lemma row26 : check 26 := by decide +kernel
private lemma row27 : check 27 := by decide +kernel
private lemma row28 : check 28 := by decide +kernel
private lemma row29 : check 29 := by decide +kernel
private lemma row30 : check 30 := by decide +kernel
private lemma row31 : check 31 := by decide +kernel
private lemma row32 : check 32 := by decide +kernel
private lemma row33 : check 33 := by decide +kernel
private lemma row34 : check 34 := by decide +kernel
private lemma row35 : check 35 := by decide +kernel
private lemma row36 : check 36 := by decide +kernel
private lemma row37 : check 37 := by decide +kernel
private lemma row38 : check 38 := by decide +kernel
private lemma row39 : check 39 := by decide +kernel
private lemma row40 : check 40 := by decide +kernel
private lemma row41 : check 41 := by decide +kernel
private lemma row42 : check 42 := by decide +kernel
private lemma row43 : check 43 := by decide +kernel
private lemma row44 : check 44 := by decide +kernel
private lemma row45 : check 45 := by decide +kernel
private lemma row46 : check 46 := by decide +kernel
private lemma row47 : check 47 := by decide +kernel
private lemma row48 : check 48 := by decide +kernel
private lemma row49 : check 49 := by decide +kernel
private lemma row50 : check 50 := by decide +kernel
private lemma row51 : check 51 := by decide +kernel
private lemma row52 : check 52 := by decide +kernel
private lemma row53 : check 53 := by decide +kernel
private lemma row54 : check 54 := by decide +kernel
private lemma row55 : check 55 := by decide +kernel
private lemma row56 : check 56 := by decide +kernel
private lemma row57 : check 57 := by decide +kernel
private lemma row58 : check 58 := by decide +kernel
private lemma checked (u : Fin 59) : check (u.val : F) := by
  fin_cases u
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
private lemma hasseList (v : K) : v ∈
    ModularCurve.ssJSet 59 ↔ ∃ i, algebraMap F K (js i) = v := by
  have ck (u : F) : check u := by
    simpa only [ZMod.natCast_zmod_val] using checked ⟨u.val, ZMod.val_lt u⟩
  apply actual
  · rintro _ ⟨i, rfl⟩ ⟨u, w⟩ hr
    by_cases hw : w.val < 30
    · exact (fastEq ..).mp ((ck u).2 hr i w hw)
    · have hn := (by decide : ∀ z : F, ¬z.val < 30 → (-z).val < 30) w hw
      exact reflectVal i u w ((fastEq ..).mp ((ck u).2 hr i (-w) hn))
  · rintro _ ⟨i, rfl⟩
    exact (by decide +kernel : ∀ i : Fin 6, let j := algebraMap F L (js i); calc59 (A j) (B
        j) 0 ≠ 0) i
  · rintro ⟨u, w⟩; exact (ck u).1 w
/-- The classical modular polynomial $\Phi_3(x, y)$ of level three, entered here by its explicit
integer coefficients (numerical data). This file does not prove that it is the polynomial `Φ` of a
`ModularCurve.ModularPolynomialData 3`. -/
@[expose] public def modularFiber {R : Type*} [CommRing R] (x y : R) : R :=
  x ^ 4 + y ^ 4 - x ^ 3 * y ^ 3 + 2232 * x ^ 2 * y ^ 2 * (x + y) -
    1069956 * x * y * (x ^ 2 + y ^ 2) + 36864000 * (x ^ 3 + y ^ 3) +
    2587918086 * x ^ 2 * y ^ 2 + 8900222976000 * x * y * (x + y) +
    452984832000000 * (x ^ 2 + y ^ 2) - 770845966336000000 * x * y +
    1855425871872000000000 * (x + y)

private def tableProd (i : Fin 6) (y : F) := ∏ j : Fin 6, (y - js j) ^ (adj i j)
private lemma factored (i : Fin 6) :
    modularFiber (C (js i)) (X : F[X]) = ∏ j : Fin 6, (X - C (js j)) ^ (adj i j) := by
  classical
  let Q := modularFiber (C (js i)) (X : F[X])-∏ j : Fin 6, (X - C (js j)) ^ (adj i j)
  have h (y : F) : Q.eval y = 0 := by
    have num := (by decide +kernel : ∀ i : Fin 6, ∀ y : F, modularFiber (js i) y =
        tableProd i y) i y
    simpa [Q, tableProd, eval_prod, modularFiber, eq_comm] using (sub_eq_zero.mpr num)
  apply sub_eq_zero.mp; by_contra hn
  have sub : (Finset.univ : Finset F) ⊆ Q.roots.toFinset := fun y _ =>
      Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (h y))
  have card := (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (card_roots' Q))
  have hd : Q.natDegree ≤ 4 := by
    dsimp only [Q]; have deg1 : (modularFiber (C (js i)) (X : F[X])).natDegree ≤ 4 := by
      unfold modularFiber; compute_degree
    have deg2 : (∏ j : Fin 6, (X - C (js j)) ^ (adj i j)).natDegree ≤ 4 := by
      rw [natDegree_prod _ _ (fun j _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
      simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
      exact (by decide : ∀ i : Fin 6, ∑ j, adj i j ≤ 4) i
    exact (natDegree_sub_le ..).trans (max_le deg1 deg2)
  rw [Finset.card_univ, ZMod.card] at card; omega
private noncomputable def H : F[X] := ∑ i ∈ Finset.range 30, C ((Nat.choose 29 i : F) ^ 2) * X ^ i
private noncomputable def fac : F[X] :=
  let d := X ^ 2 - X + 1
  d * (X + 1) * (X - 2) * (X - C (1 / 2)) * ∏ j ∈ ([15, 28, 47, 48] : List F).toFinset,
    (d ^ 3 - C (j / 256) * X ^ 2 * (1 - X) ^ 2)
private lemma deuring : H = fac := by
  classical
  apply sub_eq_zero.mp; by_contra hn
  have formula : ∀ t : F, let d := t ^ 2 - t + 1
    (∑ i ∈ Finset.range 30, (Nat.choose 29 i : F) ^ 2 * t ^ i) =
      d * (t + 1) * (t - 2) * (t - 1 / 2) * ∏ j ∈ ([15, 28, 47, 48] : List F).toFinset,
          (d ^ 3 - j / 256 * t ^ 2 * (1 - t) ^ 2) := by
        decide +kernel
  have zeros : (Finset.univ : Finset F) ⊆ (H - fac).roots.toFinset := by
    intro t _; apply Multiset.mem_toFinset.mpr; apply (mem_roots hn).mpr
    simp [H, fac, IsRoot.def, eval_finsetSum, eval_prod, formula]
  have card := (Finset.card_le_card zeros).trans ((Multiset.toFinset_card_le _).trans
      (card_roots' _))
  have hH : H.natDegree ≤ 29 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_mul_le ..).trans
    simpa using (show i ≤ 29 by have hh := Finset.mem_range.mp hi; omega)
  have hF : fac.natDegree ≤ 29 := by
    unfold fac
    let f (j : F) := ((X ^ 2 - X + 1 : F[X]) ^ 3 - C (j / 256) * X ^ 2 * (1 - X) ^ 2)
    change (_ * ∏ j ∈ ([15, 28, 47, 48] : List F).toFinset, f j).natDegree ≤ _
    have q : (∏ j ∈ ([15, 28, 47, 48] : List F).toFinset, f j) = f 15 * f 28 * f 47 * f 48 := by
      change (∏ j ∈ ({15, 28, 47, 48} : Finset F), f j) = _
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rw [q]; unfold f; compute_degree
  rw [Finset.card_univ, ZMod.card] at card
  have hd := (natDegree_sub_le H fac).trans (max_le hH hF)
  omega
end ThreeGraph59
open ThreeGraph59 Polynomial

/-- **Weighted edges in the supersingular three-isogeny graph in characteristic fifty-nine.**
All six geometric supersingular invariants are rational: $0,15,17,28,47,48$.
In that order, the multiplicities of the roots $j'$ of $\Phi_3(j,Y)$ at the six invariants are, for
each $j$, $(1,0,0,0,0,3)$, $(0,1,1,2,0,0)$, $(0,2,0,0,2,0)$, $(0,2,0,0,1,1)$, $(0,0,1,1,0,2)$, and
$(1,0,0,1,2,0)$. Here $\Phi_3$ is `MetaMathlibExt.ThreeGraph59.modularFiber`, entered by its
classical integer coefficients and not linked in this file to
`ModularCurve.ModularPolynomialData 3`. The graph's edges are counted by these root multiplicities,
and no isogeny is constructed here. Every outgoing degree is four, but the incoming degrees are
$2,5,2,4,5,6$. The
weights $3,1,2,1,1,1$ balance opposite edges.

Source: derived from the example posed as an exercise in Andrew Sutherland,
MIT 18.783 Elliptic Curves, Spring 2021, Problem Set 12, Problem 3(b), p. 5,
<https://math.mit.edu/classes/18.783/2021/ProblemSet12.pdf#page=5>. The characteristic,
complete list of invariants and edge multiplicities are computed here. -/
public theorem weighted_supersingular_three_isogeny_graph_in_characteristic_fifty_nine :
    letI primeF : Fact (Nat.Prime 59) := ⟨by decide⟩
    let v : Fin 6 → ZMod 59 := ![0, 15, 17, 28, 47, 48]
    let m : Fin 6 → Fin 6 → ℕ := ![![1, 0, 0, 0, 0, 3], ![0, 1, 1, 2, 0, 0], ![0, 2, 0, 0, 2, 0],
      ![0, 2, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 2], ![1, 0, 0, 1, 2, 0]]
    (let d := (X : (ZMod 59)[X]) ^ 2 - X + 1
     (∑ i ∈ Finset.range 30, C ((Nat.choose 29 i : ZMod 59) ^ 2) * X ^ i) =
       d * (X + 1) * (X - 2) * (X - C (1 / 2))* ∏ j ∈ ([15, 28, 47, 48] : List (ZMod 59)).toFinset,
         (d ^ 3 - C (j / 256) * X ^ 2 * (1 - X) ^ 2)) ∧
    (∀ x : AlgebraicClosure (ZMod 59), x ∈ ModularCurve.ssJSet 59 ↔
      ∃ i, algebraMap (ZMod 59) _ (v i) = x) ∧
    (∀ i, modularFiber (C (v i)) (X : (ZMod 59)[X]) = ∏ j, (X - C (v j)) ^ (m i j)) ∧
    (∀ i, ∑ j, m i j = 4) ∧ (∀ j, ∑ i, m i j = ![2, 5, 2, 4, 5, 6] j) ∧
    (∀ i, ModularCurve.autWeight 59 (v i) = ![3, 1, 2, 1, 1, 1] i) ∧
    ∀ i j, m i j * ModularCurve.autWeight 59 (v j) = m j i * ModularCurve.autWeight 59 (v i) := by
  refine ⟨deuring, hasseList, factored, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
end MetaMathlibExt
