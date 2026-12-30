/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


import MathlibExt.NumberTheory.NumberField.RayClass.ExactSequence
import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
import MathlibExt.NumberTheory.NumberField.SmallImaginaryQuadraticClassNumbers
import MathlibExt.Analysis.Fourier.HausdorffYoungFiniteAbelian
import MathlibExt.Analysis.Fourier.FiniteAbelian.SubgroupCharacterSum

/-!
# A mixed ray-class tower over the quadratic field of discriminant minus seven
-/

namespace NumberField
open Module Ideal
private abbrev U :=
  ZMod 8 × ZMod 10

private def φ : U →+ ZMod 40 :=
  { toFun := fun x => 5 * (x.1.val : ZMod 40) + 4 * (x.2.val : ZMod 40),
    map_zero' := by decide, map_add' := by decide +kernel }

private lemma tame : Function.Surjective φ ∧ ∀ x, φ x = 0 ↔ x = 0 ∨ x = (4, 5) := by
  decide +kernel

private abbrev W (n : ℕ) :=
  ZMod (3 ^ n) × ZMod (3 ^ n)

private abbrev source (n : ℕ) :=
  U × W n

private abbrev target (n : ℕ) :=
  ZMod 40 × W n

private def reduce (n : ℕ) : source n →+ target n :=
  φ.prodMap (AddMonoidHom.id _)

private lemma kernel {n : ℕ} (x : source n) : reduce n x = 0 ↔ x = 0 ∨ x = ((4, 5), 0) := by
  change (φ x.1, x.2) = (0, 0) ↔ _; rw [Prod.mk.injEq, tame.2]; rcases x with ⟨t, w⟩
  simp only
  constructor <;> rintro h <;>
    first
    | (rcases h with ⟨h | h, rfl⟩ <;> simp [h])
    | (rcases h with h | h <;> cases h <;> simp)

private lemma iso {A : Type*} [AddCommGroup A] (n : ℕ) (map : source n →+ A)
    (sur : Function.Surjective map) (ker : ∀ x, map x = 0 ↔ x = 0 ∨ x = ((4, 5), 0)) :
    ∃ e : A ≃+ target n, ∀ x, e (map x) = reduce n x := by
  classical
  have rs : Function.Surjective (reduce n) := by
    intro x; obtain ⟨t, ht⟩ := tame.1 x.1
    exact ⟨(t, x.2), Prod.ext ht rfl⟩
  have ke : map.ker = (reduce n).ker := by ext x; exact (ker x).trans (kernel x).symm
  refine
    ⟨(QuotientAddGroup.quotientKerEquivOfSurjective map sur).symm.trans
        ((QuotientAddGroup.quotientAddEquivOfEq ke).trans
          (QuotientAddGroup.quotientKerEquivOfSurjective _ rs)),
      ?_⟩
  intro x; simp only [AddEquiv.trans_apply]
  have h :
    (QuotientAddGroup.quotientKerEquivOfSurjective map sur).symm (map x) =
      QuotientAddGroup.mk x :=
    (AddEquiv.symm_apply_eq ..).mpr rfl
  rw [h, QuotientAddGroup.quotientAddEquivOfEq_mk]; rfl

private abbrev atThree (x : ZMod 40) : Prop :=
  ¬8 ∣ x.val

private abbrev atEleven (x : ZMod 40) : Prop :=
  ¬10 ∣ x.val

private lemma tameChars :
    Nat.card { x : ZMod 40 // atThree x ∧ atEleven x } = 32 ∧
      Nat.card { x : ZMod 40 // atEleven x } = 36 := by
  simp only [atThree, atEleven, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

private lemma topCount (n : ℕ) :
    Nat.card { t : W (n + 1) // ¬(3 ∣ t.1.val ∧ 3 ∣ t.2.val) } = 8 * 3 ^ (2 * n) := by
  classical
  let m := 3 ^ n; have pos : 0 < m := pow_pos (by decide) _
  have M : 3 ^ (n + 1) = 3 * m := by dsimp [m]; ring
  let inc : ZMod m → ZMod (3 ^ (n + 1)) := fun x => (3 * x.val : ℕ)
  have val (x : ZMod m) : (inc x).val = 3 * x.val := by
    change ((3 * x.val : ℕ) : ZMod (3 ^ (n + 1))).val = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]; rw [M]
    exact Nat.mul_lt_mul_of_pos_left x.val_lt (by decide)
  let set := Finset.univ.filter (fun x : W (n + 1) => 3 ∣ x.1.val ∧ 3 ∣ x.2.val)
  let e : W n ≃ ↥set :=
    {
      toFun := fun t =>
        ⟨(inc t.1, inc t.2),
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp only [val, dvd_mul_right, and_self]⟩⟩,
      invFun := fun u => ((u.val.1.val / 3 : ℕ), (u.val.2.val / 3 : ℕ)),
      left_inv := by rintro ⟨a, b⟩; simp [val],
      right_inv := by
        rintro ⟨⟨a, b⟩, h⟩; obtain ⟨da, db⟩ := (Finset.mem_filter.mp h).2
        have inv (x : ZMod (3 ^ (n + 1))) (hx : 3 ∣ x.val) :
          inc ((x.val / 3 : ℕ) : ZMod m) = x := by
          apply ZMod.val_injective
          rw [val, ZMod.val_natCast, Nat.mod_eq_of_lt (by have t := x.val_lt; omega)]
          omega
        exact Subtype.ext (Prod.ext (inv a da) (inv b db)) }
  have count : set.card = m ^ 2 := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr e, Nat.card_prod,
      Nat.card_zmod]
    ring
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (Finset.univ.filter (fun t : W (n + 1) => ¬(3 ∣ t.1.val ∧ 3 ∣ t.2.val))).card = _
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  change Fintype.card (W (n + 1)) - set.card = _
  rw [Fintype.card_prod, ZMod.card, M, count, show 2 * n = n * 2 by
  omega, pow_mul]
  change 3 * m * (3 * m) - m ^ 2 = 8 * m ^ 2
  rw [Nat.sub_eq_iff_eq_add (by nlinarith [sq_nonneg (m : ℤ)] : m ^ 2 ≤ 3 * m * (3 * m))]
  ring

private noncomputable def chars (n : ℕ) (t : target n) : AddChar (target n) ℂ
    where
  toFun
    x :=
    ZMod.stdAddChar (t.1 * x.1) * ZMod.stdAddChar (t.2.1 * x.2.1) *
      ZMod.stdAddChar (t.2.2 * x.2.2)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x
    y := by simp only [Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]; ring

private noncomputable def dual (n : ℕ) : target n ≃ AddChar (target n) ℂ := by
  apply Equiv.ofBijective (chars n)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, (AddChar.card_eq ..).symm⟩
  intro t u h
  have e (x : target n) : chars n t x = chars n u x :=
    congrArg (fun χ : AddChar (target n) ℂ => χ x) h
  apply Prod.ext
  · apply ZMod.injective_stdAddChar; simpa [chars] using e (1, 0, 0)
  · apply Prod.ext
    · apply ZMod.injective_stdAddChar; simpa [chars] using e (0, 1, 0)
    · apply ZMod.injective_stdAddChar; simpa [chars] using e (0, 0, 1)

private lemma std {n : ℕ} [NeZero n] (x : ZMod n) : ZMod.stdAddChar x = 1 ↔ x = 0 := by
  rw [← (ZMod.stdAddChar (N := n)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff]

private abbrev Exact (n : ℕ) (χ : AddChar (target n) ℂ) : Prop :=
  χ (4, 0, 0) ≠ 1 ∧
    match n with
    | 0 => χ (5, 0, 0) ≠ 1
    | j + 1 => χ (0, (3 ^ j : ℕ), 0) ≠ 1 ∨ χ (0, 0, (3 ^ j : ℕ)) ≠ 1

private lemma tame11 (n : ℕ) (t : target n) : chars n t (4, 0, 0) ≠ 1 ↔ atEleven t.1 := by
  simp only [chars, AddChar.coe_mk, mul_zero, AddChar.map_zero_eq_one, mul_one, ne_eq,
    std]
  exact (by decide +kernel : ∀ t : ZMod 40, ¬t * 4 = 0 ↔ atEleven t) _

private lemma tame3 (t : target 0) : chars 0 t (5, 0, 0) ≠ 1 ↔ atThree t.1 := by
  simp only [chars, AddChar.coe_mk, mul_zero, AddChar.map_zero_eq_one, mul_one, ne_eq,
    std]
  exact (by decide +kernel : ∀ t : ZMod 40, ¬t * 5 = 0 ↔ atThree t) _

private lemma wild (j : ℕ) (t : ZMod (3 ^ (j + 1))) : t * (3 ^ j : ℕ) = 0 ↔ 3 ∣ t.val := by
  conv_lhs => lhs; lhs; rw [← ZMod.natCast_zmod_val t]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]; generalize t.val = k
  rw [pow_succ, mul_comm (3 ^ j) 3]
  exact Nat.mul_dvd_mul_iff_right (pow_pos (by decide : 0 < 3) j)

private lemma exactCount :
    Nat.card { χ : AddChar (target 0) ℂ // Exact 0 χ } = 32 ∧
      ∀ j : ℕ,
        Nat.card { χ : AddChar (target (j + 1)) ℂ // Exact (j + 1) χ } =
          288 * 3 ^ (2 * j) := by
  constructor
  · have _mixedRayWildTrivial : Subsingleton (W 0) :=
      inferInstanceAs (Subsingleton (ZMod 1 × ZMod 1))
    let u : ZMod 40 ≃ target 0 :=
      { toFun := fun x => (x, 0), invFun := Prod.fst, left_inv := fun _ => rfl,
        right_inv := fun _ => Prod.ext rfl (Subsingleton.elim ..) }
    have test (x : ZMod 40) : (atThree x ∧ atEleven x) ↔ Exact 0 ((u.trans (dual 0)) x) := by
      change _ ↔ chars 0 (x, 0) (4, 0, 0) ≠ 1 ∧ chars 0 (x, 0) (5, 0, 0) ≠ 1
      rw [tame11, tame3]; exact and_comm
    exact (Nat.card_congr ((u.trans (dual 0)).subtypeEquiv test)).symm.trans tameChars.1
  · intro j; let n := j + 1
    let R := { x : ZMod 40 // atEleven x } × { v : W n // ¬(3 ∣ v.1.val ∧ 3 ∣ v.2.val) }
    have test (t : target n) :
      Exact n (dual n t) ↔ atEleven t.1 ∧ ¬(3 ∣ t.2.1.val ∧ 3 ∣ t.2.2.val) := by
      change
        chars n t (4, 0, 0) ≠ 1 ∧
            (chars n t (0, (3 ^ j : ℕ), 0) ≠ 1 ∨ chars n t (0, 0, (3 ^ j : ℕ)) ≠ 1) ↔
          _
      rw [tame11]
      simp only [chars, AddChar.coe_mk, mul_zero, AddChar.map_zero_eq_one, one_mul,
        mul_one, ne_eq, std, wild]
      tauto
    let e : R ≃ { χ : AddChar (target n) ℂ // Exact n χ } :=
      { toFun := fun t => ⟨dual n (t.1.val, t.2.val), (test _).mpr ⟨t.1.prop, t.2.prop⟩⟩,
        invFun := fun h =>
          let t := (dual n).symm h.val
          let prop := (test t).mp (by simpa [t] using h.prop)
          (⟨t.1, prop.1⟩, ⟨t.2, prop.2⟩),
        left_inv := by intro t; simp, right_inv := by intro h; apply Subtype.ext; simp }
    rw [← Nat.card_congr e, Nat.card_prod, tameChars.2, topCount]; ring

private lemma baseArithmetic {K : Type*} [Field K] [NumberField K]
    (degree : finrank ℚ K = 2) (t : K) (root : t ^ 2 = -7) :
    discr K = -7 ∧
      classNumber K = 1 ∧ (span {(3 : 𝓞 K)}).IsPrime ∧ (span {(3 : 𝓞 K)}).absNorm = 9 := by
  have sq : Squarefree (-7 : ℤ) := by
    rw [← Int.squarefree_natAbs]
    exact (by decide : Nat.Prime 7).squarefree
  have disc : discr K = -7 := by
    simpa using discr_eq_of_sq_eq degree (m := -7) (by simpa using root) sq (by decide)
  have inert :=
    primeDecomposition_inert_of_kroneckerSym_discr degree Nat.prime_three
      (by rw [disc]; decide +kernel)
  refine ⟨disc, ?_, inert⟩
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let s : ℂ := Complex.I * (Real.sqrt |((-7 : ℤ) : ℝ)| : ℂ)
  have hs : s ^ 2 = (-7 : ℂ) := by
    dsimp [s]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]
    norm_num
  have et : (σ t) ^ 2 = s ^ 2 := by rw [← map_pow, root, hs, map_neg, map_ofNat]
  obtain ⟨u, hu, sign⟩ : ∃ u : K, u ^ 2 = discr K ∧ σ u = s := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ et with h | h
    · exact ⟨t, by rw [disc]; simpa using root, h⟩
    · exact ⟨-t, by rw [neg_sq, root, disc]; norm_num, by rw [map_neg, h, neg_neg]⟩
  rw [classNumber, ← Nat.card_eq_fintype_card]
  have c :=
    natCard_classGroup_integralClosure_eq_gaussClassNumber (show discr K < 0 by omega) σ
      hu (by rw [disc]; exact sign) (mem_integralClosure_iff_of_sq_eq_discr degree hu)
  change Nat.card (ClassGroup (integralClosure ℤ K)) = 1
  rw [c, disc]; decide +kernel

variable {K : Type*} [Field K] [NumberField K]

private lemma omegaData (rk : finrank ℚ K = 2) (t : K) (ht : t ^ 2 = -7) :
    ∃ w : 𝓞 K,
      (w : K) = (1 + t) / 2 ∧
        w ^ 2 = w - 2 ∧
          (∀ x : 𝓞 K, ∃ m n : ℤ, x = m + n * w) ∧
            ∀ a b : ℤ, Algebra.norm ℤ ((a : 𝓞 K) + b * w) = a ^ 2 + a * b + 2 * b ^ 2 := by
  have sq : Squarefree (-7 : ℤ) := by
    rw [← Int.squarefree_natAbs]
    exact (by decide : Nat.Prime 7).squarefree
  have hr (x : K) : IsIntegral ℤ x ↔ ∃ a b : ℤ, x = a + b * ((1 + t) / 2) := by
    change x ∈ integralClosure ℤ K ↔ _
    simpa using
      mem_integralClosure_iff_of_sq_eq rk (m := -7) (by simpa using ht) sq (by decide) x
  let w : 𝓞 K := ⟨(1 + t) / 2, (hr _).mpr ⟨0, 1, by simp⟩⟩
  have hw : w ^ 2 = w - 2 := by
    apply RingOfIntegers.ext
    change ((1 + t) / 2) ^ 2 = (1 + t) / 2 - 2; linear_combination ht / 4
  let v : Fin 2 → 𝓞 K := ![1, w]
  have rep (x : 𝓞 K) : ∃ a b : ℤ, x = a • v 0 + b • v 1 := by
    obtain ⟨a, b, h⟩ := (hr _).mp x.property; refine ⟨a, b, ?_⟩
    change x = a • (1 : 𝓞 K) + b • w; rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]
    apply RingOfIntegers.ext; push_cast; exact h
  have sp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    obtain ⟨a, b, rfl⟩ := rep x
    exact
      add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let B := basisOfTopLeSpanOfCardEqFinrank v sp (by simp [RingOfIntegers.rank, rk])
  have bv (i : Fin 2) : B i = v i := by simp [B]
  refine ⟨w, rfl, hw, ?_, ?_⟩
  · intro x; obtain ⟨a, b, h⟩ := rep x; exact ⟨a, b, by simpa [v, zsmul_eq_mul] using h⟩
  intro a b; let x : 𝓞 K := (a : 𝓞 K) + b * w; have hx : x = a + b * w := rfl
  change Algebra.norm ℤ x = _
  have h0 : x * B 0 = a • B 0 + b • B 1 := by simp [bv, v, hx, zsmul_eq_mul]
  have h1 : x * B 1 = (-2 * b) • B 0 + (a + b) • B 1 := by
    simp only [bv, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zsmul_eq_mul, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_add, hx]
    linear_combination (b : 𝓞 K) * hw
  rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, h0, h1, map_add, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self_apply]
  norm_num; ring

private lemma unitSquares (rk : finrank ℚ K = 2) (t : K) (ht : t ^ 2 = -7) (u : (𝓞 K)ˣ) :
    u ^ 2 = 1 := by
  obtain ⟨w, -, -, rep, norm⟩ := omegaData rk t ht
  obtain ⟨a, b, eq⟩ := rep u.val
  have un := u.isUnit.map (Algebra.norm ℤ (S := 𝓞 K))
  rw [eq, norm, Int.isUnit_iff] at un
  have id : (2 * a + b) ^ 2 + 7 * b ^ 2 = 4 * (a ^ 2 + a * b + 2 * b ^ 2) := by ring
  have bz : b = 0 := by
    by_contra ne
    rcases un with h | h <;> nlinarith [sq_pos_of_ne_zero ne, sq_nonneg (2 * a + b)]
  rw [bz, Int.cast_zero, zero_mul, add_zero] at eq
  have sq : a ^ 2 = 1 := by
    rcases un with h | h <;> rw [bz] at h <;> nlinarith [sq_nonneg a]
  apply Units.ext; change u.val ^ 2 = 1; rw [eq, ← Int.cast_pow, sq, Int.cast_one]

private lemma eleven (w : 𝓞 K) (rel : w ^ 2 = w - 2)
    (norm : ∀ a b : ℤ, Algebra.norm ℤ ((a : 𝓞 K) + b * w) = a ^ 2 + a * b + 2 * b ^ 2) :
    let P := span ({11, w - 5} : Set (𝓞 K))
    P = span {1 + 2 * w} ∧ P.absNorm = 11 ∧ P.IsPrime := by
  intro P
  have h : P = span {1 + 2 * w} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr; intro x hx; rcases hx with rfl | h
      · exact Ideal.mem_span_singleton.mpr ⟨3 - 2 * w, by linear_combination 4 * rel⟩
      · rcases Set.mem_singleton_iff.mp h with rfl
        exact Ideal.mem_span_singleton.mpr ⟨w - 1, by linear_combination -2 * rel⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have x : (11 : 𝓞 K) ∈ P := subset_span (by simp)
      have y : w - 5 ∈ P := subset_span (by simp)
      convert P.add_mem x (P.mul_mem_left 2 y) using 1; ring
  have n : P.absNorm = 11 := by
    have z := norm 1 2; norm_num at z
    rw [h, absNorm_span_singleton, z]; rfl
  exact
    ⟨h, n,
      Ideal.isPrime_of_irreducible_absNorm
        (by change Nat.Prime P.absNorm; rw [n]; decide)⟩

private lemma rayIso (m : Modulus K) (n : ℕ) (cl : classNumber K = 1)
    (units : ∀ u : (𝓞 K)ˣ, u = 1 ∨ u = -1)
    (e : Multiplicative (source n) ≃* Modulus.ResidueSignTarget m)
    (sign :
      e (Multiplicative.ofAdd ((4, 5), 0)) = Modulus.integralUnitsToResidueSign m (-1)) :
    let f : source n →+ Additive m.RayClassGroup :=
      MonoidHom.toAdditiveRight
        ((Modulus.residueSignToRayClassGroup m).comp e.toMonoidHom)
    ∃ iso : Additive m.RayClassGroup ≃+ target n, ∀ x, iso (f x) = reduce n x := by
  intro f; let I := Modulus.integralUnitsToResidueSign m
  let r := Modulus.residueSignToRayClassGroup m
  have exactness :=
    Modulus.integralUnitsToResidueSign_mulExact_residueSignToRayClassGroup m
  have sur : Function.Surjective r := by
    intro c
    apply (Modulus.residueSignToRayClassGroup_mulExact_rayClassToClassGroup m c).mp
    have _mixedRayClassTrivial : Subsingleton (ClassGroup (𝓞 K)) :=
      (Nat.card_eq_one_iff_unique.mp (by rw [Nat.card_eq_fintype_card]; exact cl)).1
    exact Subsingleton.elim ..
  have sf : Function.Surjective f := fun y => (sur.comp e.surjective) y
  refine iso (A := Additive m.RayClassGroup) n f sf ?_; intro x
  change Modulus.residueSignToRayClassGroup m (e (Multiplicative.ofAdd x)) = 1 ↔ _
  rw [exactness]; constructor
  · rintro ⟨u, hu⟩; rcases units u with rfl | rfl
    · left; apply e.injective; change e (Multiplicative.ofAdd x) = e 1
      rw [← hu, map_one, map_one]
    · right; apply e.injective; exact hu.symm.trans sign.symm
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨-1, sign.symm⟩

/-- **A mixed ray tower at three and eleven over the field of discriminant minus seven.**
Write $\omega=(1+\sqrt{-7})/2$. Three is inert, and the prime $(11,\omega-5)$ is
generated by $1+2\omega$ and has norm eleven. For the product of this prime and
$(3)^n$, $n\ge1$, the ray group is cyclic of order forty times two cyclic groups
of order $3^{n-1}$. Use the Chinese remainder, Teichmüller and unramified logarithm
coordinates for residue units: their tame cyclic factors have orders eight and ten,
and the negative unit has exponents four and five, with zero logarithm. The class
number and the fact that all global units are signs are proved, not assumed.

The tame quotient sends the exponents $a,b$ to $5a+4b$ modulo forty. In these
coordinates removing eleven kills the subgroup generated by four. At the bottom
level removing three kills the subgroup generated by five; at higher levels the
one-step reduction at three kills the last layer in each logarithm coordinate.
With these usual change-of-modulus identifications, count the complex characters
nontrivial on both required kernels: there are 32 at $n=1$ and
$288\cdot3^{2n-4}$ at $n\ge2$.

Source: Kiran S. Kedlaya, [*Notes on class field theory*](https://kskedlaya.org/cft/sec_artinrec.html#sec_artinrec-6-4),
§2.2, Exercises 2–3. The mixed tower and the exact-conductor count specialize
and refine the order calculation asked for there. -/
public theorem minus_seven_mixed_ray_tower_and_exact_conductors (rk : finrank ℚ K = 2)
    (t : K) (ht : t ^ 2 = -7) :
    let S (j : ℕ) := (ZMod 8 × ZMod 10) × (ZMod (3 ^ j) × ZMod (3 ^ j))
    let T (j : ℕ) := ZMod 40 × (ZMod (3 ^ j) × ZMod (3 ^ j))
    discr K = -7 ∧
      classNumber K = 1 ∧
        (span {(3 : 𝓞 K)}).IsPrime ∧
          (span {(3 : 𝓞 K)}).absNorm = 9 ∧
            (∀ u : (𝓞 K)ˣ, u = 1 ∨ u = -1) ∧
              (∃ w : 𝓞 K,
                  (w : K) = (1 + t) / 2 ∧
                    let P := span ({11, w - 5} : Set (𝓞 K))
                    P = span {1 + 2 * w} ∧
                      P.absNorm = 11 ∧
                        P.IsPrime ∧
                          ∀ j : ℕ,
                            ∀ m : Modulus K,
                              (m.finitePart : Ideal (𝓞 K)) =
                                  (span {(3 : 𝓞 K)}) ^ (j + 1) * P →
                                m.infinitePart = ∅ →
                                  ∀ e :
                                    Multiplicative (S j) ≃* Modulus.ResidueSignTarget m,
                                    e (Multiplicative.ofAdd ((4, 5), 0)) =
                                        Modulus.integralUnitsToResidueSign m (-1) →
                                      ∃ g : Additive m.RayClassGroup ≃+ T j,
                                        (∀ x : S j,
                                            g
                                                (Additive.ofMul
                                                  (Modulus.residueSignToRayClassGroup m
                                                    (e (Multiplicative.ofAdd x)))) =
                                              (5 * (x.1.1.val : ZMod 40) +
                                                  4 * (x.1.2.val : ZMod 40),
                                                x.2)) ∧
                                          Nat.card m.RayClassGroup = 40 * 3 ^ (2 * j)) ∧
                Nat.card { χ : AddChar (T 0) ℂ // χ (4, 0, 0) ≠ 1 ∧ χ (5, 0, 0) ≠ 1 } =
                    32 ∧
                  ∀ j : ℕ,
                    Nat.card
                        { χ : AddChar (T (j + 1)) ℂ //
                          χ (4, 0, 0) ≠ 1 ∧
                            (χ (0, (3 ^ j : ℕ), 0) ≠ 1 ∨ χ (0, 0, (3 ^ j : ℕ)) ≠ 1) } =
                      288 * 3 ^ (2 * j) := by
  intro S T; obtain ⟨disc, cl, pi, sz⟩ := baseArithmetic rk t ht
  have units (u : (𝓞 K)ˣ) : u = 1 ∨ u = -1 := by
    have h := congrArg Units.val (unitSquares rk t ht u); change u.val ^ 2 = 1 at h
    exact (sq_eq_one_iff.mp h).imp Units.ext Units.ext
  obtain ⟨w, hw, rel, _, norm⟩ := omegaData rk t ht
  obtain ⟨gen, ns, prime⟩ := eleven w rel norm
  refine ⟨disc, cl, pi, sz, units, ⟨w, hw, gen, ns, prime, ?_⟩, exactCount⟩
  intro j m _ _ e h; obtain ⟨g, hg⟩ := rayIso m j cl units e h; refine ⟨g, hg, ?_⟩
  change Nat.card (Additive m.RayClassGroup) = _
  rw [Nat.card_congr g.toEquiv, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    Nat.card_zmod, show 2 * j = j + j by omega, pow_add]


end NumberField
