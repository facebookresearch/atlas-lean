/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.SmallHouseAboveTwo.Frobenius

/-!
# The conductor descent

Let `K` be a number field that is normal over `ℚ` and let `ζ` be a primitive `m`-th root of unity in
`K` with `0 < m`. If `β ∈ ℤ[ζ]` lies in the maximal real subfield of `K` and
`2 < house β ≤ √(663 / 125)`, then `house β` is one of the five numbers of `IsExceptionalHouse`
(`isExceptionalHouse_of_mem_adjoin`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SmallHouseAboveTwo

open NumberField

section
variable {K : Type*} [Field K] [NumberField K]
  {β : K} (hi : IsIntegral ℤ β) (hr : β ∈ maximalRealSubfield K)
  (hb : 2 < house β ∧ house β ≤ Real.sqrt (663 / 125))

include hb in
/-- If `2 < house β ≤ √(663 / 125)`, then `‖φ β‖ ^ 2 < 531 / 100` for every complex embedding
`φ`. -/
private lemma norm_sq_lt (φ : K →+* ℂ) : ‖φ β‖ ^ 2 < (531 : ℝ) / 100 :=
  ((Real.le_sqrt (norm_nonneg _) (by norm_num)).mp
    ((norm_embedding_le_house β φ).trans hb.2)).trans_lt (by norm_num)

/-- If `0 ≤ a ≤ 531 / 200` and `t = (a - 1) (a - 2)`, then `|a t (t - 1)| < 1`. -/
private lemma abs_mul_lt_one {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 531 / 200) :
    |a * (((a - 1) * (a - 2)) * ((a - 1) * (a - 2) - 1))| < 1 := by
  let t := (a - 1) * (a - 2)
  change |a * (t * (t - 1))| < 1
  rw [abs_mul, abs_of_nonneg ha]
  have ht : -1 / 4 ≤ t := by dsimp [t]; nlinarith [sq_nonneg (a - 3 / 2)]
  have hl : -1 / 4 ≤ t * (t - 1) := by nlinarith [sq_nonneg (t - 1 / 2)]
  by_cases h : a < 1 / 2
  · have h' : t ≤ 2 := by dsimp [t]; nlinarith
    have hc : |t * (t - 1)| ≤ 2 := abs_le.mpr ⟨by linarith, by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_left hc ha]
  · have h' : t ≤ 5 / 4 := by dsimp [t]; nlinarith
    have hc : |t * (t - 1)| ≤ 5 / 16 := abs_le.mpr ⟨by linarith, by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_left hc ha]

/-- Let `x` be an algebraic integer of `K` such that, for every complex embedding `φ`, `φ x` is a
real number in `[0, 531 / 200]`. Then `x = 0`, `x = 1`, `x = 2` or `(x - 1) (x - 2) = 1`. -/
private lemma eq_of_forall_mem_Icc (x : K) (hi : IsIntegral ℤ x)
    (h : ∀ φ : K →+* ℂ, ∃ a : ℝ, φ x = a ∧ 0 ≤ a ∧ a ≤ 531 / 200) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ (x - 1) * (x - 2) = 1 := by
  let t := (x - 1) * (x - 2)
  have hit : IsIntegral ℤ t := (hi.sub isIntegral_one).mul
    (hi.sub (by simpa using isIntegral_intCast (R := ℤ) (B := K) 2))
  have he : x * (t * (t - 1)) = 0 := by
    apply eq_zero_of_forall_norm_lt_one _ (hi.mul (hit.mul (hit.sub isIntegral_one)))
    intro φ
    obtain ⟨a, hφ, ha, hu⟩ := h φ
    dsimp [t]
    simp only [map_mul, map_sub, map_one, map_ofNat, hφ]
    norm_cast
    simpa only [Real.norm_eq_abs] using abs_mul_lt_one ha hu
  simpa [t, sub_eq_zero, or_assoc] using he

include hi hr hb in
/-- Let `β` be an algebraic integer in the maximal real subfield of `K` with
`2 < house β ≤ √(663 / 125)`. Let `σ` be an automorphism of `K` with `σ β ≠ β` and `σ β ≠ -β`.
Then `(β + σ β) / 2` is not an algebraic integer. -/
private lemma not_isIntegral_add_div_two (σ : K ≃+* K) (hp : σ β ≠ β) (hm : σ β ≠ -β) :
    ¬ IsIntegral ℤ ((β + σ β) / 2) := by
  intro ha
  let q := (β ^ 2 - σ β ^ 2) / 4
  have hq : IsIntegral ℤ q := by
    convert ha.mul (hi.sub ha) using 1
    dsimp [q]; ring
  have im (φ : K →+* ℂ) : φ q = (((‖φ β‖ ^ 2 - ‖φ (σ β)‖ ^ 2) / 4 : ℝ) : ℂ) := by
    have e := embedding_sq_eq hr (φ.comp σ.toRingHom)
    change φ (σ β) ^ 2 = _ at e
    dsimp [q]
    rw [map_div₀, map_sub, map_pow, map_pow, map_ofNat, embedding_sq_eq hr φ, e]
    push_cast
    rfl
  have hq' := eq_zero_or_sq_eq_one q hq fun φ => by
    refine ⟨_, im φ, abs_le.mpr ?_⟩
    have e := norm_sq_lt hb (φ.comp σ.toRingHom)
    change ‖φ (σ β)‖ ^ 2 < _ at e
    constructor <;> linarith [norm_sq_lt hb φ, sq_nonneg ‖φ β‖, sq_nonneg ‖φ (σ β)‖]
  rcases hq' with h0 | h1
  · have e : σ β ^ 2 = β ^ 2 := by dsimp [q] at h0; linear_combination -4 * h0
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim hp hm
  obtain ⟨φ, hφ⟩ := exists_embedding_house_eq β
  have hmax ψ := (norm_embedding_le_house β ψ).trans_eq hφ
  have hx : ‖φ β‖ ^ 2 - ‖φ (σ β)‖ ^ 2 ≥ 0 := by
    have h := hmax (φ.comp σ.toRingHom)
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)
  have hy : ‖φ (σ.symm β)‖ ^ 2 - ‖φ β‖ ^ 2 ≤ 0 := by
    have h := hmax (φ.comp σ.symm.toRingHom)
    exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h1.trans (one_pow 2).symm) with h | h
  · have g := im (φ.comp σ.symm.toRingHom)
    simp only [h, map_one, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at g
    have g' := congrArg Complex.re g
    simp only [Complex.one_re, Complex.ofReal_re] at g'
    linarith
  · have g := im φ
    rw [h, map_neg, map_one] at g
    have g' := congrArg Complex.re g
    simp only [Complex.one_re, Complex.neg_re, Complex.ofReal_re] at g'
    linarith

include hi hr hb in
/-- Let `β` be an algebraic integer in the maximal real subfield of `K` with
`2 < house β ≤ √(663 / 125)` and let `σ` be an automorphism of `K`. If `(β ^ 2 + (σ β) ^ 2) / 4` is
an algebraic integer, then `IsExceptionalHouse (house β)`. -/
private lemma isExceptionalHouse_of_sq_add_sq (σ : K ≃+* K)
    (ha : IsIntegral ℤ ((β ^ 2 + σ β ^ 2) / 4)) :
    IsExceptionalHouse (house β) := by
  let a := (β ^ 2 + σ β ^ 2) / 4
  let d := β ^ 2 - 2 * a
  have hd : IsIntegral ℤ d := (hi.pow 2).sub
    ((by simpa using isIntegral_intCast (R := ℤ) (B := K) 2 : IsIntegral ℤ (2 : K)).mul ha)
  let A (φ : K →+* ℂ) := (‖φ β‖ ^ 2 + ‖φ (σ β)‖ ^ 2) / 4
  have eA (φ : K →+* ℂ) : φ a = (A φ : ℂ) := by
    have e := embedding_sq_eq hr (φ.comp σ.toRingHom)
    change φ (σ β) ^ 2 = _ at e
    dsimp [a, A]
    rw [map_div₀, map_add, map_pow, map_pow, map_ofNat, embedding_sq_eq hr φ, e]
    push_cast
    rfl
  have eD (φ : K →+* ℂ) : φ d = ((‖φ β‖ ^ 2 - 2 * A φ : ℝ) : ℂ) := by
    dsimp [d]; rw [map_sub, map_mul, map_ofNat, map_pow, embedding_sq_eq hr φ, eA]; push_cast; rfl
  have hB (φ : K →+* ℂ) : ‖φ (σ β)‖ ^ 2 < (531 : ℝ) / 100 :=
    norm_sq_lt hb (φ.comp σ.toRingHom)
  have hA := eq_of_forall_mem_Icc a ha fun φ => by
    refine ⟨A φ, eA φ, by unfold A; positivity, ?_⟩
    unfold A; linarith [norm_sq_lt hb φ, hB φ]
  obtain ⟨φ, hφ⟩ := exists_embedding_house_eq β
  have hbig : 4 < house β ^ 2 := by nlinarith [hb.1]
  have h₂ : 1 < A φ := by unfold A; rw [← hφ]; nlinarith [sq_nonneg ‖φ (σ β)‖]
  rcases hA with h0 | h1 | h2 | h3
  · have e := eA φ; rw [h0, map_zero] at e; norm_cast at e; linarith
  · have e := eA φ; rw [h1, map_one] at e; norm_cast at e; linarith
  · have ht (ψ : K →+* ℂ) : A ψ = 2 := by
      have e := eA ψ; rw [h2, map_ofNat] at e; norm_cast at e; exact e.symm
    have hs := eq_zero_or_sq_eq_one d hd fun ψ => by
      refine ⟨_, eD ψ, abs_le.mpr ?_⟩
      have h4 := ht ψ
      rw [h4]; unfold A at h4
      constructor <;> linarith [norm_sq_lt hb ψ, hB ψ]
    have e : (house β ^ 2 - 4) ^ 2 = 1 ∨ (house β ^ 2 - 4) = 0 := by
      have ee := eD φ
      rw [← hφ, ht, show (2 : ℝ) * 2 = 4 by norm_num] at ee
      rcases hs with h | h
      · right; rw [h, map_zero] at ee; norm_cast at ee; exact ee.symm
      · left; have g := congrArg φ h; rw [map_pow, map_one, ee] at g; exact_mod_cast g
    right; left
    symm
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num : (0 : ℝ) ≤ 5) (house_nonneg β)).mpr
    rcases e with e | e <;> nlinarith
  · have hg (ψ : K →+* ℂ) : (A ψ - 1) * (A ψ - 2) = 1 := by
      have e := congrArg ψ h3
      rw [map_mul, map_sub, map_sub, map_one, map_ofNat, eA] at e
      exact_mod_cast e
    have hz : d = 0 := by
      apply eq_zero_of_forall_norm_lt_one _ hd
      intro ψ
      rw [eD, Complex.norm_real, Real.norm_eq_abs]
      have e : A ψ < 1 / 2 ∨ 5 / 2 < A ψ := by
        by_contra! hn; nlinarith [hg ψ]
      unfold A at *
      rcases e with e | e <;> apply abs_lt.mpr <;> constructor <;>
        linarith [norm_sq_lt hb ψ, hB ψ, sq_nonneg ‖ψ β‖, sq_nonneg ‖ψ (σ β)‖]
    have e := eD φ
    rw [hz, map_zero, ← hφ] at e
    norm_cast at e
    have hh : 2 * A φ = 3 + Real.sqrt 5 := by
      have hgt : 2 < A φ := by nlinarith [hg φ]
      nlinarith [hg φ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
    right; right; right; left
    symm
    apply (div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)).mpr
    have hsq : (house β * Real.sqrt 2) ^ 2 = (1 + Real.sqrt 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    exact (sq_eq_sq₀ (by positivity) (by have := house_nonneg β; positivity)).mp hsq.symm

omit hi hr hb [NumberField K] in
/-- Every element of `ℤ[ζ]` is `a + ζ b` with `a` and `b` in `ℤ[ζ ^ 2]`. -/
private lemma exists_add_mul_of_mem_adjoin {x ζ : K} (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set K)) :
    ∃ a b : K, a ∈ Algebra.adjoin ℤ ({ζ ^ 2} : Set K) ∧
      b ∈ Algebra.adjoin ℤ ({ζ ^ 2} : Set K) ∧ x = a + ζ * b := by
  let S := Algebra.adjoin ℤ ({ζ ^ 2} : Set K)
  have hζ : ζ ^ 2 ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain rfl : x = ζ := h
    exact ⟨0, 1, S.zero_mem, S.one_mem, by ring⟩
  | algebraMap r => exact ⟨_, 0, S.algebraMap_mem r, S.zero_mem, by ring⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hx
    obtain ⟨c, d, hc, hd, rfl⟩ := hy
    exact ⟨_, _, S.add_mem ha hc, S.add_mem hb hd, by ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hx
    obtain ⟨c, d, hc, hd, rfl⟩ := hy
    exact ⟨_, _, S.add_mem (S.mul_mem ha hc) (S.mul_mem hζ (S.mul_mem hb hd)),
      S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc), by ring⟩

omit hi hr hb [NumberField K] in
/-- If `ζ` is an algebraic integer, then so is every element of `ℤ[ζ]`. -/
private lemma isIntegral_of_mem_adjoin {x ζ : K} (hz : IsIntegral ℤ ζ)
    (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set K)) : IsIntegral ℤ x :=
  adjoin_le_integralClosure hz hx

omit hi hr hb in
/-- If `σ ζ = ζ`, then `σ` fixes every element of `ℤ[ζ]`. -/
private lemma map_eq_self_of_mem_adjoin {x ζ : K} {σ : K ≃+* K} (hz : σ ζ = ζ)
    (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set K)) : σ x = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x h => obtain rfl : x = ζ := h; exact hz
  | algebraMap r => simp
  | add _ _ _ _ hx hy => rw [map_add, hx, hy]
  | mul _ _ _ _ hx hy => rw [map_mul, hx, hy]

omit hi hr hb in
/-- If `ζ` is an algebraic integer and `σ ζ = ζ ^ 2`, then every `x` in `ℤ[ζ]` satisfies
`x ^ 2 - σ x = 2 q` for some algebraic integer `q`. -/
private lemma exists_sq_sub_map_eq {x ζ : K} {σ : K ≃+* K} (hz : σ ζ = ζ ^ 2)
    (hiζ : IsIntegral ℤ ζ) (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set K)) :
    ∃ q : K, IsIntegral ℤ q ∧ x ^ 2 - σ x = 2 * q := by
  induction hx using Algebra.adjoin_induction with
  | mem x h => obtain rfl : x = ζ := h; exact ⟨0, isIntegral_zero, by rw [hz]; ring⟩
  | algebraMap r =>
    have he : Even (r ^ 2 - r) := by
      rw [show r ^ 2 - r = (r - 1) * r by ring, Int.even_mul, Int.even_sub]
      simp only [Int.not_even_one, iff_false, Int.not_even_iff_odd]
      exact (Int.even_or_odd r).symm
    obtain ⟨s, hs⟩ := he
    refine ⟨s, isIntegral_intCast s, ?_⟩
    change (r : K) ^ 2 - σ (r : K) = 2 * s
    rw [map_intCast, two_mul]
    exact_mod_cast hs
  | add x y hx hy h₁ h₂ =>
    obtain ⟨a, ha, ea⟩ := h₁
    obtain ⟨b, hb, eb⟩ := h₂
    refine ⟨_, (ha.add hb).add ((isIntegral_of_mem_adjoin hiζ hx).mul
      (isIntegral_of_mem_adjoin hiζ hy)), ?_⟩
    rw [map_add]; linear_combination ea + eb
  | mul x y hx hy h₁ h₂ =>
    obtain ⟨a, ha, ea⟩ := h₁
    obtain ⟨b, hb, eb⟩ := h₂
    have hiσ : IsIntegral ℤ (σ x) := (isIntegral_of_mem_adjoin hiζ hx).map σ.toIntAlgEquiv
    refine ⟨_, (ha.mul ((isIntegral_of_mem_adjoin hiζ hy).pow 2)).add (hiσ.mul hb), ?_⟩
    rw [map_mul]; linear_combination y ^ 2 * ea + σ x * eb

omit hi hr hb in
/-- If `K` is normal over `ℚ`, `ζ` is a primitive `m`-th root of unity with `0 < m` and `j` is
coprime to `m`, then some automorphism `σ` of `K` satisfies `σ ζ = ζ ^ j`. -/
private lemma exists_map_eq_pow [Normal ℚ K] {ζ : K} {m : ℕ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m)
    (j : ℕ) (hj : Nat.Coprime j m) : ∃ σ : K ≃+* K, σ ζ = ζ ^ j := by
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ) (x := ζ ^ j)
    (y := ζ) (Algebra.IsAlgebraic.isAlgebraic ζ) (by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hm,
        Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime _ hj) hm]
      exact minpoly.aeval _ _)
  exact ⟨σ.toRingEquiv, hσ⟩

omit hi hr hb [NumberField K] in
/-- If `m` is odd and `ζ` is a primitive `2 m`-th root of unity, then `ℤ[ζ] ≤ ℤ[ζ ^ 2]`. -/
private lemma adjoin_le_adjoin_sq {m : ℕ} (ho : Odd m) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * m)) :
    Algebra.adjoin ℤ ({ζ} : Set K) ≤ Algebra.adjoin ℤ ({ζ ^ 2} : Set K) := by
  apply Algebra.adjoin_singleton_le
  obtain ⟨k, rfl⟩ := ho
  have hn := (hζ.pow (by omega) (a := 2 * k + 1) (b := 2) (by omega)).eq_neg_one_of_two_right
  have e : ζ = -((ζ ^ 2) ^ (k + 1)) := by
    rw [← pow_mul, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, pow_succ, hn]; ring
  let S := Algebra.adjoin ℤ ({ζ ^ 2} : Set K)
  have h : ζ ^ 2 ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  change ζ ∈ S
  conv_rhs => rw [e]
  exact S.neg_mem (S.pow_mem h _)

include hi hr hb in
/-- Let `β` be an algebraic integer in the maximal real subfield of `K` with
`2 < house β ≤ √(663 / 125)`. Let `K` be normal over `ℚ`, let `ζ` be a primitive `m`-th root of
unity with `m` odd, let `δ ∈ ℤ[ζ]` and let `e = 1` or `e = -1`. If `β ^ 2 = e δ ^ 2`, then
`IsExceptionalHouse (house β)`. -/
private lemma isExceptionalHouse_of_sq_eq [Normal ℚ K] {m : ℕ} (ho : Odd m) {ζ δ : K}
    (hζ : IsPrimitiveRoot ζ m) (had : δ ∈ Algebra.adjoin ℤ ({ζ} : Set K)) (e : K)
    (he : e = 1 ∨ e = -1) (heq : β ^ 2 = e * δ ^ 2) : IsExceptionalHouse (house β) := by
  obtain ⟨σ, hσ⟩ := exists_map_eq_pow ho.pos hζ 2 (Nat.coprime_two_left.mpr ho)
  have hiδ := isIntegral_of_mem_adjoin (hζ.isIntegral ho.pos) had
  obtain ⟨q, hq, eq⟩ := exists_sq_sub_map_eq hσ (hζ.isIntegral ho.pos) had
  have hs : IsIntegral ℤ (σ δ) := hiδ.map σ.toIntAlgEquiv
  apply isExceptionalHouse_of_frobenius hi hr hb σ e he
  rw [heq, map_sub, map_mul, map_pow, map_ofNat, show δ ^ 2 = 2 * q + σ δ by linear_combination eq]
  rcases he with rfl | rfl
  · rw [map_one]
    convert (((hq.mul (hq.add hs)).sub (hiδ.pow 2)).add isIntegral_one) using 1
    linear_combination eq
  · rw [map_neg, map_one]
    convert ((hq.mul (hq.add hs)).add (hiδ.pow 2)) using 1
    linear_combination -eq

omit hi hr hb in
/-- If `K` is normal over `ℚ` and `ζ` is a primitive `m`-th root of unity with `m = 2 k * 2` and
`0 < m`, then some automorphism `σ` of `K` satisfies `σ ζ = -ζ`. -/
private lemma exists_map_eq_neg [Normal ℚ K] {ζ : K} {m k : ℕ} (hm : 0 < m)
    (hζ : IsPrimitiveRoot ζ m) (e : m = 2 * k * 2) :
    ∃ σ : K ≃+* K, σ ζ = -ζ := by
  have h₂ : Nat.Coprime (1 + 2 * k) 2 := Nat.coprime_two_right.mpr ⟨k, by omega⟩
  have hₖ : Nat.Coprime (1 + 2 * k) (2 * k) := Nat.coprime_add_self_left.mpr (by simp)
  obtain ⟨σ, hσ⟩ := exists_map_eq_pow hm hζ (1 + 2 * k) (e.symm ▸ hₖ.mul_right h₂)
  have e₂ := (hζ.pow hm e).eq_neg_one_of_two_right
  exact ⟨σ, by rw [hσ, pow_add, pow_one, e₂]; ring⟩

include hi hr hb in
/-- Let `β` be an algebraic integer in the maximal real subfield of `K` with
`2 < house β ≤ √(663 / 125)`. Let `K` be normal over `ℚ`, let `ζ` be a primitive `4 k`-th root of
unity with `0 < k` and let `b ∈ ℤ[ζ ^ 2]`. If `β = ζ b`, then `IsExceptionalHouse (house β)`. -/
private lemma isExceptionalHouse_of_eq_mul [Normal ℚ K] {k : ℕ} (hk : 0 < k) {ζ b : K}
    (hζ : IsPrimitiveRoot ζ (2 * k * 2)) (hb' : b ∈ Algebra.adjoin ℤ ({ζ ^ 2} : Set K))
    (eβ : β = ζ * b) : IsExceptionalHouse (house β) := by
  have hm : 0 < 2 * k * 2 := by omega
  have hζ₂ := hζ.pow hm (a := 2) (b := 2 * k) (by omega)
  have hζ₄ := hζ₂.pow (by omega) (a := 2) (b := k) rfl
  have hι : (ζ ^ k) ^ 2 = -1 := by
    rw [← pow_mul, mul_comm k 2]; exact (hζ.pow hm rfl).eq_neg_one_of_two_right
  rcases Nat.even_or_odd k with h | h
  · have hc : Nat.Coprime (1 + k) 2 := by
      obtain ⟨t, ht⟩ := h
      exact Nat.coprime_two_right.mpr ⟨t, by omega⟩
    have hc' : Nat.Coprime (1 + k) k := Nat.coprime_add_self_left.mpr (by simp)
    obtain ⟨σ, hσ⟩ := exists_map_eq_pow hm hζ (1 + k) ((hc.mul_right hc').mul_right hc)
    rw [pow_add, pow_one] at hσ
    obtain ⟨c, d, hc₁, hd₁, eb⟩ := exists_add_mul_of_mem_adjoin hb'
    have e₂ : σ (ζ ^ 2) = -(ζ ^ 2) := by rw [map_pow, hσ, mul_pow, hι]; ring
    have e₄ : σ ((ζ ^ 2) ^ 2) = (ζ ^ 2) ^ 2 := by rw [map_pow, e₂]; ring
    apply isExceptionalHouse_of_sq_add_sq hi hr hb σ
    have h₄ := hζ₄.isIntegral hk
    convert (h₄.mul (isIntegral_of_mem_adjoin h₄ hc₁)).mul (isIntegral_of_mem_adjoin h₄ hd₁) using 1
    rw [eβ, eb, map_mul, map_add, map_mul, map_eq_self_of_mem_adjoin e₄ hc₁,
      map_eq_self_of_mem_adjoin e₄ hd₁, e₂, hσ,
      mul_pow (ζ * ζ ^ k), mul_pow ζ (ζ ^ k), hι]
    ring
  · obtain ⟨t, ht⟩ := h
    have hs : ζ ^ (k + 1) ∈ Algebra.adjoin ℤ ({ζ ^ 2} : Set K) := by
      rw [show k + 1 = 2 * (t + 1) by omega, pow_mul]
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _
    apply isExceptionalHouse_of_sq_eq hi hr hb ⟨t, ht⟩ hζ₄ (adjoin_le_adjoin_sq ⟨t, ht⟩ hζ₂
      (Subalgebra.mul_mem _ hs hb')) (-1) (Or.inr rfl)
    rw [eβ, pow_succ ζ k, mul_pow (ζ ^ k * ζ), mul_pow (ζ ^ k), hι]; ring

include hr hb in
/-- Let `β` be an element of the maximal real subfield of `K` with `2 < house β ≤ √(663 / 125)`.
Let `K` be normal over `ℚ` and let `ζ` be a primitive `m`-th root of unity in `K` with `0 < m`. If
`β ∈ ℤ[ζ]`, then `IsExceptionalHouse (house β)`. -/
lemma isExceptionalHouse_of_mem_adjoin [Normal ℚ K] (m : ℕ) (hm : 0 < m) (ζ : K)
    (hζ : IsPrimitiveRoot ζ m) (h : β ∈ Algebra.adjoin ℤ ({ζ} : Set K)) :
    IsExceptionalHouse (house β) := by
  have hi : IsIntegral ℤ β := isIntegral_of_mem_adjoin (hζ.isIntegral hm) h
  induction m using Nat.strong_induction_on generalizing ζ with
  | ind m ih =>
    rcases Nat.even_or_odd m with hev | ho
    · obtain ⟨t, ht⟩ := hev
      have ht' : 0 < t := by omega
      have : NeZero t := ⟨by omega⟩
      have hζ₂ := hζ.pow hm (a := 2) (b := t) (by omega)
      have lower := ih t (by omega) ht' _ hζ₂
      rcases Nat.even_or_odd t with ht₂ | ho
      · obtain ⟨k, hk⟩ := ht₂
        have e : m = 2 * k * 2 := by omega
        obtain ⟨σ, hσ⟩ := exists_map_eq_neg hm hζ e
        obtain ⟨a, b, ha, hb', eβ⟩ := exists_add_mul_of_mem_adjoin h
        have e₂ : σ (ζ ^ 2) = ζ ^ 2 := by rw [map_pow, hσ]; ring
        have es : σ β = a - ζ * b := by
          rw [eβ, map_add, map_mul, hσ, map_eq_self_of_mem_adjoin e₂ ha,
            map_eq_self_of_mem_adjoin e₂ hb']
          ring
        by_cases hp : σ β = β
        · apply lower
          rwa [show β = a by linear_combination (eβ - hp + es) / 2]
        by_cases hn : σ β = -β
        · apply isExceptionalHouse_of_eq_mul hi hr hb (k := k) (by omega) (e ▸ hζ) hb'
          linear_combination (eβ - es + hn) / 2
        refine absurd ?_ (not_isIntegral_add_div_two hi hr hb σ hp hn)
        rw [show (β + σ β) / 2 = a by linear_combination (eβ + es) / 2]
        exact isIntegral_of_mem_adjoin (hζ₂.isIntegral ht') ha
      · apply lower
        exact adjoin_le_adjoin_sq ho (show IsPrimitiveRoot ζ (2 * t) by
          rwa [show 2 * t = m by omega]) h
    · exact isExceptionalHouse_of_sq_eq hi hr hb ho hζ h 1 (Or.inl rfl) (by ring)

end

end MathlibExt.NumberTheory.SmallHouseAboveTwo
