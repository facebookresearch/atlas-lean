/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.KummerCore
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.CyclotomicMatching
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.DecompositionDeterminesPrime
import MathlibExt.RingTheory.Valuation.CommonExtension

/-!
# Additivity of matching Kummer classes

Internal step of the reconstruction in Uchida's theorem. Let `ϕ` be a topological isomorphism of the
absolute Galois groups of two global function fields of equal characteristic that matches the
decomposition groups of the nontrivial valuation subrings of the two separable closures `K₁'` and
`K₂'`, in both directions, and let `ι` be an identification of the roots of unity (`IsRootIso`).
Suppose that matching Kummer classes are compatible with valuations and residues (`IsValCompat`,
`IsResCompat`) and that every nonzero element of `K₁'` has a partner up to a Frobenius twist. Then
`ι c = 1 + ι (c - 1)` for every root of unity `c ≠ 1` of order invertible in `K₁'`, and if `u` and
`1 + u` have partners `y` and `z`, then `z = 1 + y`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve

open scoped Pointwise

-- In prime characteristic `p`, a nonzero sum of two roots of unity of order prime to `p` is again
-- such a root of unity.
private theorem exists_pow_eq_one_add {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {ζ ξ : K} {m n : ℕ} (hm : (m : K) ≠ 0) (hn : (n : K) ≠ 0) (hζ : ζ ^ m = 1) (hξ : ξ ^ n = 1)
    (h0 : ζ + ξ ≠ 0) : ∃ k : ℕ, (k : K) ≠ 0 ∧ (ζ + ξ) ^ k = 1 := by
  have hcop : (m * n).Coprime p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h => ?_)
    rcases (Nat.Prime.dvd_mul hp.out).mp h with h | h
    · exact hm ((CharP.cast_eq_zero_iff K p m).mpr h)
    · exact hn ((CharP.cast_eq_zero_iff K p n).mpr h)
  set r := (m * n).totient
  have hmod : p ^ r ≡ 1 [MOD m * n] := Nat.ModEq.pow_totient hcop.symm
  have hpr : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.out.pos
  have hfix : ∀ {x : K} {d : ℕ}, x ^ d = 1 → d ∣ m * n → x ^ p ^ r = x := by
    intro x d hx hd
    have h1 : p ^ r ≡ 1 [MOD d] := Nat.ModEq.of_dvd hd hmod
    rw [pow_eq_pow_of_modEq h1 hx, pow_one]
  have e : (ζ + ξ) ^ p ^ r = ζ + ξ := by
    rw [add_pow_expChar_pow, hfix hζ (dvd_mul_right m n), hfix hξ (dvd_mul_left n m)]
  refine ⟨p ^ r - 1, ?_, ?_⟩
  · rw [Nat.cast_sub hpr, Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow, zero_sub, Nat.cast_one]
    · exact neg_ne_zero.mpr one_ne_zero
    · intro hr
      have : r ≠ 0 := Nat.totient_pos.mpr (Nat.pos_of_ne_zero fun h0 => by
        rcases Nat.mul_eq_zero.mp h0 with h | h
        · exact hm (by simp [h])
        · exact hn (by simp [h])) |>.ne'
      exact this hr
  · have := e
    rw [← Nat.sub_add_cancel hpr, pow_succ] at this
    exact (mul_eq_right₀ h0).mp this

-- Mathlib's `MulAction.stabilizer_smul_eq_stabilizer_map_conj`, read for decomposition groups.
private theorem mem_decompositionSubgroup_smul_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) (g x : L ≃ₐ[K] L) :
    x ∈ (g • B).decompositionSubgroup K ↔ g⁻¹ * x * g ∈ B.decompositionSubgroup K := by
  change x ∈ MulAction.stabilizer (L ≃ₐ[K] L) (g • B) ↔ _
  simp only [MulAction.stabilizer_smul_eq_stabilizer_map_conj, Subgroup.mem_map_equiv,
    MulAut.conj_symm_apply, ValuationSubring.decompositionSubgroup]

section Valuation

variable {E : Type*} [Field E] (B : ValuationSubring E)

private theorem zero_mem_nonunits : (0 : E) ∈ B.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, map_zero]
  exact zero_lt_one

private theorem inv_mem_nonunits_of_not_mem {x : E} (h : x ∉ B) : x⁻¹ ∈ B.nonunits := by
  rw [← B.valuation_le_one_iff, not_le] at h
  rw [ValuationSubring.mem_nonunits_iff, map_inv₀]
  exact inv_lt_one_of_one_lt₀ h

private theorem pow_mem_nonunits {x : E} (h : x ∈ B.nonunits) {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ B.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at h ⊢
  rw [map_pow]
  exact pow_lt_one₀ zero_le h hn

private theorem mem_nonunits_of_pow_mem_nonunits {x : E} {n : ℕ} (h : x ^ n ∈ B.nonunits) :
    x ∈ B.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, map_pow] at h
  rw [ValuationSubring.mem_nonunits_iff]
  by_contra hx
  push Not at hx
  exact (one_le_pow₀ hx).not_gt h

private theorem pow_not_mem {x : E} (h : x ∉ B) {n : ℕ} (hn : n ≠ 0) : x ^ n ∉ B := by
  rw [← B.valuation_le_one_iff, not_le] at h ⊢
  rw [map_pow]
  exact one_lt_pow₀ h hn

private theorem valuation_eq_one_of_pow_eq_one {x : E} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = 1) :
    B.valuation x = 1 := by
  have h' : B.valuation x ^ n = 1 := by rw [← map_pow, h, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le hn).mp h'

private theorem valuation_eq_one_of_sub_mem_nonunits {x y : E} (hy : B.valuation y = 1)
    (h : x - y ∈ B.nonunits) : B.valuation x = 1 :=
  (B.valuation.map_eq_of_sub_lt (by rw [hy]; exact B.mem_nonunits_iff.mp h)).trans hy

private theorem div_sub_one_mem_nonunits {x y : E} (hx : x - 1 ∈ B.nonunits)
    (hy : y - 1 ∈ B.nonunits) : x / y - 1 ∈ B.nonunits := by
  have hvy : B.valuation y = 1 := valuation_eq_one_of_sub_mem_nonunits B (map_one _) hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvy
    exact zero_ne_one hvy
  have e : x / y - 1 = ((x - 1) - (y - 1)) / y := by field_simp; ring
  rw [e, ValuationSubring.mem_nonunits_iff, map_div₀, hvy, div_one]
  exact B.mem_nonunits_iff.mp (B.nonunits.sub_mem hx hy)

private theorem inv_one_add_mem {x : E} (h : x ∈ B.nonunits) : (1 + x)⁻¹ ∈ B := by
  rw [← B.valuation_le_one_iff, map_inv₀,
    B.valuation.map_one_add_of_lt (B.mem_nonunits_iff.mp h), inv_one]

private theorem inv_one_add_mem_nonunits {x : E} (h : x ∉ B) : (1 + x)⁻¹ ∈ B.nonunits := by
  rw [← B.valuation_le_one_iff, not_le] at h
  rw [ValuationSubring.mem_nonunits_iff, map_inv₀,
    B.valuation.map_add_eq_of_lt_right (by rw [map_one]; exact h)]
  exact inv_lt_one_of_one_lt₀ h

-- For `n ≠ 0` a unit of `B`, two `n`-th roots of unity congruent modulo the maximal ideal of `B`
-- are equal.
theorem eq_of_pow_eq_one_of_sub_mem_nonunits {n : ℕ} (hn : n ≠ 0)
    (hnB : (n : E) ∉ B.nonunits) {ζ ξ : E} (hζ : ζ ^ n = 1) (hξ : ξ ^ n = 1)
    (h : ζ - ξ ∈ B.nonunits) : ζ = ξ := by
  have hζB := mem_valuationSubring_of_pow_eq_one B hn hζ
  have hξB := mem_valuationSubring_of_pow_eq_one B hn hξ
  have := eq_of_pow_eq_one_of_residue_eq hn hnB (ζ := ⟨ζ, hζB⟩) (ξ := ⟨ξ, hξB⟩)
    (Subtype.ext (by simpa using hζ)) (Subtype.ext (by simpa using hξ)) (by
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        ← ValuationSubring.coe_mem_nonunits_iff]
      exact h)
  exact congrArg Subtype.val this

end Valuation

section Places

private theorem mem_nonunits_of_ord_pos {F X : Type*} [Field F] [Field X] [Algebra F X]
    {v : Place F X} {f : X} (h : 0 < v.ord f) : f ∈ v.toValuationSubring.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or]
  right
  intro hinv
  have := v.ord_nonneg_of_mem hinv
  rw [v.ord_inv] at this
  omega

private theorem ord_pos_of_mem_nonunits {F X : Type*} [Field F] [Field X] [Algebra F X]
    {v : Place F X} {f : X} (hf : f ≠ 0) (h : f ∈ v.toValuationSubring.nonunits) :
    0 < v.ord f := by
  rw [ValuationSubring.mem_nonunits_iff_or] at h
  rcases h with h | h
  · exact absurd h hf
  · by_contra hle
    push Not at hle
    apply h
    apply v.mem_of_ord_nonneg (inv_ne_zero hf)
    rw [v.ord_inv]
    omega

variable (F X : Type*) [Field F] [Finite F] [Field X] [Algebra F X] [Algebra.EssFiniteType F X]
  [IsCurveOver F X]

-- For a place `P` and a finite set `S` of places not containing `P`, some function has a pole at
-- `P`, no other pole, and a zero at every place of `S`.
private theorem exists_pole_zeros (P : Place F X) (S : Finset (Place F X)) (hPS : P ∉ S) :
    ∃ a : X, a ∉ P.toValuationSubring ∧ (∀ v, v ≠ P → a ∈ v.toValuationSubring) ∧
      ∀ v ∈ S, a ∈ v.toValuationSubring.nonunits := by
  classical
  obtain ⟨γ, hγ⟩ := exists_degree_sub_ell_le F X
  set E : Divisor F X := ∑ v ∈ S, Finsupp.single v 1 with hE
  have hEv : ∀ v, E v = if v ∈ S then 1 else 0 := by
    intro v
    simp [hE, Finset.sum_apply', Finsupp.single_apply]
  set n : ℕ := (γ + Divisor.degree E + ell (0 : Divisor F X) + 1).toNat with hn
  set D : Divisor F X := Finsupp.single P (n : ℤ) - E with hD
  have hP1 : (1 : ℤ) ≤ P.deg := by exact_mod_cast IsCurveOver.one_le_deg P
  have hell : ell (0 : Divisor F X) < ell D := by
    have h1 := hγ D
    rw [hD, map_sub, Divisor.degree_single] at h1
    have h2 : γ + Divisor.degree E + ell (0 : Divisor F X) + 1 ≤ (n : ℤ) := Int.self_le_toNat _
    have h3 : (n : ℤ) ≤ n * P.deg := le_mul_of_one_le_right (Int.natCast_nonneg n) hP1
    have : (ell (0 : Divisor F X) : ℤ) < ell D := by linarith
    exact_mod_cast this
  obtain ⟨a, haD, ha0⟩ : ∃ a ∈ LSpace D, a ∉ LSpace (0 : Divisor F X) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hfD, hcD⟩ := natCard_lSpace F X D
    obtain ⟨hf0, hc0⟩ := natCard_lSpace F X (0 : Divisor F X)
    have hle : Nat.card (LSpace D) ≤ Nat.card (LSpace (0 : Divisor F X)) :=
      Nat.card_le_card_of_injective
        (fun f : LSpace D => (⟨f, hcon f f.2⟩ : LSpace (0 : Divisor F X)))
        fun f f' h => by
          have h' := congrArg Subtype.val h
          exact Subtype.ext h'
    rw [hcD, hc0] at hle
    have hq : 1 < Nat.card F := Finite.one_lt_card
    have := (Nat.pow_le_pow_iff_right hq).mp hle
    omega
  have ha : a ≠ 0 := fun h => ha0 (h ▸ zero_mem _)
  have hord := (mem_lSpace_iff_ord.mp haD).resolve_left ha
  have hDv : ∀ v, v ≠ P → D v = -(if v ∈ S then 1 else 0) := by
    intro v hv
    rw [hD, Finsupp.sub_apply, Finsupp.single_eq_of_ne hv, hEv, zero_sub]
  refine ⟨a, fun haP => ?_, fun v hv => ?_, fun v hvS => ?_⟩
  · apply ha0
    refine mem_lSpace_iff_ord.mpr (Or.inr fun v => ?_)
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero]
    by_cases hv : v = P
    · rw [hv]
      exact P.ord_nonneg_of_mem haP
    · have := hord v
      rw [hDv v hv] at this
      split_ifs at this <;> linarith
  · refine v.mem_of_ord_nonneg ha ?_
    have := hord v
    rw [hDv v hv] at this
    split_ifs at this <;> linarith
  · have hv : v ≠ P := fun h => hPS (h ▸ hvS)
    have h1 := hord v
    rw [hDv v hv] at h1
    simp only [hvS, ↓reduceIte] at h1
    exact mem_nonunits_of_ord_pos (by linarith)

end Places

section FixedField

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsSepClosure K K']

omit [IsSepClosure K K'] in
-- The separable closure of a global function field has a nontrivial valuation subring.
theorem exists_valuationSubring_ne_top (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] : ∃ A : ValuationSubring K', A ≠ ⊤ := by
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨-, ⟨v⟩⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := K)
  obtain ⟨A, hAv⟩ := v.toValuationSubring.exists_comap_eq (algebraMap _ K')
  refine ⟨A, ?_⟩
  rintro rfl
  apply v.ne_top'
  rw [← hAv]
  ext x
  simp

-- A valuation subring above a place is nontrivial.
theorem ne_top_of_comap_eq {L : Type*} [Field L] [Algebra L K'] {F : Type*} [Field F]
    [Algebra F L] (v : Place F L) {B : ValuationSubring K'}
    (hB : B.comap (algebraMap L K') = v.toValuationSubring) : B ≠ ⊤ := by
  rintro rfl
  apply v.ne_top'
  rw [← hB]
  ext x
  simp

-- An element fixed by an open subgroup that lies in every nontrivial valuation subring of the
-- separable closure and in the maximal ideal of one of them is zero.
private theorem eq_zero_of_forall_mem (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] {V : Subgroup Gal(K'/K)} (hV : IsOpen (V : Set Gal(K'/K))) {w : K'}
    (hw : ∀ g ∈ V, g w = w) (h : ∀ B : ValuationSubring K', B ≠ ⊤ → w ∈ B)
    {B₀ : ValuationSubring K'} (hB₀ : B₀ ≠ ⊤) (h₀ : w ∈ B₀.nonunits) : w = 0 := by
  classical
  have : IsGalois K K' := IsSepClosure.isGalois
  set L := IntermediateField.fixedField V
  have hLfix : L.fixingSubgroup = V :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨V, Subgroup.isClosed_of_isOpen _ hV⟩
  have : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).mp (hLfix ▸ hV)
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra (RatFunc F) L := ((algebraMap K L).comp (algebraMap (RatFunc F) K)).toAlgebra
  have : IsScalarTower (RatFunc F) K L := IsScalarTower.of_algebraMap_eq' rfl
  have : FunctionField F L := Module.Finite.trans K L
  let : Algebra F L := ((algebraMap (RatFunc F) L).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := L)
  set w' : L := ⟨w, (IntermediateField.mem_fixedField_iff _ _).mpr hw⟩
  suffices hw' : w' = 0 from congrArg Subtype.val hw'
  have hL : w' ∈ LSpace (0 : Divisor F L) := by
    refine mem_lSpace_iff_ord.mpr (Or.inr fun v => ?_)
    obtain ⟨B, hB⟩ := v.toValuationSubring.exists_comap_eq (algebraMap _ K')
    have hv : w' ∈ v.toValuationSubring := by
      rw [← hB]
      exact h B (ne_top_of_comap_eq v hB)
    simpa using v.ord_nonneg_of_mem hv
  exact eq_zero_of_mem_lSpace_zero_of_mem_nonunits F hL
    (placeOfValuationSubring (F := F) (B₀.comap (algebraMap L K'))
      (comap_ne_top_of_ne_top B₀ hB₀))
    ((mem_nonunits_comap_iff (algebraMap L K') B₀ w').mpr h₀)

-- An element fixed by an open subgroup and outside one nontrivial valuation subring of the
-- separable closure lies in the maximal ideal of another one.
private theorem exists_mem_nonunits (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] {V : Subgroup Gal(K'/K)} (hV : IsOpen (V : Set Gal(K'/K))) {w : K'}
    (hw : ∀ g ∈ V, g w = w) {B₀ : ValuationSubring K'} (hB₀ : B₀ ≠ ⊤) (hwB₀ : w ∉ B₀) :
    ∃ B : ValuationSubring K', B ≠ ⊤ ∧ w ∈ B.nonunits := by
  by_contra hcon
  push Not at hcon
  have hw0 : w ≠ 0 := fun h => hwB₀ (h ▸ zero_mem B₀)
  have hinv : ∀ g ∈ V, g w⁻¹ = w⁻¹ := fun g hg => by rw [map_inv₀, hw g hg]
  refine inv_ne_zero hw0 (eq_zero_of_forall_mem F hV hinv (fun B hB => ?_) hB₀
    (inv_mem_nonunits_of_not_mem _ hwB₀))
  have := hcon B hB
  rw [ValuationSubring.mem_nonunits_iff_or] at this
  push Not at this
  exact this.2

-- A nonzero element fixed by an open subgroup that is a unit of every nontrivial valuation subring
-- of the separable closure not agreeing with a nontrivial `B₀` on the fixed field lies in every
-- nontrivial valuation subring.
private theorem forall_mem_of_valuation_eq_one (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] {V : Subgroup Gal(K'/K)}
    (hV : IsOpen (V : Set Gal(K'/K))) {w : K'} (hw : ∀ g ∈ V, g w = w) (hw0 : w ≠ 0)
    {B₀ : ValuationSubring K'} (hB₀ : B₀ ≠ ⊤)
    (h : ∀ B : ValuationSubring K', B ≠ ⊤ →
      (¬ ∀ x, (∀ g ∈ V, g x = x) → (x ∈ B ↔ x ∈ B₀)) → B.valuation w = 1) :
    ∀ B : ValuationSubring K', B ≠ ⊤ → w ∈ B := by
  have hinv : ∀ g ∈ V, g w⁻¹ = w⁻¹ := fun g hg => by rw [map_inv₀, hw g hg]
  have hcase : ∀ x : K', (∀ g ∈ V, g x = x) → x ∈ B₀ → ∀ B : ValuationSubring K', B ≠ ⊤ →
      (B.valuation w = 1 → x ∈ B) → x ∈ B := by
    intro x hx hxB₀ B hB hw1
    by_cases hag : ∀ y, (∀ g ∈ V, g y = y) → (y ∈ B ↔ y ∈ B₀)
    · exact (hag x hx).mpr hxB₀
    · exact hw1 (h B hB hag)
  have hwB₀ : w ∈ B₀ := by
    by_contra hwB₀
    have hn : w⁻¹ ∈ B₀.nonunits := inv_mem_nonunits_of_not_mem _ hwB₀
    refine inv_ne_zero hw0 (eq_zero_of_forall_mem F hV hinv (fun B hB => hcase _ hinv
      (B₀.nonunits_subset hn) B hB fun h1 => ?_) hB₀ hn)
    rw [← B.valuation_le_one_iff, map_inv₀, h1, inv_one]
  exact fun B hB => hcase w hw hwB₀ B hB fun h1 => (B.valuation_le_one_iff w).mp h1.le

-- Some element fixed by an open subgroup lies outside a given nontrivial valuation subring `A₀` of
-- the separable closure and in every nontrivial valuation subring not agreeing with `A₀` on the
-- fixed field.
private theorem exists_single_pole (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] {V : Subgroup Gal(K'/K)} (hV : IsOpen (V : Set Gal(K'/K)))
    {A₀ : ValuationSubring K'} (hA₀ : A₀ ≠ ⊤) :
    ∃ g : K', (∀ σ ∈ V, σ g = g) ∧ g ∉ A₀ ∧ ∀ A : ValuationSubring K', A ≠ ⊤ →
      (¬ ∀ x, (∀ σ ∈ V, σ x = x) → (x ∈ A ↔ x ∈ A₀)) → g ∈ A := by
  classical
  have : IsGalois K K' := IsSepClosure.isGalois
  set L := IntermediateField.fixedField V
  have hLfix : L.fixingSubgroup = V :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨V, Subgroup.isClosed_of_isOpen _ hV⟩
  have : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).mp (hLfix ▸ hV)
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra (RatFunc F) L := ((algebraMap K L).comp (algebraMap (RatFunc F) K)).toAlgebra
  have : IsScalarTower (RatFunc F) K L := IsScalarTower.of_algebraMap_eq' rfl
  have : FunctionField F L := Module.Finite.trans K L
  let : Algebra F L := ((algebraMap (RatFunc F) L).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := L)
  have := essFiniteType_of_functionField F L
  set P := placeOfValuationSubring (F := F) (A₀.comap (algebraMap L K'))
    (comap_ne_top_of_ne_top A₀ hA₀)
  obtain ⟨a, haP, ha, -⟩ := exists_pole_zeros F L P ∅ (Finset.notMem_empty P)
  refine ⟨a, fun σ hσ => (IntermediateField.mem_fixedField_iff _ _).mp a.2 σ hσ, haP,
    fun A hA hnot => ?_⟩
  set v := placeOfValuationSubring (F := F) (A.comap (algebraMap L K'))
    (comap_ne_top_of_ne_top A hA)
  have hv : v ≠ P := by
    intro hvP
    apply hnot
    intro x hx
    have hxL : x ∈ L := (IntermediateField.mem_fixedField_iff _ _).mpr hx
    exact SetLike.ext_iff.mp (congrArg Place.toValuationSubring hvP) ⟨x, hxL⟩
  exact ha v hv

-- An element fixed by an open subgroup that lies in the maximal ideal of every nontrivial valuation
-- subring of the separable closure containing a fixed nonzero element `y` is zero.
private theorem eq_zero_of_forall_mem_nonunits (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] {V : Subgroup Gal(K'/K)}
    (hV : IsOpen (V : Set Gal(K'/K))) {w y : K'} (hw : ∀ g ∈ V, g w = w)
    (hy : ∀ g ∈ V, g y = y) (hy0 : y ≠ 0)
    (h : ∀ B : ValuationSubring K', B ≠ ⊤ → y ∈ B → w ∈ B.nonunits) : w = 0 := by
  classical
  have : IsGalois K K' := IsSepClosure.isGalois
  set L := IntermediateField.fixedField V
  have hLfix : L.fixingSubgroup = V :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨V, Subgroup.isClosed_of_isOpen _ hV⟩
  have : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).mp (hLfix ▸ hV)
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra (RatFunc F) L := ((algebraMap K L).comp (algebraMap (RatFunc F) K)).toAlgebra
  have : IsScalarTower (RatFunc F) K L := IsScalarTower.of_algebraMap_eq' rfl
  have : FunctionField F L := Module.Finite.trans K L
  let : Algebra F L := ((algebraMap (RatFunc F) L).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := L)
  have := essFiniteType_of_functionField F L
  set w' : L := ⟨w, (IntermediateField.mem_fixedField_iff _ _).mpr hw⟩
  set y' : L := ⟨y, (IntermediateField.mem_fixedField_iff _ _).mpr hy⟩
  suffices hw' : w' = 0 from congrArg Subtype.val hw'
  by_contra hw0
  have hy0' : y' ≠ 0 := fun h0 => hy0 (congrArg Subtype.val h0)
  have hsub : (Set.univ : Set (Place F L)) ⊆
      ((divOf F y').support : Set (Place F L)) ∪ ((divOf F w').support : Set (Place F L)) := by
    intro v _
    obtain ⟨B, hB⟩ := v.toValuationSubring.exists_comap_eq (algebraMap _ K')
    by_cases hyv : y' ∈ v.toValuationSubring
    · right
      have hwB : w ∈ B.nonunits := h B (ne_top_of_comap_eq v hB) (by rw [← hB] at hyv; exact hyv)
      have hwv : w' ∈ v.toValuationSubring.nonunits := by
        rw [← hB]
        exact (mem_nonunits_comap_iff (algebraMap L K') B w').mpr hwB
      rw [Finset.mem_coe, Finsupp.mem_support_iff, divOf_apply]
      exact (ord_pos_of_mem_nonunits hw0 hwv).ne'
    · left
      rw [Finset.mem_coe, Finsupp.mem_support_iff, divOf_apply]
      intro h0
      exact hyv (v.mem_of_ord_nonneg hy0' h0.ge)
  exact (Set.infinite_univ_iff.mpr (infinite_place F L))
    (((Finset.finite_toSet _).union (Finset.finite_toSet _)).subset hsub)

-- For a nontrivial valuation subring `A` of the separable closure `K'` of a global function field,
-- every unit of `A` is congruent modulo the maximal ideal to some `ζ` with `ζ ^ n = 1` for an `n`
-- nonzero in `K'`.
theorem exists_pow_eq_one_sub_mem_nonunits (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤) {x : K'}
    (hx : x ∈ A) (hxn : x ∉ A.nonunits) :
    ∃ (ζ : K') (n : ℕ), (n : K') ≠ 0 ∧ ζ ^ n = 1 ∧ x - ζ ∈ A.nonunits := by
  have hres : IsLocalRing.residue A ⟨x, hx⟩ ≠ 0 := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
    exact hxn
  obtain ⟨ζ, n, hn, hnA, hζ, hζx⟩ := exists_pow_eq_one_residue_eq (F := F) (K := K) A hA _ hres
  refine ⟨ζ, n, fun h0 => hnA (by rw [h0]; exact zero_mem_nonunits A),
    by exact_mod_cast congrArg Subtype.val hζ, ?_⟩
  have hm : (⟨x, hx⟩ - ζ : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hζx, sub_self]
  exact ValuationSubring.coe_mem_nonunits_iff.mpr hm

end FixedField

section Correspondence

variable {F₁ F₂ K₁ K₂ K₁' K₂' : Type*} [Field F₁] [Field F₂] [Finite F₁] [Finite F₂]
    [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂']

include F₁ F₂ in
-- Let `A₁`, `B₁` and `B₂` be nontrivial, and let `ϕ` map the decomposition groups of `A₁` and `A₂`
-- onto those of `B₁` and `B₂`. If `A₁` and `A₂` agree on the fixed field of an open subgroup `U`,
-- then `u • A₁ = A₂` and `B₂ = ϕ u • B₁` for some `u ∈ U`.
theorem exists_smul_eq_of_agree (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) {U : Subgroup Gal(K₁'/K₁)}
    (hU : IsOpen (U : Set Gal(K₁'/K₁))) {A₁ A₂ : ValuationSubring K₁'}
    {B₁ B₂ : ValuationSubring K₂'} (hA₁ : A₁ ≠ ⊤) (hB₁ : B₁ ≠ ⊤) (hB₂ : B₂ ≠ ⊤)
    (h₁ : (A₁.decompositionSubgroup K₁).map ϕ.toMonoidHom = B₁.decompositionSubgroup K₂)
    (h₂ : (A₂.decompositionSubgroup K₁).map ϕ.toMonoidHom = B₂.decompositionSubgroup K₂)
    (hA : ∀ x, (∀ g ∈ U, g x = x) → (x ∈ A₁ ↔ x ∈ A₂)) :
    ∃ u ∈ U, u • A₁ = A₂ ∧ B₂ = ϕ u • B₁ := by
  classical
  have : IsGalois K₁ K₁' := IsSepClosure.isGalois
  set L := IntermediateField.fixedField U
  have hLfix : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, Subgroup.isClosed_of_isOpen _ hU⟩
  obtain ⟨u, huL, hu⟩ := exists_fixing_smul_eq F₁ L A₁ A₂ hA₁
    fun x hx => hA x ((IntermediateField.mem_fixedField_iff _ _).mp hx)
  have huU : u ∈ U := by
    rw [← hLfix]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr huL
  have hne : ϕ u • B₁ ≠ ⊤ := by
    intro htop
    apply hB₁
    rw [eq_top_iff]
    intro x _
    rw [← ValuationSubring.smul_mem_pointwise_smul_iff (g := ϕ u), htop]
    exact ValuationSubring.mem_top _
  refine ⟨u, huU, hu, ?_⟩
  refine eq_of_decompositionSubgroup_le (F := F₂) (K := K₂) B₂ (ϕ u • B₁) hB₂ hne (le_of_eq ?_)
  ext y
  rw [mem_decompositionSubgroup_smul_iff, ← h₂, ← h₁, Subgroup.mem_map_equiv,
    Subgroup.mem_map_equiv, ← hu, mem_decompositionSubgroup_smul_iff]
  simp [map_mul, map_inv]

include F₁ F₂ in
-- Under the hypotheses of `exists_smul_eq_of_agree`, `B₁` and `B₂` agree on the fixed field of
-- `ϕ U`.
theorem agree_of_agree (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) {U : Subgroup Gal(K₁'/K₁)}
    (hU : IsOpen (U : Set Gal(K₁'/K₁))) {A₁ A₂ : ValuationSubring K₁'}
    {B₁ B₂ : ValuationSubring K₂'} (hA₁ : A₁ ≠ ⊤) (hB₁ : B₁ ≠ ⊤) (hB₂ : B₂ ≠ ⊤)
    (h₁ : (A₁.decompositionSubgroup K₁).map ϕ.toMonoidHom = B₁.decompositionSubgroup K₂)
    (h₂ : (A₂.decompositionSubgroup K₁).map ϕ.toMonoidHom = B₂.decompositionSubgroup K₂)
    (hA : ∀ x, (∀ g ∈ U, g x = x) → (x ∈ A₁ ↔ x ∈ A₂)) :
    ∀ y, (∀ h ∈ U.map ϕ.toMonoidHom, h y = y) → (y ∈ B₁ ↔ y ∈ B₂) := by
  obtain ⟨u, huU, -, hB⟩ := exists_smul_eq_of_agree (F₁ := F₁) (F₂ := F₂) ϕ hU hA₁ hB₁ hB₂ h₁
    h₂ hA
  intro y hy
  rw [hB, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  have : (ϕ u)⁻¹ y = y := by
    rw [← map_inv]
    exact hy _ (Subgroup.mem_map_of_mem _ (U.inv_mem huU))
  change y ∈ B₁ ↔ (ϕ u)⁻¹ y ∈ B₁
  rw [this]

private theorem exists_neg_one_pow {K : Type*} [Field K] :
    ∃ m : ℕ, (m : K) ≠ 0 ∧ (-1 : K) ^ m = 1 := by
  by_cases h2 : ((2 : ℕ) : K) = 0
  · refine ⟨1, by simp, ?_⟩
    rw [pow_one]
    push_cast at h2
    linear_combination (-1 : K) * h2
  · exact ⟨2, h2, by norm_num⟩

omit [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂'] in
private theorem rootIso_neg_one {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} {ι : K₁' → K₂'}
    (hι : IsRootIso ϕ ι) {p : ℕ} [CharP K₁' p] [CharP K₂' p] : ι (-1) = -1 := by
  by_cases h2 : ((2 : ℕ) : K₁') = 0
  · have h2' : ((2 : ℕ) : K₂') = 0 := by
      rw [CharP.cast_eq_zero_iff K₂' p]
      exact (CharP.cast_eq_zero_iff K₁' p 2).mp h2
    push_cast at h2 h2'
    have e1 : (-1 : K₁') = 1 := by linear_combination (-1 : K₁') * h2
    have e2 : (-1 : K₂') = 1 := by linear_combination (-1 : K₂') * h2'
    rw [e1, e2, hι.map_one]
  · have hsq : ((-1 : K₁')) ^ 2 = 1 := by norm_num
    have h1 : ι (-1) * ι (-1) = 1 := by
      rw [← sq, ← hι.map_pow h2 hsq 2, hsq, hι.map_one]
    rcases mul_self_eq_one_iff.mp h1 with h | h
    · exfalso
      have := hι.injective h2 hsq (one_pow 2) (by rw [h, hι.map_one])
      apply h2
      push_cast
      linear_combination -this
    · exact h

omit [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂'] in
-- Matching Kummer classes are compatible with inverses.
theorem KRel.inv {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} {ι : K₁' → K₂'}
    (hι : IsRootIso ϕ ι) {x : K₁'} {y : K₂'} (h : KRel ϕ ι x y) : KRel ϕ ι x⁻¹ y⁻¹ := by
  obtain ⟨hx, hy, U, hU, hUx, hUy, hK⟩ := h
  refine ⟨inv_ne_zero hx, inv_ne_zero hy, U, hU, fun g hg => by rw [map_inv₀, hUx g hg],
    fun g hg => by rw [map_inv₀, hUy g hg], fun m hm α hα => ?_⟩
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hα' : α⁻¹ ^ m = x := by rw [inv_pow, hα, inv_inv]
  obtain ⟨β, hβ, hβU⟩ := hK m hm α⁻¹ hα'
  refine ⟨β⁻¹, by rw [inv_pow, hβ], fun g hg => ?_⟩
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hm0] at hα
    exact inv_ne_zero hx hα.symm
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hm0] at hβ
    exact hy hβ.symm
  have hr : (g α⁻¹ / α⁻¹) ^ m = 1 := KRel.root_pow_eq_one hx hα' (hUx g hg)
  have hgα : g α ≠ 0 := (map_ne_zero g).mpr hα0
  have e : g α / α = 1 / (g α⁻¹ / α⁻¹) := by
    rw [map_inv₀]
    field_simp
  have hgβ : ϕ g β ≠ 0 := (map_ne_zero _).mpr hβ0
  rw [e, hι.map_div hm (one_pow m) hr, hι.map_one, hβU g hg, map_inv₀]
  field_simp

include F₂ in
omit [IsSepClosure K₁ K₁'] in
private theorem KRel.fixed [IsSepClosed K₁'] {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)}
    {ι : K₁' → K₂'} (hι : IsRootIso ϕ ι) (he : IsHomeomorph ϕ)
    (hm12 : ∀ m : ℕ, (m : K₂') ≠ 0 → (m : K₁') ≠ 0) {x : K₁'} {y : K₂'} (h : KRel ϕ ι x y)
    {U : Subgroup Gal(K₁'/K₁)} (hU : ∀ g ∈ U, g x = x) : ∀ g ∈ U, ϕ g y = y := fun g hg => by
  have h' := KRel.smul hι h g
  rw [hU g hg] at h'
  exact (KRel.uniq F₂ he hm12 h h').symm

-- Additivity of `ι`. Let the topological isomorphism `ϕ` match the decomposition groups of the
-- nontrivial valuation subrings of `K₁'` and `K₂'` in both directions, for `K₁` and `K₂` of equal
-- characteristic. If matching Kummer classes are compatible with valuations and residues and every
-- nonzero element of `K₁'` has a partner up to a Frobenius twist, then `ι c = 1 + ι (c - 1)` for
-- every root of unity `c ≠ 1` of order invertible in `K₁'`.
private theorem rootIso_eq_one_add (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (he : IsHomeomorph ϕ)
    (hD : ∀ A : ValuationSubring K₁', A ≠ ⊤ → ∃ B : ValuationSubring K₂', B ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hD' : ∀ B : ValuationSubring K₂', B ≠ ⊤ → ∃ A : ValuationSubring K₁', A ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hp : ringChar F₁ = ringChar F₂) {ι : K₁' → K₂'} (hι : IsRootIso ϕ ι)
    (hval : IsValCompat ϕ ι) (hres : IsResCompat ϕ ι)
    (hex : ∀ x : K₁', x ≠ 0 → ∃ (N : ℕ) (y : K₂'), KRel ϕ ι (x ^ ringChar F₁ ^ N) y)
    {m : ℕ} (hm : (m : K₁') ≠ 0) {c : K₁'} (hc : c ^ m = 1) (hc1 : c ≠ 1) :
    ι c = 1 + ι (c - 1) := by
  classical
  set p := ringChar F₁
  have : Fact p.Prime := ⟨CharP.char_is_prime F₁ p⟩
  have : CharP (RatFunc F₁) p :=
    charP_of_injective_algebraMap (algebraMap F₁ (RatFunc F₁)).injective p
  have : CharP K₁ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₁) K₁).injective p
  have : CharP K₁' p := charP_of_injective_algebraMap (algebraMap K₁ K₁').injective p
  have : CharP F₂ p := hp ▸ ringChar.charP F₂
  have : CharP (RatFunc F₂) p :=
    charP_of_injective_algebraMap (algebraMap F₂ (RatFunc F₂)).injective p
  have : CharP K₂ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₂) K₂).injective p
  have : CharP K₂' p := charP_of_injective_algebraMap (algebraMap K₂ K₂').injective p
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have : IsSepClosed K₂' := IsSepClosure.sep_closed K₂
  have hm12 : ∀ m : ℕ, (m : K₂') ≠ 0 → (m : K₁') ≠ 0 := fun m hm h0 =>
    hm ((CharP.cast_eq_zero_iff K₂' p m).mpr ((CharP.cast_eq_zero_iff K₁' p m).mp h0))
  have hm21 : ∀ m : ℕ, (m : K₁') ≠ 0 → (m : K₂') ≠ 0 := fun m hm h0 =>
    hm ((CharP.cast_eq_zero_iff K₁' p m).mpr ((CharP.cast_eq_zero_iff K₂' p m).mp h0))
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hone : ((1 : ℕ) : K₁') ≠ 0 := by simp
  have hι1 := hι.map_one
  -- the open subgroup fixing `c`
  set U₀ : Subgroup Gal(K₁'/K₁) := MulAction.stabilizer Gal(K₁'/K₁) c
  have hU₀ : IsOpen (U₀ : Set Gal(K₁'/K₁)) := stabilizer_isOpen_of_isIntegral c
  have hcU : ∀ σ ∈ U₀, σ c = c := fun _ hσ => hσ
  -- a function `g` with a single pole, and zeros of `g` and of `g - c⁻¹`
  obtain ⟨A_P, hA_P⟩ := exists_valuationSubring_ne_top (K := K₁) (K' := K₁') F₁
  obtain ⟨g, hgU, hgP, hgA⟩ := exists_single_pole F₁ hU₀ hA_P
  have hg0 : g ≠ 0 := fun h => hgP (h ▸ zero_mem A_P)
  have hc0 : c ≠ 0 :=
    ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hc.trans_ne one_ne_zero)
  have hcinv : c⁻¹ ^ m = 1 := by rw [inv_pow, hc, inv_one]
  obtain ⟨A₁, hA₁, hgA₁⟩ := exists_mem_nonunits F₁ hU₀ hgU hA_P hgP
  obtain ⟨A₀, hA₀, hgA₀⟩ := exists_mem_nonunits F₁ hU₀ (w := g - c⁻¹)
    (fun σ hσ => by rw [map_sub, map_inv₀, hgU σ hσ, hcU σ hσ]) hA_P
    (fun h => hgP (by
      have := add_mem h (mem_valuationSubring_of_pow_eq_one A_P hm0 hcinv)
      rwa [sub_add_cancel] at this))
  -- partners of a Frobenius twist `F` of `g⁻¹` and of `F - 1`
  have hf0 : g⁻¹ ≠ 0 := inv_ne_zero hg0
  have hf1 : g⁻¹ - 1 ≠ 0 := by
    intro h
    have : g = 1 := by rw [← inv_inv g, sub_eq_zero.mp h, inv_one]
    exact hgP (this ▸ one_mem A_P)
  obtain ⟨N₁, z₁, hz₁⟩ := hex g⁻¹ hf0
  obtain ⟨N₂, t₁, ht₁⟩ := hex (g⁻¹ - 1) hf1
  set N := N₁ + N₂ with hNdef
  set F := g⁻¹ ^ p ^ N with hFdef
  have hz : KRel ϕ ι F (z₁ ^ p ^ N₂) := by
    have := KRel.pow hι hz₁ (p ^ N₂)
    rwa [← pow_mul, ← pow_add] at this
  have ht : KRel ϕ ι (F - 1) (t₁ ^ p ^ N₁) := by
    have := KRel.pow hι ht₁ (p ^ N₁)
    rwa [← pow_mul, ← pow_add, add_comm N₂ N₁, sub_pow_expChar_pow, one_pow] at this
  set z := z₁ ^ p ^ N₂ with hzdef
  set t' := t₁ ^ p ^ N₁ with ht'def
  have hz0 : z ≠ 0 := hz.2.1
  have ht'0 : t' ≠ 0 := ht.2.1
  have hFU : ∀ σ ∈ U₀, σ F = F := fun σ hσ => by rw [hFdef, map_pow, map_inv₀, hgU σ hσ]
  have hF1U : ∀ σ ∈ U₀, σ (F - 1) = F - 1 := fun σ hσ => by rw [map_sub, map_one, hFU σ hσ]
  have hzU := KRel.fixed (F₂ := F₂) hι he hm12 hz hFU
  have htU := KRel.fixed (F₂ := F₂) hι he hm12 ht hF1U
  set V := U₀.map ϕ.toMonoidHom with hVdef
  have hV : IsOpen (V : Set Gal(K₂'/K₂)) := by
    rw [hVdef, Subgroup.coe_map]
    exact he.isOpenMap _ hU₀
  have hVfix : ∀ {w : K₂'}, (∀ σ ∈ U₀, ϕ σ w = w) → ∀ h ∈ V, h w = w := fun hw h hh => by
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hh
    exact hw σ hσ
  have hpN : p ^ N ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  -- local behaviour of `F`
  have hFnu : ∀ A : ValuationSubring K₁', g ∈ A → F ∉ A.nonunits := by
    intro A hgA' hFA
    have h1 := mem_nonunits_of_pow_mem_nonunits A hFA
    rw [ValuationSubring.mem_nonunits_iff_or, inv_inv] at h1
    rcases h1 with h1 | h1
    · exact hf0 h1
    · exact h1 hgA'
  have hFnotA : ∀ A : ValuationSubring K₁', g ∈ A.nonunits → F ∉ A := by
    intro A hgA'
    rw [ValuationSubring.mem_nonunits_iff_or] at hgA'
    rcases hgA' with h | h
    · exact absurd h hg0
    · exact pow_not_mem A h hpN
  have hcase : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
      F ∉ A.nonunits →
        B.valuation (z / (1 + t')) = 1 ∧ (F ∉ A → z / (1 + t') - 1 ∈ B.nonunits) := by
    intro A B hA hB hAB hFA
    have hpole : F ∉ A → z / (1 + t') - 1 ∈ B.nonunits := by
      intro hFA'
      have hF1A : F - 1 ∉ A := fun h => hFA' (by simpa using add_mem h (one_mem A))
      have hF10 : F - 1 ≠ 0 := ht.1
      have hq := KRel.mul hι hz (KRel.inv hι ht)
      have h1 : z * t'⁻¹ - ι 1 ∈ B.nonunits := hres _ _ hq A B hA hB hAB hone (one_pow 1) (by
        rw [show F * (F - 1)⁻¹ - 1 = (F - 1)⁻¹ by
          linear_combination (mul_inv_cancel₀ hF10)]
        exact inv_mem_nonunits_of_not_mem A hF1A)
      rw [hι1] at h1
      have ht'B : t' ∉ B := fun h => hF1A ((hval _ _ ht A B hA hB hAB).1.mpr h)
      have h2 : (1 + t') * t'⁻¹ - 1 ∈ B.nonunits := by
        rw [show (1 + t') * t'⁻¹ - 1 = t'⁻¹ by linear_combination (mul_inv_cancel₀ ht'0)]
        exact inv_mem_nonunits_of_not_mem B ht'B
      have h3 := div_sub_one_mem_nonunits B h1 h2
      rwa [mul_div_mul_right z (1 + t') (inv_ne_zero ht'0)] at h3
    by_cases hFA' : F ∉ A
    · exact ⟨valuation_eq_one_of_sub_mem_nonunits B (map_one _) (hpole hFA'), hpole⟩
    push Not at hFA'
    refine ⟨?_, fun h => absurd hFA' h⟩
    by_cases hF1 : F - 1 ∈ A.nonunits
    · have h1 : t' ∈ B.nonunits := (hval _ _ ht A B hA hB hAB).2.mp hF1
      have h2 : z - ι 1 ∈ B.nonunits := hres _ _ hz A B hA hB hAB hone (one_pow 1) hF1
      rw [hι1] at h2
      have h3 : 1 + t' - 1 ∈ B.nonunits := by simpa using h1
      exact valuation_eq_one_of_sub_mem_nonunits B (map_one _) (div_sub_one_mem_nonunits B h2 h3)
    obtain ⟨ζ, n, hn, hζ, hFζ⟩ := exists_pow_eq_one_sub_mem_nonunits (K := K₁) F₁ A hA hFA' hFA
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    have hζ1 : ζ - 1 ≠ 0 := by
      intro h0
      apply hF1
      rw [show F - 1 = F - ζ + (ζ - 1) by ring, h0, add_zero]
      exact hFζ
    obtain ⟨m₂, hm₂, hm₂1⟩ := exists_neg_one_pow (K := K₁')
    obtain ⟨k, hk, hk1⟩ := exists_pow_eq_one_add hn hm₂ hζ hm₂1 (by rwa [← sub_eq_add_neg])
    rw [← sub_eq_add_neg] at hk1
    have h1 : z - ι ζ ∈ B.nonunits := hres _ _ hz A B hA hB hAB hn hζ hFζ
    have h2 : t' - ι (ζ - 1) ∈ B.nonunits := hres _ _ ht A B hA hB hAB hk hk1 (by
      rw [show F - 1 - (ζ - 1) = F - ζ by ring]
      exact hFζ)
    have hvz : B.valuation z = 1 := valuation_eq_one_of_sub_mem_nonunits B
      (valuation_eq_one_of_pow_eq_one B hn0 (hι.pow_eq_one hn hζ)) h1
    have hs0 : 1 + ι (ζ - 1) ≠ 0 := by
      intro h0
      have e : ι (ζ - 1) = ι (-1) := by
        rw [rootIso_neg_one hι (p := p)]
        linear_combination h0
      have hkm : ((k * m₂ : ℕ) : K₁') ≠ 0 := by push_cast; exact mul_ne_zero hk hm₂
      have := hι.injective hkm (by rw [pow_mul, hk1, one_pow])
        (by rw [mul_comm, pow_mul, hm₂1, one_pow]) e
      have hζ0 : ζ = 0 := by linear_combination this
      rw [hζ0, zero_pow hn0] at hζ
      exact zero_ne_one hζ
    obtain ⟨k', hk', hs⟩ := exists_pow_eq_one_add (K := K₂') (hm21 _ hone) (hm21 _ hk)
      (one_pow 1) (hι.pow_eq_one hk hk1) hs0
    have hk'0 : k' ≠ 0 := by rintro rfl; simp at hk'
    have hvt : B.valuation (1 + t') = 1 := valuation_eq_one_of_sub_mem_nonunits B
      (valuation_eq_one_of_pow_eq_one B hk'0 hs) (by
        rw [show 1 + t' - (1 + ι (ζ - 1)) = t' - ι (ζ - 1) by ring]
        exact h2)
    rw [map_div₀, hvz, hvt, div_one]
  -- `z / (1 + t')` has no pole, and is `1`
  obtain ⟨B₁, hB₁, hAB₁⟩ := hD A₁ hA₁
  have hFA₁ : F ∉ A₁ := hFnotA A₁ hgA₁
  have hpole₁ := (hcase A₁ B₁ hA₁ hB₁ hAB₁ fun h => hFA₁ (A₁.nonunits_subset h)).2 hFA₁
  have ht0 : 1 + t' ≠ 0 := by
    intro h0
    rw [h0, div_zero, zero_sub] at hpole₁
    exact (B₁.mem_nonunits_iff.mp hpole₁).ne (by rw [Valuation.map_neg, map_one])
  obtain ⟨B_P, hB_P, hAB_P⟩ := hD A_P hA_P
  have hztV : ∀ h ∈ V, h (z / (1 + t')) = z / (1 + t') := hVfix fun σ hσ => by
    rw [map_div₀, map_add, map_one, hzU σ hσ, htU σ hσ]
  have hall := forall_mem_of_valuation_eq_one F₂ hV hztV (div_ne_zero hz0 ht0) hB_P
    fun B hB hnot => by
      obtain ⟨A, hA, hAB⟩ := hD' B hB
      have hnA : ¬ ∀ x, (∀ σ ∈ U₀, σ x = x) → (x ∈ A ↔ x ∈ A_P) := fun hag =>
        hnot (agree_of_agree (F₁ := F₁) (F₂ := F₂) ϕ hU₀ hA hB hB_P hAB hAB_P hag)
      exact (hcase A B hA hB hAB (hFnu A (hgA A hA hnA))).1
  have hzt1 : z / (1 + t') - 1 = 0 := eq_zero_of_forall_mem F₂ hV
    (fun h hh => by rw [map_sub, map_one, hztV h hh])
    (fun B hB => sub_mem (hall B hB) (one_mem B)) hB₁ hpole₁
  have hzt : z = 1 + t' := (div_eq_one_iff_eq ht0).mp (sub_eq_zero.mp hzt1)
  -- residues at a zero of `g - c⁻¹`
  obtain ⟨B₀, hB₀, hAB₀⟩ := hD A₀ hA₀
  have hvc : A₀.valuation c⁻¹ = 1 := valuation_eq_one_of_pow_eq_one A₀ hm0 hcinv
  have hvc' : A₀.valuation c = 1 := by rwa [map_inv₀, inv_eq_one] at hvc
  have hvg : A₀.valuation g = 1 := valuation_eq_one_of_sub_mem_nonunits A₀ hvc hgA₀
  have hfc : g⁻¹ - c ∈ A₀.nonunits := by
    have e : g⁻¹ - c = -(g - c⁻¹) * (c * g⁻¹) := by
      linear_combination c * (mul_inv_cancel₀ hg0) - g⁻¹ * (inv_mul_cancel₀ hc0)
    rw [e, ValuationSubring.mem_nonunits_iff, map_mul, Valuation.map_neg, map_mul, map_inv₀, hvg,
      hvc', inv_one, mul_one, mul_one]
    exact hgA₀
  have hFc : F - c ^ p ^ N ∈ A₀.nonunits := by
    rw [hFdef, ← sub_pow_expChar_pow]
    exact pow_mem_nonunits A₀ hfc hpN
  have hcpN : (c ^ p ^ N) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hc, one_pow]
  have h1 : z - ι (c ^ p ^ N) ∈ B₀.nonunits := hres _ _ hz A₀ B₀ hA₀ hB₀ hAB₀ hm hcpN hFc
  obtain ⟨m₂, hm₂, hm₂1⟩ := exists_neg_one_pow (K := K₁')
  obtain ⟨k, hk, hck⟩ := exists_pow_eq_one_add hm hm₂ hc hm₂1
    (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hc1)
  rw [← sub_eq_add_neg] at hck
  have hck' : ((c - 1) ^ p ^ N) ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hck, one_pow]
  have h2 : t' - ι ((c - 1) ^ p ^ N) ∈ B₀.nonunits := hres _ _ ht A₀ B₀ hA₀ hB₀ hAB₀ hk hck' (by
    rw [sub_pow_expChar_pow, one_pow, show F - 1 - (c ^ p ^ N - 1) = F - c ^ p ^ N by ring]
    exact hFc)
  have h3 : (ι c - 1 - ι (c - 1)) ^ p ^ N ∈ B₀.nonunits := by
    have e : (ι c - 1 - ι (c - 1)) ^ p ^ N =
        (t' - ι ((c - 1) ^ p ^ N)) - (z - ι (c ^ p ^ N)) := by
      rw [hzt, hι.map_pow hm hc, hι.map_pow hk hck, sub_pow_expChar_pow, sub_pow_expChar_pow,
        one_pow]
      ring
    rw [e]
    exact B₀.nonunits.sub_mem h2 h1
  have h4 := mem_nonunits_of_pow_mem_nonunits B₀ h3
  have hιc := hι.pow_eq_one hm hc
  have hιc1 := hι.pow_eq_one hk hck
  have hs0 : 1 + ι (c - 1) ≠ 0 := by
    intro h0
    refine (B₀.mem_nonunits_iff.mp ?_).ne (valuation_eq_one_of_pow_eq_one B₀ hm0 hιc)
    rw [show ι c = (ι c - 1 - ι (c - 1)) + (1 + ι (c - 1)) by ring, h0, add_zero]
    exact h4
  obtain ⟨k', hk', hs⟩ := exists_pow_eq_one_add (K := K₂') (hm21 _ hone) (hm21 _ hk)
    (one_pow 1) hιc1 hs0
  have hmk : ((m * k' : ℕ) : K₂') ≠ 0 := by push_cast; exact mul_ne_zero (hm21 _ hm) hk'
  have hmk0 : m * k' ≠ 0 := fun h => hmk (by rw [h, Nat.cast_zero])
  exact eq_of_pow_eq_one_of_sub_mem_nonunits B₀ hmk0
    (natCast_not_mem_nonunits_of_ne_zero (K := K₂) F₂ B₀ hmk)
    (by rw [pow_mul, hιc, one_pow]) (by rw [mul_comm, pow_mul, hs, one_pow])
    (by rw [show ι c - (1 + ι (c - 1)) = ι c - 1 - ι (c - 1) by ring]; exact h4)

-- Additivity. Let the topological isomorphism `ϕ` match the decomposition groups of the nontrivial
-- valuation subrings of `K₁'` and `K₂'` in both directions, for `K₁` and `K₂` of equal
-- characteristic. Suppose that matching Kummer classes are compatible with valuations and residues
-- and that every nonzero element of `K₁'` has a partner up to a Frobenius twist. If `u` and `y`,
-- and `1 + u` and `z`, have matching Kummer classes, then `z = 1 + y`.
theorem add_one_of_compat (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (he : IsHomeomorph ϕ)
    (hD : ∀ A : ValuationSubring K₁', A ≠ ⊤ → ∃ B : ValuationSubring K₂', B ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hD' : ∀ B : ValuationSubring K₂', B ≠ ⊤ → ∃ A : ValuationSubring K₁', A ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hp : ringChar F₁ = ringChar F₂) {ι : K₁' → K₂'} (hι : IsRootIso ϕ ι)
    (hval : IsValCompat ϕ ι) (hres : IsResCompat ϕ ι)
    (hex : ∀ x : K₁', x ≠ 0 → ∃ (N : ℕ) (y : K₂'), KRel ϕ ι (x ^ ringChar F₁ ^ N) y) :
    ∀ u y z, KRel ϕ ι u y → KRel ϕ ι (1 + u) z → z = 1 + y := by
  intro u y z huy hz
  set p := ringChar F₁
  have : Fact p.Prime := ⟨CharP.char_is_prime F₁ p⟩
  have : CharP (RatFunc F₁) p :=
    charP_of_injective_algebraMap (algebraMap F₁ (RatFunc F₁)).injective p
  have : CharP K₁ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₁) K₁).injective p
  have : CharP K₁' p := charP_of_injective_algebraMap (algebraMap K₁ K₁').injective p
  have : CharP F₂ p := hp ▸ ringChar.charP F₂
  have : CharP (RatFunc F₂) p :=
    charP_of_injective_algebraMap (algebraMap F₂ (RatFunc F₂)).injective p
  have : CharP K₂ p := charP_of_injective_algebraMap (algebraMap (RatFunc F₂) K₂).injective p
  have : CharP K₂' p := charP_of_injective_algebraMap (algebraMap K₂ K₂').injective p
  have hone : ((1 : ℕ) : K₁') ≠ 0 := by simp
  obtain ⟨-, hy0, U, hU, -, hUy, -⟩ := id huy
  obtain ⟨-, -, U', hU', -, hUz, -⟩ := id hz
  set V := (U ⊓ U').map ϕ.toMonoidHom with hVdef
  have hV : IsOpen (V : Set Gal(K₂'/K₂)) := by
    rw [hVdef, Subgroup.coe_map]
    exact he.isOpenMap _ (hU.inter hU')
  have hyV : ∀ h ∈ V, h y = y := fun h hh => by
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hh
    exact hUy σ hσ.1
  have hzV : ∀ h ∈ V, h z = z := fun h hh => by
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hh
    exact hUz σ hσ.2
  have key : ∀ B : ValuationSubring K₂', B ≠ ⊤ → y ∈ B → z - 1 - y ∈ B.nonunits := by
    intro B hB hyB
    obtain ⟨A, hA, hAB⟩ := hD' B hB
    have huA : u ∈ A := (hval u y huy A B hA hB hAB).1.mpr hyB
    by_cases hum : u ∈ A.nonunits
    · have h1 : y ∈ B.nonunits := (hval u y huy A B hA hB hAB).2.mp hum
      have h2 : z - ι 1 ∈ B.nonunits :=
        hres _ _ hz A B hA hB hAB hone (one_pow 1) (by simpa using hum)
      rw [hι.map_one] at h2
      exact B.nonunits.sub_mem h2 h1
    by_cases hum' : 1 + u ∈ A.nonunits
    · obtain ⟨m₂, hm₂, hm₂1⟩ := exists_neg_one_pow (K := K₁')
      have h1 : y - ι (-1) ∈ B.nonunits := hres _ _ huy A B hA hB hAB hm₂ hm₂1 (by
        rw [sub_neg_eq_add, add_comm]
        exact hum')
      rw [rootIso_neg_one hι (p := p)] at h1
      have h2 : z ∈ B.nonunits := (hval _ _ hz A B hA hB hAB).2.mp hum'
      rw [show z - 1 - y = z - (y - -1) by ring]
      exact B.nonunits.sub_mem h2 h1
    obtain ⟨ζ, n, hn, hζ, huζ⟩ := exists_pow_eq_one_sub_mem_nonunits (K := K₁) F₁ A hA huA hum
    have h1ζ : 1 + ζ ≠ 0 := by
      intro h0
      apply hum'
      rw [show 1 + u = u - ζ + (1 + ζ) by ring, h0, add_zero]
      exact huζ
    obtain ⟨k, hk, hk1⟩ := exists_pow_eq_one_add hone hn (one_pow 1) hζ h1ζ
    have h1 : y - ι ζ ∈ B.nonunits := hres _ _ huy A B hA hB hAB hn hζ huζ
    have h2 : z - ι (1 + ζ) ∈ B.nonunits := hres _ _ hz A B hA hB hAB hk hk1 (by
      rw [show 1 + u - (1 + ζ) = u - ζ by ring]
      exact huζ)
    have hζ0 : ζ ≠ 0 :=
      ne_zero_pow (fun he => hn (by rw [he, Nat.cast_zero])) (hζ.trans_ne one_ne_zero)
    have hadd := rootIso_eq_one_add ϕ he hD hD' hp hι hval hres hex hk hk1
      (fun h => hζ0 (by linear_combination h))
    rw [show 1 + ζ - 1 = ζ by ring] at hadd
    rw [show z - 1 - y = (z - ι (1 + ζ)) - (y - ι ζ) by rw [hadd]; ring]
    exact B.nonunits.sub_mem h2 h1
  have hw := eq_zero_of_forall_mem_nonunits F₂ hV
    (fun h hh => by rw [map_sub, map_sub, map_one, hzV h hh, hyV h hh]) hyV hy0 key
  linear_combination hw

end Correspondence

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
