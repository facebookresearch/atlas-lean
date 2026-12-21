/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GaussPrimitiveRoots
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The embedding degree of roots of unity over a finite field -/

public section

namespace MathlibExt.NumberTheory.EmbeddingDegree

open MathlibExt.NumberTheory.GaussPrimitiveRoots

private abbrev rootValues (n : ℕ) (L : Type*) [Field L] : Set L :=
  Units.val '' (rootsOfUnity n L : Set Lˣ)

private theorem order_pos {n q : ℕ} [NeZero n] (hc : n.Coprime q) : 0 < mulOrdMod n q := by
  rw [mulOrdMod, dite_eq_left hc.symm]
  exact orderOf_pos _

private theorem order_dvd_iff {n q j : ℕ} (hq : 0 < q) (hc : n.Coprime q) :
    mulOrdMod n q ∣ j ↔ n ∣ q ^ j - 1 := by
  rw [mulOrdMod, dite_eq_left hc.symm, orderOf_dvd_iff_pow_eq_one, Units.ext_iff,
    Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow]
  calc
    ((q ^ j : ℕ) : ZMod n) = 1 ↔ (1 : ZMod n) = (q ^ j : ℕ) := eq_comm
    _ ↔ 1 ≡ q ^ j [MOD n] := by
      simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff 1 (q ^ j) n
    _ ↔ n ∣ q ^ j - 1 := Nat.modEq_iff_dvd' (pow_pos hq _)

private theorem exists_field_card (F L : Type*) [Field F] [Finite F] [Field L] [Algebra F L]
    [IsAlgClosed L] (j : ℕ) (hj : 0 < j) :
    ∃ E : IntermediateField F L, Nat.card E = Nat.card F ^ j := by
  let := Fintype.ofFinite F
  obtain ⟨p, hpchar, _, hp, _⟩ := FiniteField.card' F
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero j := ⟨hj.ne'⟩
  let f : FiniteField.Extension F p j →ₐ[F] L := IsAlgClosed.lift
  exact ⟨f.fieldRange, (Nat.card_congr f.equivFieldRange.toEquiv).symm.trans
    (FiniteField.natCard_extension F p j)⟩

-- The nonzero elements of a finite subfield are exactly the roots of this power equation.
private theorem mem_iff_pow_sub_one {L : Type*} [Field L] (E : Subfield L) [Finite E]
    {x : L} (hx : x ≠ 0) : x ∈ E ↔ x ^ (Nat.card E - 1) = 1 := by
  let := Fintype.ofFinite E
  constructor
  · intro h
    have h' := FiniteField.pow_card_sub_one_eq_one (⟨x, h⟩ : E)
      (fun he ↦ hx (congrArg Subtype.val he))
    simpa only [Fintype.card_eq_nat_card, map_pow, map_one, Subfield.subtype_apply] using
      congrArg E.subtype h'
  · intro h
    apply Polynomial.Splits.mem_subfield_of_isRoot E (Polynomial.splits_X_pow_nat_card_sub_X)
      (Polynomial.X_pow_sub_X_ne_zero Finite.one_lt_card)
    have hx' : x ^ Nat.card E = x := by
      calc x ^ Nat.card E = x ^ ((Nat.card E - 1) + 1) := by rw [Nat.sub_add_cancel Nat.card_pos]
           _ = x := by rw [pow_succ, h, one_mul]
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] using hx'

private theorem roots_subset_iff {L : Type*} [Field L] {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity L n] (E : Subfield L) [Finite E] :
    rootValues n L ⊆ (E : Set L) ↔ n ∣ Nat.card E - 1 := by
  rw [rootValues, Units.val_set_image_rootsOfUnity]
  constructor
  · intro h
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L n
    exact (hζ.pow_eq_one_iff_dvd _).mp <|
      (mem_iff_pow_sub_one E (hζ.ne_zero (NeZero.ne n))).mp (h hζ.pow_eq_one)
  · rintro ⟨d, hd⟩ x (hx : x ^ n = 1)
    have hne : x ≠ 0 := fun he ↦ by simp [he, NeZero.ne n] at hx
    exact (mem_iff_pow_sub_one E hne).mpr (by rw [hd, pow_mul, hx, one_pow])

private theorem roots_subset_iff_order {F L : Type*} [Field F] [Finite F] [Field L] [Algebra F L]
    {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity L n] (hc : n.Coprime (Nat.card F))
    (E : IntermediateField F L) {j : ℕ} (hj : Nat.card E = Nat.card F ^ j) :
    rootValues n L ⊆ (E : Set L) ↔ mulOrdMod n (Nat.card F) ∣ j := by
  have : Finite E := Nat.finite_of_card_ne_zero (hj ▸ pow_ne_zero _ Nat.card_pos.ne')
  exact (roots_subset_iff E.toSubfield).trans (by
    rw [show Nat.card E.toSubfield = Nat.card F ^ j from hj, order_dvd_iff Nat.card_pos hc])

private theorem adjoin_degree_card (F L : Type*) [Field F] [Finite F] [Field L] [Algebra F L]
    [IsAlgClosed L] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity L n] (hc : n.Coprime (Nat.card F)) :
    let K := IntermediateField.adjoin F (rootValues n L)
    let k := mulOrdMod n (Nat.card F)
    Module.finrank F K = k ∧ Nat.card K = Nat.card F ^ k := by
  let K := IntermediateField.adjoin F (rootValues n L)
  let k := mulOrdMod n (Nat.card F)
  obtain ⟨E, hE⟩ := exists_field_card F L k (order_pos hc)
  have hKE : K ≤ E := IntermediateField.adjoin_le_iff.mpr
    ((roots_subset_iff_order hc E hE).2 dvd_rfl)
  have : Finite E := Nat.finite_of_card_ne_zero (hE ▸ pow_ne_zero _ Nat.card_pos.ne')
  have : Finite K := Finite.of_injective _ (IntermediateField.inclusion_injective hKE)
  have hcard : Nat.card K = Nat.card F ^ Module.finrank F K := Module.natCard_eq_pow_finrank
  have hlow : k ∣ Module.finrank F K :=
    (roots_subset_iff_order hc K hcard).1 (IntermediateField.subset_adjoin _ _)
  have hle := Nat.card_le_card_of_injective _ (IntermediateField.inclusion_injective hKE)
  rw [hcard, hE] at hle
  have hr := ((Nat.pow_le_pow_iff_right Finite.one_lt_card).mp hle).antisymm
    (Nat.le_of_dvd Module.finrank_pos hlow)
  exact ⟨hr, hcard.trans (congrArg (Nat.card F ^ ·) hr)⟩

private theorem fieldRange_le_iff {F L : Type*} [Field F] [Finite F] [Field L]
    (f : F →+* L) (P : Subfield L) [Finite P] :
    f.fieldRange ≤ P ↔ Nat.card F - 1 ∣ Nat.card P - 1 := by
  let := Fintype.ofFinite F
  rw [← Fintype.card_eq_nat_card (α := F), ← FiniteField.forall_pow_eq_one_iff]
  constructor
  · intro h u
    apply Units.ext
    apply f.injective
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one] using
      (mem_iff_pow_sub_one P ((map_ne_zero f).mpr u.ne_zero)).mp (h ⟨_, rfl⟩)
  · rintro h _ ⟨x, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · apply (mem_iff_pow_sub_one P ((map_ne_zero f).mpr hx)).2
      have he := congrArg Units.val (h (Units.mk0 x hx))
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, map_pow, map_one] using
        congrArg f he

/-- For a finite field `F` of prime-power cardinality `q` and `n ≥ 1` coprime to `q`,
the embedding degree `k = mulOrdMod n q` is the least positive exponent with
`n ∣ q ^ k - 1`, and `mulOrdMod 1 q = 1`. The group of `n`th roots of unity in
an algebraic closure is cyclic of order `n`. For every `j ≥ 1`, the subfield of
cardinality `q ^ j` contains these roots exactly when `k ∣ j`. Adjoining them
to `F` gives the smallest such extension, of degree `k` and cardinality `q ^ k`.

If `q = p ^ m`, where `p` is prime and `m > 1`, the field generated by the roots
over the prime field has cardinality `p ^ e`, where `e = mulOrdMod n p`. It is
a subfield of the extension generated over `F`, and contains `F` exactly when
`m ∣ e`; thus containment of `F` is not required. The base field is represented
by a finite field type, and all inclusions use its algebraic closure.

Sources: S. D. Galbraith, *Mathematics of Public Key Cryptography*, 2012,
doi:10.1017/CBO9781139012843, extended and corrected version 2.0,
Definition 26.3.7 and Section 26.4; A. V. Sutherland, *18.783 Elliptic Curves*,
MIT, Fall 2023, Lecture 23, Section 23.7. -/
theorem embeddingDegree (F : Type*) [Field F] [Finite F]
    (n : ℕ) (hn : 1 ≤ n) (hcoprime : Nat.Coprime n (Nat.card F)) :
    let q := Nat.card F
    let Ω := AlgebraicClosure F
    let k := mulOrdMod n q
    let μ : Set Ω := Units.val '' (rootsOfUnity n Ω : Set Ωˣ)
    let K := IntermediateField.adjoin F μ
    IsPrimePow q ∧
      IsLeast {r : ℕ | 1 ≤ r ∧ n ∣ q ^ r - 1} k ∧
      mulOrdMod 1 q = 1 ∧
      IsCyclic (rootsOfUnity n Ω) ∧ Nat.card (rootsOfUnity n Ω) = n ∧
      (∀ j : ℕ, 1 ≤ j →
        ∃ E : IntermediateField F Ω, Nat.card E = q ^ j) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ E : IntermediateField F Ω,
        Nat.card E = q ^ j → (μ ⊆ (E : Set Ω) ↔ k ∣ j)) ∧
      Module.finrank F K = k ∧ Nat.card K = q ^ k ∧
      IsLeast {E : IntermediateField F Ω | μ ⊆ (E : Set Ω)} K ∧
      (∀ p m : ℕ, p.Prime → 1 < m → q = p ^ m →
        let e := mulOrdMod n p
        let P := Subfield.closure μ
        CharP Ω p ∧ 1 ≤ e ∧ Nat.card P = p ^ e ∧
          IsLeast {E : Subfield Ω | μ ⊆ (E : Set Ω)} P ∧
          P ≤ K.toSubfield ∧ ((algebraMap F Ω).fieldRange ≤ P ↔ m ∣ e)) := by
  let := Fintype.ofFinite F
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let Ω := AlgebraicClosure F
  let μ := rootValues n Ω
  have : NeZero (n : F) := ⟨(ne_zero_or_ne_zero_of_nat_coprime hcoprime).resolve_right
    (by simp [Nat.card_eq_fintype_card])⟩
  have hk := order_pos hcoprime
  have hdiv := fun j ↦ order_dvd_iff (j := j) Nat.card_pos hcoprime
  obtain ⟨hr, hK⟩ := adjoin_degree_card F Ω hcoprime
  refine ⟨?_, ⟨⟨hk, (hdiv _).mp dvd_rfl⟩, fun r hr ↦ Nat.le_of_dvd hr.1 ((hdiv _).mpr hr.2)⟩,
    ?_, inferInstance, HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω n,
    exists_field_card F Ω, fun _ _ E hE ↦ roots_subset_iff_order hcoprime E hE, hr, hK,
    ⟨IntermediateField.subset_adjoin F μ, fun _ ↦ IntermediateField.adjoin_le_iff.mpr⟩, ?_⟩
  · simpa only [Nat.card_eq_fintype_card] using FiniteField.isPrimePow_card F
  · rw [mulOrdMod, dite_eq_left (Nat.coprime_one_right _),
      Subsingleton.elim (ZMod.unitOfCoprime (Nat.card F) (Nat.coprime_one_right _)) 1, orderOf_one]
  · intro p m hp hm hq
    let : Fact p.Prime := ⟨hp⟩
    have : CharP F p := charP_of_card_eq_prime_pow (Fintype.card_eq_nat_card.trans hq)
    have : CharP Ω p := charP_of_injective_algebraMap' F p
    let B := (⊥ : Subfield Ω)
    have hB : Nat.card B = p := Subfield.natCard_bot Ω p
    have : Finite B := Nat.finite_of_card_ne_zero (hB ▸ hp.ne_zero)
    have hcp : n.Coprime p := hcoprime.coprime_dvd_right (hq ▸ dvd_pow_self p (by omega : m ≠ 0))
    have hcB : n.Coprime (Nat.card B) := hB ▸ hcp
    have hP : (IntermediateField.adjoin B μ).toSubfield = Subfield.closure μ := by
      apply le_antisymm
      · apply IntermediateField.adjoin_le_subfield _ _ _ Subfield.subset_closure
        rintro _ ⟨x, rfl⟩
        exact (bot_le : B ≤ Subfield.closure μ) x.property
      · exact Subfield.closure_le.mpr (IntermediateField.subset_adjoin B μ)
    have hcard : Nat.card (Subfield.closure μ) = p ^ mulOrdMod n p := by
      rw [← hP]
      change Nat.card (IntermediateField.adjoin B (rootValues n Ω)) = _
      simpa only [hB] using (adjoin_degree_card B Ω hcB).2
    have := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.ne_zero)
    refine ⟨inferInstance, order_pos hcp, hcard,
      ⟨Subfield.subset_closure, fun _ ↦ Subfield.closure_le.mpr⟩,
      Subfield.closure_le.mpr (IntermediateField.subset_adjoin F μ), ?_⟩
    rw [fieldRange_le_iff, hq, hcard, Nat.pow_sub_one_dvd_pow_sub_one_iff hp.one_lt]

end MathlibExt.NumberTheory.EmbeddingDegree
