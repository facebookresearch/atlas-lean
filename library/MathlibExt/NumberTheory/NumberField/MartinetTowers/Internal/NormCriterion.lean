/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Tactic.LinearCombination
public import MathlibExt.NumberTheory.QuadraticTower.Action
import MathlibExt.NumberTheory.QuadraticTower.NormIndex

/-!
# Norms from unramified quadratic extensions

Internal module for `MathlibExt.NumberTheory.NumberField.MartinetTotallyRealTowers`.
`global_norm` gives, for a Galois extension `E / K` of totally real number fields unramified at
every finite prime, a norm criterion for each quadratic step `B / A` between fixed fields,
assuming `FirstAll`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MartinetTotallyRealTowers.Internal.SUnits

noncomputable section

open NumberField IsDedekindDomain Finset
open scoped NumberField
open NumberField.QuadraticTower.Internal
variable {K : Type} [Field K] [NumberField K]

/-- Corollary of `HeightOneSpectrum.valuationOfNeZero_eq`: `ord` via `valuationOfNeZero`. -/
theorem ord_eq_valuationOfNeZero (P : PrimeAt K) (x : Kˣ) :
    ord P x = -(P.valuationOfNeZero x).toAdd :=
  congrArg (fun t => -WithZero.log t) (P.valuationOfNeZero_eq x).symm

private theorem rank_eq (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    Units.rank K + 1 = Module.finrank ℚ K := by
  rw [Units.rank, Nat.sub_add_cancel (Fintype.card_pos (α := InfinitePlace K)),
    IsTotallyReal.finrank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]

/-- For totally real `K`: `2 ^ (rank + 1 + |S|)` `S`-units of `K`, distinct modulo squares. -/
theorem exists_sUnit_square_classes [IsTotallyReal K] (S : Finset (PrimeAt K)) :
    ∃ s : Fin (2 ^ (Units.rank K + 1 + S.card)) → Kˣ,
      (∀ i j, ∀ z : K, (s i : K) = s j * z ^ 2 → i = j) ∧
        ∀ i, ∀ P ∉ S, P.valuation K (s i : K) = 1 := by
  let Q := SU S ⧸ (squares (SU S)).subgroupOf (SU S)
  have hQ : Nat.card Q = 2 ^ (Units.rank K + 1 + S.card) := by
    rw [rank_eq]; exact sqIndex_SU S
  have _ : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ]; positivity)
  let e := (Finite.equivFinOfCardEq hQ).symm
  refine ⟨fun i => (e i).out.val, fun i j z h => e.injective ?_, fun i P hP => (e i).out.prop P hP⟩
  have hn : z ≠ 0 := by rintro rfl; simp at h
  have hz : Units.mk0 z hn ^ 2 = (e j).out.val⁻¹ * (e i).out.val :=
    eq_inv_mul_of_mul_eq (Units.ext h.symm)
  rw [← (e i).out_eq', ← (e j).out_eq', eq_comm, QuotientGroup.eq]
  exact ⟨_, su_of_sq (hz ▸ mul_mem (inv_mem (e j).out.prop) (e i).out.prop), hz⟩

/-- Every height-one prime of `E` is unramified over `K`. -/
def Unram (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E] :=
  ∀ Q : PrimeAt E, Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal

/-- At most one prime of `E` lies over `P`. -/
def Inert (E : Type) [Field E] [NumberField E] [Algebra K E] (P : PrimeAt K) :=
  ∀ Q R : PrimeAt E, Q.under (𝓞 K) = P → R.under (𝓞 K) = P → Q = R

open scoped Classical Pointwise

/-- Units supported on some `S ⊇ R` realize at least half of the parity patterns at the inert
primes of `S`. -/
def First (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] :=
  ∀ R : Finset (PrimeAt K), ∃ S : Finset (PrimeAt K), R ⊆ S ∧
    ∃ (m : ℕ) (u : Fin m → Kˣ), 2 ^ (S.filter (Inert E)).card ≤ 2 * m ∧
      (∀ j, ∀ P ∉ S, ord P (u j) = 0) ∧
        ∀ j k, (∀ P : PrimeAt K, Inert E P → Even (ord P (u j / u k))) → j = k

section QuadraticStep

variable {E : Type} [Field E] [NumberField E] [Algebra K E]

/-- For number fields `E / K`: if every height-one prime of `E` is unramified over `K`, each has
ramification index one over `K`. -/
private theorem ram_eq_one (hu : Unram K E) (Q : PrimeAt E) :
    Q.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  have _ := hu Q
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

/-- For number fields `E / K`: if every height-one prime of `E` is unramified over `K`, then a unit
of `K` has the same order at a prime of `E` as at the prime of `K` below it. -/
private theorem ord_incl_of_unram (hu : Unram K E) (Q : PrimeAt E) (x : Kˣ) :
    ord Q (incl K E x) = ord (below K Q) x := by
  rw [ord_incl, ram_eq_one hu, Nat.cast_one, one_mul]

/-- The units of `K` that have even order at every prime with at most one prime of `E` above. -/
private def evenAtInert (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] : Subgroup Kˣ where
  carrier := {a | ∀ P : PrimeAt K, Inert E P → Even (ord P a)}
  one_mem' := fun P _ => by simp
  mul_mem' := fun ha hb P hP => by rw [ord_mul]; exact (ha P hP).add (hb P hP)
  inv_mem' := fun ha P hP => by
    rw [← one_div, ord_div, ord_one, zero_sub]; exact (ha P hP).neg

variable [IsGalois K E] {σ : Gal(E/K)}

/-- For a quadratic Galois extension `E / K` of number fields whose height-one primes are all
unramified over `K`, norms from `E` have even order at every prime of `K` with at most one prime
of `E` above. -/
private theorem nm_mem_evenAtInert (h : Quad σ) (hu : Unram K E) (x : Eˣ) :
    nm K E x ∈ evenAtInert K E := by
  intro P hP
  obtain ⟨Q, rfl⟩ := exists_fibre E P
  have e := ord_translate σ Q x
  rw [hP (translate σ Q) Q (below_translate σ Q) rfl] at e
  rw [← ord_incl_of_unram hu, h.incl_nm, ord_mul, e]
  exact ⟨_, rfl⟩

/-- A quadratic Galois extension `E / K` of number fields contains a square root of some nonsquare
unit of `K`. -/
private theorem quadratic_generator (h : Quad σ) :
    ∃ (d : Kˣ) (t : Eˣ), d ∉ squares ⊤ ∧ t ^ 2 = incl K E d := by
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by by_contra! e; exact h.ne (AlgEquiv.ext e)
  let t := Units.mk0 (σ x - x) (sub_ne_zero.mpr hx)
  have ht : act σ t = -t := by
    apply Units.ext
    change σ (σ x - x) = -(σ x - x)
    rw [map_sub, ← AlgEquiv.mul_apply, h.mul_self, AlgEquiv.one_apply, neg_sub]
  obtain ⟨d, hd⟩ := h.fixed (x := t ^ 2) (by rw [map_pow, ht, neg_sq])
  refine ⟨d, t, ?_, hd.symm⟩
  rintro ⟨z, _, rfl⟩
  have hz : (t : E) ^ 2 = algebraMap K E z ^ 2 :=
    (congrArg Units.val hd).symm.trans (map_pow (algebraMap K E) (z : K) 2)
  have hf : σ (t : E) = t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with e | e <;> simp [e]
  exact self_ne_neg.mpr t.ne_zero (hf.symm.trans (congrArg Units.val ht))

/-- Let `E / K` be a quadratic Galois extension of totally real number fields whose height-one
primes are all unramified over `K`, and assume `First K E`. Then a unit of `K` of even order at
every prime with at most one prime of `E` above is a norm from `E`. -/
private theorem norm_main [IsTotallyReal K] [IsTotallyReal E] (h : Quad σ) (hu : Unram K E)
    (hf : First K E) {a : Kˣ} (ha : a ∈ evenAtInert K E) : ∃ t, nm K E t = a := by
  obtain ⟨d, z, hd, hz⟩ := quadratic_generator h
  obtain ⟨R, hR⟩ := exists_large K
  obtain ⟨S, hS, m, u, hm, hus, hsep⟩ :=
    hf (R ∪ (finite_ord a).toFinset ∪ (finite_ord d).toFinset)
  have hmem (y : Kˣ) (hy : (finite_ord y).toFinset ⊆ S) : y ∈ SU S := mem_SU_iff.mpr fun P hP =>
    not_not.mp fun hn => hP (hy ((finite_ord y).mem_toFinset.mpr hn))
  let N := (SU (above E S)).map (nm K E)
  let V := evenAtInert K E ⊓ SU S
  have hi : 2 * N.relIndex (SU S) = 2 ^ #{P ∈ S | #(fibre E P) = 1} :=
    h.norm_index (hR.mono fun P hP => hS (by simp [hP])) (fun Q _ => ram_eq_one hu Q) d
      (hmem d fun P hP => hS (mem_union_right _ hP)) hd z hz
  have hNV : N ≤ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨nm_mem_evenAtInert h hu x, h.nm_mem hx⟩
  have hinert : #{P ∈ S | #(fibre E P) = 1} ≤ #(S.filter (Inert E)) := by
    refine card_le_card fun P hP => ?_
    rw [mem_filter] at hP ⊢
    exact ⟨hP.1, fun Q Q' hQ hQ' =>
      card_le_one.mp hP.2.le Q (mem_over.mpr hQ) Q' (mem_over.mpr hQ')⟩
  have hNm : N.relIndex (SU S) ≤ m := Nat.le_of_mul_le_mul_left
    ((hi.trans_le (Nat.pow_le_pow_right two_pos hinert)).trans hm) two_pos
  have hmul := Subgroup.relIndex_mul_relIndex N V (SU S) hNV inf_le_right
  have hpos : 0 < N.relIndex V * V.relIndex (SU S) := by
    rw [hmul]
    exact Nat.pos_of_mul_pos_left (hi ▸ Nat.pow_pos two_pos)
  have hV := Nat.pos_of_mul_pos_left hpos
  have hmV : m ≤ V.relIndex (SU S) := by
    have _ : Finite (SU S ⧸ V.subgroupOf (SU S)) := Nat.finite_of_card_ne_zero hV.ne'
    let c (j : Fin m) : SU S := ⟨u j, mem_SU_iff.mpr (hus j)⟩
    refine (Nat.card_fin m).symm.trans_le (Nat.card_le_card_of_injective
      (fun j => (c j : SU S ⧸ V.subgroupOf (SU S))) fun j k e => (hsep k j ?_).symm)
    have hjk : (u j)⁻¹ * u k ∈ V := (QuotientGroup.eq (a := c j) (b := c k)).mp e
    rw [← inv_mul_eq_div]
    exact hjk.1
  have hNV1 : N.relIndex V ≤ 1 := Nat.le_of_mul_le_mul_right (by omega) hV
  have hVN : V ≤ N := Subgroup.relIndex_eq_one.mp
    (hNV1.antisymm (Nat.pos_of_mul_pos_right hpos))
  obtain ⟨t, _, ht⟩ := hVN ⟨ha, hmem a fun P hP => hS (by simp [hP])⟩
  exact ⟨t, ht⟩

end QuadraticStep

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal K] [IsTotallyReal E]
variable [Algebra K E] [IsGalois K E]

open IntermediateField

/-- `First` holds for every unramified quadratic extension of totally real fields. -/
def FirstAll : Prop := ∀ (F L : Type) [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] [IsGalois F L] [IsTotallyReal F] [IsTotallyReal L],
    Module.finrank F L = 2 → Unram F L → First F L

private theorem base_unram (hu : Unram K E) (A : IntermediateField K E) : Unram A E := by
  intro Q
  have _ := hu Q
  exact Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 K) Q.asIdeal

private theorem below_unram {F L M : Type} [Field F] [Field L] [Field M]
    [NumberField F] [NumberField L] [NumberField M] [Algebra F L] [Algebra L M]
    [Algebra F M] [IsScalarTower F L M] (hu : Unram F M) : Unram F L := by
  intro P
  obtain ⟨Q, rfl⟩ := exists_fibre M P
  have _ := hu Q
  have _ : Q.asIdeal.LiesOver (below L Q).asIdeal := ⟨rfl⟩
  exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 F) (below L Q).asIdeal Q.asIdeal

private theorem tower_inert {F L M : Type} [Field F] [Field L] [Field M]
    [NumberField L] [NumberField M] [Algebra F L] [Algebra L M] [Algebra F M]
    [IsScalarTower F L M] [IsGalois L M] (P : PrimeAt F) (R : PrimeAt M) (hr : R.under (𝓞 F) = P)
    (hp : Inert L P) (g : M ≃ₐ[F] M) : ∃ b : M ≃ₐ[L] M, translate b (translate g R) = R := by
  have e (Q : PrimeAt M) : (Q.under (𝓞 L)).under (𝓞 F) = Q.under (𝓞 F) :=
    HeightOneSpectrum.ext (Ideal.under_under _)
  apply exists_translate
  apply hp
  · rw [e]; exact (below_translate g R).trans hr
  · rw [e, hr]

set_option maxHeartbeats 1500000 in
-- Several field towers and fixed fields are elaborated together.
/-- Given `FirstAll`, a `J`-fixed unit that is even at each prime fixed by some element of
`J \ H` is a norm `z * t z`. -/
theorem global_norm (hf : FirstAll) (hu : Unram K E)
    (H J : Subgroup (E ≃ₐ[K] E)) (hj : H ≤ J) (hi : H.relIndex J = 2)
    (t : E ≃ₐ[K] E) (ht : t ∈ J) (ht' : t ∉ H) (a : Eˣ) (ha : ∀ g ∈ J, g (a : E) = a)
    (hv : ∀ P : PrimeAt E, ∀ x ∈ J, x ∉ H → x • P.asIdeal = P.asIdeal → Even (ord P a)) :
    ∃ z : Eˣ, (∀ g ∈ H, g (z : E) = z) ∧ (a : E) = z * t (z : E) := by
  let A := fixedField J
  let B := fixedField H
  have hle : A ≤ B := fixedField_le hj
  letI : Algebra A B := (inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsTotallyReal A := IsTotallyReal.of_algebra A E
  have _ : IsTotallyReal B := IsTotallyReal.of_algebra B E
  have _ : IsGalois A E := IsGalois.tower_top_of_isGalois K A E
  have _ : IsGalois B E := IsGalois.tower_top_of_isGalois K B E
  have _ : Module.Free A B := Module.Free.of_divisionRing A B
  have _ : Module.Free B E := Module.Free.of_divisionRing B E
  have hd : Module.finrank A B = 2 := by
    apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := B) (M := E))
    rw [Module.finrank_mul_finrank, finrank_fixedField_eq_card, finrank_fixedField_eq_card]
    have e := H.relIndex_mul_card J
    rw [hi, inf_eq_left.mpr hj] at e
    exact e.symm
  have _ : Algebra.IsQuadraticExtension A B := ⟨hd⟩
  have un := base_unram hu A
  have un' : Unram A B := below_unram (L := B) un
  let g : E ≃ₐ[A] E := {t.toRingEquiv with
    commutes' := fun z => (mem_fixedField_iff J z.val).mp z.prop t ht}
  let σ := g.restrictNormal B
  have he (x : B) : (σ x : E) = t (x : E) := g.restrictNormal_commutes B x
  have hs : σ ≠ 1 := by
    intro h
    apply ht'
    rw [← fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have e := he ⟨x, hx⟩
    rw [h] at e
    exact e.symm
  obtain ⟨τ, h⟩ := quad_of_deg hd
  obtain rfl : σ = τ := (h.cases σ).resolve_left hs
  let a' : A := ⟨a.val, (mem_fixedField_iff J _).mpr ha⟩
  let y := Units.mk0 a' (show a' ≠ 0 from fun h => a.ne_zero (congrArg Subtype.val h))
  have hy : incl A E y = a := Units.ext rfl
  have hv' : y ∈ evenAtInert A B := by
    intro P hp
    obtain ⟨R, hR⟩ := exists_fibre E P
    obtain ⟨b, hb⟩ := tower_inert P R hR hp g
    let s : E ≃ₐ[K] E := b.restrictScalars K
    have hsb (z : B) : s (z : E) = (z : E) := b.commutes z
    have hsm : s ∈ H := by
      rw [← fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
      exact fun z hz => hsb ⟨z, hz⟩
    have hn : s * t ∉ H := by rwa [H.mul_mem_cancel_left hsm]
    have hm : (s * t) • R.asIdeal = R.asIdeal := by
      rw [mul_smul]
      exact congrArg HeightOneSpectrum.asIdeal hb
    rw [← hR, ← ord_incl_of_unram un, hy]
    exact hv R _ (J.mul_mem (hj hsm) ht) hn hm
  obtain ⟨z, hz⟩ := norm_main h un' (hf A B hd un') hv'
  refine ⟨incl B E z, fun f h => (mem_fixedField_iff H _).mp z.val.prop f h, ?_⟩
  have ee := congrArg (fun r : Bˣ => algebraMap B E r) (h.incl_nm z)
  rw [hz] at ee
  exact ee.trans (congrArg (fun r : E => (z.val : E) * r) (he z.val))

end

end MathlibExt.NumberTheory.MartinetTotallyRealTowers.Internal.SUnits
