/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresGenusZero
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# RNA shape decomposition: algebra

For `1 ≤ λ` and `1 ≤ r`, `chord_of_shape` derives the chord identity at `(λ, r)` from the shape
identities at `(λ, r)` and `(1, 1)`.

## References

* [T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*
  (§3, Theorem 7 and Corollaries 1–2; §9, equation (18))][LiReidys2016Statistics].
-/

@[expose] public section

/-! ### Regrading the unrestricted RNA series -/

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures MetaMathlibExt
open MetaMathlibExt.HarerZagier Finset

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition

private theorem unrestricted {n : ℕ} (σ : PartialChordDiagram n) : IsStructure 1 1 σ := by
  refine ⟨fun i hi => by have h := Fin.lt_def.mp hi; omega, ?_⟩
  intro i hi _ t ht
  obtain rfl : t = 0 := by omega
  exact ⟨by simp, by simp, by simpa using hi, by simp⟩

private theorem saturated (g m : ℕ) : structureCount g 1 1 (2 * m) m = chordCount g m := by
  unfold structureCount chordCount
  congr 1
  apply filter_congr
  intro σ _
  have hp := GenusZero.two_mul_arcCount σ
  have hiff : σ.arcCount = m ↔ IsLinearChordDiagram m σ.1 := by
    constructor
    · intro h
      have he : (univ.filter fun i => σ.1 i ≠ i) = univ :=
        eq_univ_of_card _ (by simpa [h] using hp.symm)
      intro i
      have hi : i ∈ univ.filter (fun j => σ.1 j ≠ j) := by rw [he]; exact mem_univ i
      exact ⟨(mem_filter.mp hi).2, DFunLike.congr_fun σ.2 i⟩
    · intro h
      have he := filter_true_of_mem (s := univ) (fun i _ => (h i).1)
      rw [he, card_univ, Fintype.card_fin] at hp
      omega
  exact ⟨fun h => ⟨hiff.mp h.2.2, h.1⟩, fun h => ⟨h.2, unrestricted σ, hiff.mpr h.1⟩⟩

/-- Vertex-and-arc series over the rationals. -/
abbrev Biv := MvPowerSeries (Fin 2) ℚ
/-- The exponent of a vertex-and-arc monomial. -/
abbrev Exp := Fin 2 →₀ ℕ
/-- The exponent of `xᵘyᵛ`. -/
noncomputable def idx (u v : ℕ) : Exp := Finsupp.single 0 u + Finsupp.single 1 v

private lemma idx_apply (u v : ℕ) : idx u v 0 = u ∧ idx u v 1 = v := by simp [idx]

private lemma idx_eta (e : Exp) : idx (e 0) (e 1) = e := by
  ext i
  fin_cases i <;> simp [idx]

/-- Substitute `x` for an unpaired vertex and `x²y` for an arc. -/
noncomputable def degreeMap : Fin 2 → Biv := ![MvPowerSeries.X 0,
  MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1]

/-- Both substitutions have zero constant term. -/
lemma degreeSubst : MvPowerSeries.HasSubst degreeMap := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i <;> simp [degreeMap]

/-- Convert unpaired-vertex and arc weights to total-vertex and arc weights. -/
noncomputable abbrev E : Biv →ₐ[ℚ] Biv := MvPowerSeries.substAlgHom degreeSubst

private lemma degree_prod (d : Exp) :
    d.prod (fun i k => degreeMap i ^ k) = MvPowerSeries.monomial (idx (d 0 + 2 * d 1) (d 1)) 1 := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [degreeMap, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, MvPowerSeries.X_pow_eq,
    MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul, idx]

private lemma coeff_E (f : Biv) (e : Exp) : MvPowerSeries.coeff e (E f) =
    if 2 * e 1 ≤ e 0 then MvPowerSeries.coeff (idx (e 0 - 2 * e 1) (e 1)) f else 0 := by
  classical
  rw [E, MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst degreeSubst]
  simp_rw [degree_prod, MvPowerSeries.coeff_monomial]
  split_ifs with h
  · let d := idx (e 0 - 2 * e 1) (e 1)
    rw [finsum_eq_single _ d]
    · have he : e = idx (d 0 + 2 * d 1) (d 1) := by
        simp only [d, (idx_apply ..).1, (idx_apply ..).2, Nat.sub_add_cancel h, idx_eta]
      rw [ite_eq_left he, smul_eq_mul, mul_one]
    · intro a ha
      have hne : e ≠ idx (a 0 + 2 * a 1) (a 1) := by
        rintro rfl
        apply ha
        simp only [d, (idx_apply ..).1, (idx_apply ..).2, Nat.add_sub_cancel, idx_eta]
      simp [hne]
  · apply finsum_eq_zero_of_forall_eq_zero
    intro a
    have hne : e ≠ idx (a 0 + 2 * a 1) (a 1) := by
      rintro rfl
      simp [idx] at h
    simp [hne]

private lemma E_injective : Function.Injective E := by
  intro f f' h
  ext e
  have he := congrArg (MvPowerSeries.coeff (idx (e 0 + 2 * e 1) (e 1))) h
  simpa only [coeff_E, (idx_apply ..).1, (idx_apply ..).2, Nat.le_add_left, ite_true,
    Nat.add_sub_cancel, idx_eta] using he

/-- The unrestricted series indexed by unpaired vertices and arcs. -/
def unpairedGF (g : ℕ) : Biv := fun e => (structureCount g 1 1 (e 0 + 2 * e 1) (e 1) : ℚ)

private lemma E_unpairedGF (g : ℕ) : E (unpairedGF g) = genFun g 1 1 := by
  ext e
  rw [coeff_E, coeff_genFun]
  split_ifs with h
  · change (structureCount g 1 1 _ _ : ℚ) = _
    rw [(idx_apply ..).1, (idx_apply ..).2, Nat.sub_add_cancel h]
  · suffices structureCount g 1 1 (e 0) (e 1) = 0 by simp [this]
    apply card_eq_zero.mpr <| filter_eq_empty_iff.mpr ?_
    intro σ _ hσ
    have hle := card_filter_le univ (fun i => σ.1 i ≠ i)
    rw [← GenusZero.two_mul_arcCount, card_univ, Fintype.card_fin, hσ.2.2] at hle
    exact h hle

/-- Discard structures with any unpaired vertex while retaining the arc variable. -/
noncomputable def pairedMap : Fin 2 → PowerSeries ℚ := ![0, PowerSeries.X]

/-- The perfect-matching specialization is a valid formal substitution. -/
lemma pairedSubst : MvPowerSeries.HasSubst pairedMap := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i <;> simp [pairedMap, PowerSeries.X]

/-- Specialize a series to structures with no unpaired vertices. -/
noncomputable abbrev P : Biv →ₐ[ℚ] PowerSeries ℚ := MvPowerSeries.substAlgHom pairedSubst

private lemma P_unpairedGF (g : ℕ) : P (unpairedGF g) = chordSeries g := by
  ext m : 1
  rw [chordSeries, PowerSeries.coeff_mk]
  change MvPowerSeries.coeff (Finsupp.single () m) (P (unpairedGF g)) = _
  rw [P, MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst pairedSubst,
    finsum_eq_single _ (idx 0 m)]
  · simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      (idx_apply ..).1, (idx_apply ..).2, pow_zero, one_mul]
    change (structureCount g 1 1 (_ + 2 * _) _ : ℚ) * PowerSeries.coeff m (PowerSeries.X ^ m) = _
    simp [(idx_apply ..).1, (idx_apply ..).2, saturated]
  · intro d hd
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    change _ • PowerSeries.coeff m ((0 : PowerSeries ℚ) ^ d 0 * PowerSeries.X ^ d 1) = 0
    by_cases h0 : d 0 = 0
    · have h1 : m ≠ d 1 := fun he => hd (by rw [← idx_eta d, h0, ← he])
      simp [h0, PowerSeries.coeff_X_pow, h1]
    · simp [zero_pow h0]

private lemma E0 : E (MvPowerSeries.X 0) = MvPowerSeries.X 0 := MvPowerSeries.substAlgHom_X ..
private lemma E1 : E (MvPowerSeries.X 1) = MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 :=
  MvPowerSeries.substAlgHom_X ..
private lemma P0 : P (MvPowerSeries.X 0) = 0 := MvPowerSeries.substAlgHom_X ..
private lemma P1 : P (MvPowerSeries.X 1) = PowerSeries.X := MvPowerSeries.substAlgHom_X ..

open WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted in
private lemma chord_zero_quadratic : PowerSeries.X * chordSeries 0 ^ 2 - chordSeries 0 + 1 = 0 := by
  have hrna :=
    genFun_zero_functional_equation
    (lam := 1) (r := 1) le_rfl le_rfl
  have hu : MvPowerSeries.X 1 * unpairedGF 0 ^ 2 - (1 - MvPowerSeries.X 0) * unpairedGF 0 + 1 = 0
    := by
    apply E_injective
    rw [map_zero, map_add, map_sub, map_mul, map_mul, map_pow, map_sub, map_one, E0, E1,
      E_unpairedGF]
    have hs : ((1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) : Biv) = 1 - MvPowerSeries.X 0 := by
      change MvPolynomial.coeToMvPowerSeries.ringHom (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2)
        ℚ) = _
      rw [map_sub, map_one]
      exact congrArg (1 - ·) (MvPolynomial.coe_X 0)
    simpa [polyA, polyB, arcMonomial, MvPolynomial.coe_mul, MvPolynomial.coe_pow, hs] using hrna
  have hc := congrArg P hu
  simpa only [map_add, map_sub, map_mul, map_pow, map_zero, map_one, P0, P1, P_unpairedGF,
    sub_zero, one_mul] using hc

/-- Replace one positive-weight object by a nonempty sequence. -/
noncomputable def stretch {ι : Type*} (t : MvPowerSeries ι ℚ) := t * (1 - t)⁻¹

private lemma map_stretch {ι κ : Type*} (F : MvPowerSeries ι ℚ →ₐ[ℚ] MvPowerSeries κ ℚ)
    {t : MvPowerSeries ι ℚ} (ht : t.constantCoeff = 0) (hFt : (F t).constantCoeff = 0) :
    F (stretch t) = stretch (F t) := by
  have ht' : (1 - t).constantCoeff ≠ 0 := by simp [ht]
  have hFt' : (1 - F t).constantCoeff ≠ 0 := by simp [hFt]
  rw [stretch, map_mul, stretch]
  congr 1
  apply (MvPowerSeries.eq_inv_iff_mul_eq_one hFt').mpr
  rw [← map_one F, ← map_sub, ← map_mul, MvPowerSeries.inv_mul_cancel _ ht']

private lemma subst_univ_map {ι κ : Type*} {a : ι → MvPowerSeries κ ℚ}
    (ha : MvPowerSeries.HasSubst a) {v : MvPowerSeries ι ℚ} (hv : PowerSeries.HasSubst v)
    (f : PowerSeries ℚ) : MvPowerSeries.substAlgHom ha (f.subst v) =
      f.subst (MvPowerSeries.substAlgHom ha v) := by
  simpa only [MvPowerSeries.substAlgHom_apply, PowerSeries.subst] using
    MvPowerSeries.subst_comp_subst_apply hv.const ha f

private lemma shape_one : shapeArgument 1 1 =
    stretch ((arcMonomial : Biv) * genFun 0 1 1 ^ 2) := by
  simp only [stretch, shapeArgument, pow_one]
  congr 2
  ring

private lemma chord_shape_of_unrestricted {g : ℕ}
    (hg : genFun g 1 1 = genFun 0 1 1 * (shapeSeries g).subst (shapeArgument 1 1)) :
    chordSeries g = chordSeries 0 * (shapeSeries g).subst
      (stretch (PowerSeries.X * chordSeries 0 ^ 2)) := by
  let v : Biv := MvPowerSeries.X 1 * unpairedGF 0 ^ 2
  have hv : v.constantCoeff = 0 := by simp [v]
  have hs : PowerSeries.HasSubst (stretch v) :=
    .of_constantCoeff_zero (by simp [stretch, hv])
  have hEv : E v = (arcMonomial : Biv) * genFun 0 1 1 ^ 2 := by
    simp only [v, map_mul, map_pow, E1, E_unpairedGF, arcMonomial, MvPolynomial.coe_mul,
      MvPolynomial.coe_X, MvPolynomial.coe_pow]
  have hPv : P v = PowerSeries.X * chordSeries 0 ^ 2 := by
    simp only [v, map_mul, map_pow, P1, P_unpairedGF]
  have hu : unpairedGF g = unpairedGF 0 * (shapeSeries g).subst (stretch v) := by
    apply E_injective
    rw [map_mul, E_unpairedGF, E_unpairedGF, subst_univ_map degreeSubst hs,
      map_stretch E hv (by simp [hEv, arcMonomial]), hEv, ← shape_one]
    exact hg
  have hc := congrArg P hu
  rw [map_mul, P_unpairedGF, P_unpairedGF, subst_univ_map pairedSubst hs,
    map_stretch P hv (by simp [hPv, PowerSeries.X]), hPv] at hc
  exact hc

private lemma cc_arc : MvPowerSeries.constantCoeff (arcMonomial : Biv) = 0 := by
  simp [arcMonomial]

private lemma cc_A {r : ℕ} (hr : 1 ≤ r) : MvPowerSeries.constantCoeff (polyA r : Biv) = 1 := by
  change MvPowerSeries.constantCoeff (MvPolynomial.coeToMvPowerSeries.ringHom (polyA r)) = _
  simp only [polyA, map_add, map_sub, map_one, map_pow]
  change 1 - MvPowerSeries.constantCoeff (arcMonomial : Biv) +
    MvPowerSeries.constantCoeff (arcMonomial : Biv) ^ r = 1
  simp [cc_arc, zero_pow (by omega : r ≠ 0)]

private lemma cc_B (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    MvPowerSeries.constantCoeff (polyB lam r : Biv) = 1 := by
  change MvPowerSeries.constantCoeff (MvPolynomial.coeToMvPowerSeries.ringHom (polyB lam r)) = _
  simp only [polyB, map_add, map_mul, map_sub, map_one, map_pow]
  change (1 - MvPowerSeries.constantCoeff ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) : Biv)) *
    MvPowerSeries.constantCoeff (polyA r : Biv) + MvPowerSeries.constantCoeff (arcMonomial : Biv) ^
      r * _ = 1
  simp [cc_arc, cc_A hr, zero_pow (by omega : r ≠ 0)]

private lemma quadratic_unique {D F t A B : Biv} (ht : t.constantCoeff = 0)
    (hB : B.constantCoeff = 1) (hD : t * D ^ 2 - B * D + A = 0)
    (hF : t * F ^ 2 - B * F + A = 0) : D = F := by
  have h : (D - F) * (t * (D + F) - B) = 0 := by linear_combination hD - hF
  apply sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ?_)
  intro he
  have hcc := congrArg MvPowerSeries.constantCoeff he
  simp [ht, hB] at hcc

private lemma chord_arg_eq (lam r : ℕ) : chordArgument lam r = (arcMonomial : Biv) ^ r *
    (polyA r : Biv) * (polyB lam r : Biv)⁻¹ ^ 2 := by
  rw [chordArgument, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_pow,
    MvPowerSeries.inv_pow]

open WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted in
open WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted in
private lemma genFun_zero_chord {lam r : ℕ} (hl : 1 ≤ lam) (hr : 1 ≤ r) :
    genFun 0 lam r = (polyA r : Biv) * (polyB lam r : Biv)⁻¹ *
      (chordSeries 0).subst (chordArgument lam r) := by
  let z := chordArgument lam r
  let C := (chordSeries 0).subst z
  have hz := hasSubst_chordArgument lam hr
  have hC : z * C ^ 2 - C + 1 = 0 := by
    have h := congrArg (PowerSeries.substAlgHom (R := ℚ) hz) chord_zero_quadratic
    simpa only [map_add, map_sub, map_mul, map_pow, map_zero, map_one,
      PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] using h
  have hB := cc_B lam hr
  have hcancel := MvPowerSeries.mul_inv_cancel (polyB lam r : Biv) (by rw [hB]; decide)
  have hD := genFun_zero_functional_equation hl hr
  rw [MvPolynomial.coe_pow] at hD
  apply quadratic_unique (by simp [cc_arc, zero_pow (by omega : r ≠ 0)]) hB hD
  change _ * (_ * _ * C) ^ 2 - _ * (_ * _ * C) + _ = 0
  change chordArgument lam r * C ^ 2 - C + 1 = 0 at hC
  rw [chord_arg_eq] at hC
  linear_combination (polyA r : Biv) * hC - (polyA r : Biv) * C * hcancel

private lemma shape_arg_eq {lam r : ℕ} (hl : 1 ≤ lam) (hr : 1 ≤ r) :
    shapeArgument lam r = stretch (chordArgument lam r *
      (chordSeries 0).subst (chordArgument lam r) ^ 2) := by
  let A : Biv := polyA r
  let M : Biv := arcMonomial
  let t := M ^ r
  let D := genFun 0 lam r
  let q := chordArgument lam r * (chordSeries 0).subst (chordArgument lam r) ^ 2
  have hA : A = 1 - M + t := by
    change MvPolynomial.coeToMvPowerSeries.ringHom (polyA r) = _
    rw [polyA, map_add, map_sub, map_one, map_pow]
    rfl
  have hnum : t * D ^ 2 = A * q := by
    dsimp only [t, D, A, M, q]
    rw [genFun_zero_chord hl hr]
    simp only [chord_arg_eq]
    ring
  have hden : 1 - M - t * (D ^ 2 - 1) = A * (1 - q) := by
    linear_combination -hA - hnum
  have hunit := MvPowerSeries.mul_inv_cancel A (by rw [cc_A hr]; decide)
  rw [shapeArgument, MvPolynomial.coe_pow]
  change t * D ^ 2 * (1 - M - t * (D ^ 2 - 1))⁻¹ = q * (1 - q)⁻¹
  rw [hnum, hden, MvPowerSeries.mul_inv_rev]
  linear_combination q * (1 - q)⁻¹ * hunit

/-- The shape identity for all admissible parameters implies the chord identity without a
separate inflation argument for perfect matchings. -/
theorem chord_of_shape {g lam r : ℕ} (hl : 1 ≤ lam) (hr : 1 ≤ r)
    (hshape : genFun g lam r = genFun 0 lam r * (shapeSeries g).subst (shapeArgument lam r))
    (hone : genFun g 1 1 = genFun 0 1 1 * (shapeSeries g).subst (shapeArgument 1 1)) :
    genFun g lam r = (polyA r : Biv) * (polyB lam r : Biv)⁻¹ *
      (chordSeries g).subst (chordArgument lam r) := by
  let z := chordArgument lam r
  let F : PowerSeries ℚ →ₐ[ℚ] Biv := PowerSeries.substAlgHom (hasSubst_chordArgument lam hr)
  let t : PowerSeries ℚ := PowerSeries.X * chordSeries 0 ^ 2
  have ht : MvPowerSeries.constantCoeff t = 0 := by simp [t, PowerSeries.X]
  have hFt : F t = z * (chordSeries 0).subst z ^ 2 := by
    simp only [t, map_mul, map_pow, F, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom, z]
  have ht' : PowerSeries.HasSubst (stretch t) := .of_constantCoeff_zero (by simp [stretch, ht])
  have hmap : F (stretch t) = shapeArgument lam r := by
    rw [map_stretch F ht (by simp [hFt, z, constantCoeff_chordArgument lam hr]), hFt,
      shape_arg_eq hl hr]
  have hcomp := PowerSeries.substAlgHom_comp_substAlgHom_apply ht'
    (hasSubst_chordArgument lam hr) (shapeSeries g)
  simp only [PowerSeries.coe_substAlgHom] at hcomp
  have hch := congrArg F (chord_shape_of_unrestricted hone)
  rw [map_mul] at hch
  simp only [F, PowerSeries.coe_substAlgHom] at hch hmap
  change (chordSeries g).subst z = (chordSeries 0).subst z *
    PowerSeries.subst z ((shapeSeries g).subst (stretch t)) at hch
  rw [hcomp] at hch
  change PowerSeries.subst z (stretch t) = shapeArgument lam r at hmap
  rw [hmap] at hch
  rw [hshape, genFun_zero_chord hl hr, hch, mul_assoc]

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition
