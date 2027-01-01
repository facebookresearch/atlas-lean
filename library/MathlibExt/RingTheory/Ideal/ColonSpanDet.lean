/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_Ideal_colon_span_eq_sup_span_det_of_isWeaklyRegular.lean`
and
`P2M/Sol/S_Ideal_colon_span_eq_sup_span_det_of_isWeaklyRegular.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Data.Finset.Preimage
import Mathlib.Order.Sum.Order
import MathlibExt.Algebra.Homology.KoszulComplexFamily
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.FiveLemma
import Mathlib.Order.Hom.Lex
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
# Colon ideals of a weakly regular span and a determinant

Let `x f : Fin n → P` with `f = g • x` for an `n × n` matrix `g`, and suppose the ideal
`(f)` contains a weakly regular sequence of length `n`. Using Koszul homology we show
`(f) : (x) = (f) + (det g)` and `(f) : (det g) = (x)`.

## References

* A. Corso, C. Polini and W. V. Vasconcelos, *Links of prime ideals*, Math. Proc. Cambridge
  Philos. Soc. 115 (1994), 431–436, Theorem 2.5.
* D. G. Northcott, *A homological investigation of a certain residual ideal*, Math. Ann. 150
  (1963), 99–110.
-/


namespace ColonSpanDet

open Finset

namespace Koszul

universe u v

section Sign

variable (P : Type u) [CommRing P] {I : Type} [LinearOrder I]

def sgn (i : I) (T : Finset I) : P := (-1) ^ (T.filter (· < i)).card

theorem sgn_mul_self (i : I) (T : Finset I) : sgn P i T * sgn P i T = 1 := by
  rw [sgn, ← pow_add, ← two_mul, pow_mul]; simp

theorem sgn_insert_of_lt {i j : I} {T : Finset I} (hj : j ∉ T) (h : j < i) :
    sgn P i (insert j T) = -sgn P i T := by
  rw [sgn, sgn, filter_insert, ite_eq_left h, card_insert_of_notMem (by simp [hj]), pow_succ]
  ring

theorem sgn_insert_of_not_lt {i j : I} {T : Finset I} (h : ¬j < i) :
    sgn P i (insert j T) = sgn P i T := by
  rw [sgn, sgn, filter_insert, ite_eq_right h]

end Sign

section Chains

variable {P : Type u} [CommRing P] {I : Type} (M : Type v) [AddCommGroup M] [Module P M]

def C (p : ℕ) : Submodule P (Finset I → M) where
  carrier := {m | ∀ T, T.card ≠ p → m T = 0}
  add_mem' ha hb T hT := by simp [ha T hT, hb T hT]
  zero_mem' _ _ := rfl
  smul_mem' c m hm T hT := by simp [hm T hT]

theorem single_mem_C [DecidableEq I] {p : ℕ} (S : Finset I) (hS : S.card = p) (m : M) :
    Pi.single S m ∈ C (P := P) (I := I) M p :=
  fun T hT => Pi.single_eq_of_ne (M := fun _ => M) (fun h : T = S => hT (by rw [h, hS])) m

/-- If `S` is the only finite set of cardinality `p`, a chain supported on finite sets of
cardinality `p` is supported at `S`. -/
private theorem single_eq_self_of_mem_C [DecidableEq I] {p : ℕ} {S : Finset I}
    (hS : ∀ T : Finset I, T.card = p → T = S) {m : Finset I → M} (hm : m ∈ C (P := P) M p) :
    Pi.single S (m S) = m := by
  funext T
  by_cases hT : T = S
  · rw [hT, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hT, hm T (mt (hS T) hT)]

end Chains

section Differential

variable {P : Type u} [CommRing P] {I : Type} [LinearOrder I] [Fintype I]
variable (x : I → P) (M : Type v) [AddCommGroup M] [Module P M]

def coef (i : I) (T : Finset I) : P := if i ∈ T then 0 else sgn P i T * x i

omit [Fintype I] in
theorem coef_of_mem {i : I} {T : Finset I} (h : i ∈ T) : coef x i T = 0 := ite_eq_left h

omit [Fintype I] in
theorem coef_of_not_mem {i : I} {T : Finset I} (h : i ∉ T) : coef x i T = sgn P i T * x i
    := ite_eq_right h

private def d : (Finset I → M) →ₗ[P] (Finset I → M) :=
  ∑ i : I, LinearMap.pi fun T => coef x i T • LinearMap.proj (insert i T)

theorem d_apply (m : Finset I → M) (T : Finset I) :
    d x M m T = ∑ i, coef x i T • m (insert i T) := by
  simp [d, LinearMap.sum_apply]

theorem d_d (m : Finset I → M) : d x M (d x M m) = 0 := by
  classical
  funext U
  simp only [d_apply, Pi.zero_apply, smul_sum, smul_smul]
  rw [← sum_product' univ univ
      (fun j i => (coef x j U * coef x i (insert j U)) • m (insert i (insert j U)))]
  refine sum_involution (fun ji _ => (ji.2, ji.1)) ?_ ?_ (fun _ _ => by simp) (fun _ _ => rfl)
  · rintro ⟨j, i⟩ -
    dsimp only
    rcases eq_or_ne j i with rfl | hne
    · rw [coef_of_mem x (mem_insert_self j U)]; simp
    rw [insert_comm i j U]
    by_cases hj : j ∈ U
    · rw [coef_of_mem x hj, coef_of_mem x (mem_insert_of_mem hj)]; simp
    by_cases hi : i ∈ U
    · rw [coef_of_mem x hi, coef_of_mem x (mem_insert_of_mem hi)]; simp
    have hij : i ∉ insert j U := by simp [hi, hne.symm]
    have hji : j ∉ insert i U := by simp [hj, hne]
    rw [coef_of_not_mem x hj, coef_of_not_mem x hij, coef_of_not_mem x hi, coef_of_not_mem x hji,
      ← add_smul]
    rcases hne.lt_or_gt with h | h
    · rw [sgn_insert_of_lt P hj h, sgn_insert_of_not_lt P (not_lt.mpr h.le)]
      convert zero_smul P (m (insert j (insert i U))) using 2; ring
    · rw [sgn_insert_of_not_lt P (not_lt.mpr h.le), sgn_insert_of_lt P hi h]
      convert zero_smul P (m (insert j (insert i U))) using 2; ring
  · rintro ⟨j, i⟩ - hne
    simp only [ne_eq, Prod.mk.injEq, not_and]
    rintro rfl
    exfalso; apply hne; dsimp only
    rw [coef_of_mem x (mem_insert_self _ U)]; simp

theorem d_mem_C {p : ℕ} {m : Finset I → M} (hm : m ∈ C (P := P) M (p + 1)) :
    d x M m ∈ C (P := P) M p := by
  intro T hT
  rw [d_apply]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ T
  · rw [coef_of_mem x hi, zero_smul]
  · rw [hm _ (by rw [card_insert_of_notMem hi]; omega), smul_zero]

def Z (p : ℕ) : Submodule P (Finset I → M) := C M p ⊓ LinearMap.ker (d x M)

def B (p : ℕ) : Submodule P (Finset I → M) := (C M (p + 1)).map (d x M)

theorem B_le_Z (p : ℕ) : B x M p ≤ Z x M p := by
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨d_mem_C x M hm, by simp [LinearMap.mem_ker, d_d]⟩

abbrev H (p : ℕ) : Type (max v 0) := Z x M p ⧸ (B x M p).comap (Z x M p).subtype

example (p : ℕ) : Module P (H x M p) := inferInstance

end Differential

end Koszul

namespace Koszul

universe u' v'

section Complex

variable {P : Type u'} [CommRing P] {I : Type} [LinearOrder I] [Fintype I]
variable (x : I → P) (M : Type v') [AddCommGroup M] [Module P M]

theorem d_eq_zero_of_mem_C_zero {m : Finset I → M} (hm : m ∈ C (P := P) (I := I) M 0) :
    d x M m = 0 := by
  funext T
  rw [d_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ T
  · rw [coef_of_mem x hi, zero_smul]
  · rw [hm _ (by rw [Finset.card_insert_of_notMem hi]; omega), smul_zero]

end Complex

section Functoriality

variable {P : Type u'} [CommRing P]
variable {I : Type} [LinearOrder I] [Fintype I] {J : Type} [LinearOrder J] [Fintype J]
variable {L : Type} [LinearOrder L] [Fintype L]
variable {x : I → P} {M : Type v'} [AddCommGroup M] [Module P M]
variable {y : J → P} {N : Type v'} [AddCommGroup N] [Module P N]
variable {w : L → P} {O : Type v'} [AddCommGroup O] [Module P O]

variable (x M y N) in
structure HMap where
  toLinearMap : (Finset I → M) →ₗ[P] (Finset J → N)
  map_Z : ∀ p, Z x M p ≤ (Z y N p).comap toLinearMap
  map_B : ∀ p, B x M p ≤ (B y N p).comap toLinearMap

namespace HMap

def mapZ (f : HMap x M y N) (p : ℕ) : Z x M p →ₗ[P] Z y N p :=
  f.toLinearMap.restrict fun _ hz => f.map_Z p hz

@[scoped simp] theorem coe_mapZ (f : HMap x M y N) (p : ℕ) (z : Z x M p) :
    (f.mapZ p z : Finset J → N) = f.toLinearMap z := rfl

def mapH (f : HMap x M y N) (p : ℕ) : H x M p →ₗ[P] H y N p :=
  Submodule.mapQ _ _ (f.mapZ p) fun _ hz => f.map_B p hz

@[scoped simp] theorem mapH_mk (f : HMap x M y N) (p : ℕ) (z : Z x M p) :
    f.mapH p (Submodule.Quotient.mk z) = Submodule.Quotient.mk (f.mapZ p z) := rfl

variable (x M) in
protected def id : HMap x M x M where
  toLinearMap := LinearMap.id
  map_Z _ _ hz := hz
  map_B _ _ hz := hz

def comp (g : HMap y N w O) (f : HMap x M y N) : HMap x M w O where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  map_Z p _ hz := g.map_Z p (f.map_Z p hz)
  map_B p _ hz := g.map_B p (f.map_B p hz)

@[scoped simp] theorem id_toLinearMap : (HMap.id x M).toLinearMap = LinearMap.id := rfl

theorem mapH_id (p : ℕ) : (HMap.id x M).mapH p = LinearMap.id := by
  ext; rfl

theorem mapH_comp (g : HMap y N w O) (f : HMap x M y N) (p : ℕ) :
    (g.comp f).mapH p = g.mapH p ∘ₗ f.mapH p := by
  ext; rfl

theorem mapH_congr {f g : HMap x M y N} (h : f.toLinearMap = g.toLinearMap) (p : ℕ) :
    f.mapH p = g.mapH p := by
  ext z
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, mapH_mk]
  congr 1; ext1; simp [h]

def mapHEquiv (f : HMap x M y N) (g : HMap y N x M)
    (hfg : g.toLinearMap ∘ₗ f.toLinearMap = LinearMap.id)
    (hgf : f.toLinearMap ∘ₗ g.toLinearMap = LinearMap.id) (p : ℕ) : H x M p ≃ₗ[P] H y N p :=
  LinearEquiv.ofLinearMap (f.mapH p) (g.mapH p)
    (by rw [← mapH_comp, mapH_congr (f := f.comp g) (g := HMap.id y N) hgf, mapH_id])
    (by rw [← mapH_comp, mapH_congr (f := g.comp f) (g := HMap.id x M) hfg, mapH_id])

@[scoped simp] theorem mapHEquiv_apply (f : HMap x M y N) (g : HMap y N x M) (hfg hgf) (p : ℕ)
    (z : H x M p) : f.mapHEquiv g hfg hgf p z = f.mapH p z := rfl

@[scoped simp] theorem mapHEquiv_symm_apply (f : HMap x M y N) (g : HMap y N x M) (hfg hgf) (p : ℕ)
    (z : H y N p) : (f.mapHEquiv g hfg hgf p).symm z = g.mapH p z := rfl

end HMap
open scoped ColonSpanDet.Koszul.HMap

variable (x M y N) in
structure ChainMap where
  toLinearMap : (Finset I → M) →ₗ[P] (Finset J → N)
  comm : toLinearMap ∘ₗ d x M = d y N ∘ₗ toLinearMap
  map_C : ∀ p, C (P := P) (I := I) M p ≤ (C (P := P) (I := J) N p).comap toLinearMap

namespace ChainMap

theorem comm_apply (f : ChainMap x M y N) (m : Finset I → M) :
    f.toLinearMap (d x M m) = d y N (f.toLinearMap m) :=
  congr($f.comm m)

def toHMap (f : ChainMap x M y N) : HMap x M y N where
  toLinearMap := f.toLinearMap
  map_Z p m hm := ⟨f.map_C p hm.1, by
    change d y N (f.toLinearMap m) = 0
    rw [← f.comm_apply, LinearMap.mem_ker.mp hm.2, map_zero]⟩
  map_B p m hm := by
    obtain ⟨m', hm', rfl⟩ := hm
    exact ⟨f.toLinearMap m', f.map_C _ hm', (f.comm_apply m').symm⟩

@[scoped simp] theorem toHMap_toLinearMap (f : ChainMap x M y N) :
    f.toHMap.toLinearMap = f.toLinearMap := rfl

abbrev mapH (f : ChainMap x M y N) (p : ℕ) : H x M p →ₗ[P] H y N p := f.toHMap.mapH p

variable (x M) in
protected def id : ChainMap x M x M where
  toLinearMap := LinearMap.id
  comm := rfl
  map_C _ _ hm := hm

def comp (g : ChainMap y N w O) (f : ChainMap x M y N) : ChainMap x M w O where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  comm := by rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc]
  map_C p _ hm := g.map_C p (f.map_C p hm)

variable (x) in
def ofLinearMap {M' : Type v'} [AddCommGroup M'] [Module P M'] (φ : M →ₗ[P] M') :
    ChainMap x M x M' where
  toLinearMap := φ.compLeft (Finset I)
  comm := by
    refine LinearMap.ext fun m => funext fun T => ?_
    simp [d_apply, map_sum, map_smul]
  map_C p m hm T hT := by
    change φ (m T) = 0
    rw [hm T hT, map_zero]

@[scoped simp] theorem ofLinearMap_apply {M' : Type v'} [AddCommGroup M'] [Module P M']
    (φ : M →ₗ[P] M')
    (m : Finset I → M) (T : Finset I) : (ofLinearMap x φ).toLinearMap m T = φ (m T) := rfl

end ChainMap
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap

end Functoriality
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap

end Koszul
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

namespace Koszul

universe u' v'

section Reindex

variable {P : Type u'} [CommRing P]
variable {I : Type} [LinearOrder I] [Fintype I] {J : Type} [LinearOrder J] [Fintype J]
variable (M : Type v') [AddCommGroup M] [Module P M]

variable (P) in
def reindexLin (e : I ≃ J) : (Finset J → M) ≃ₗ[P] (Finset I → M) where
  toFun m S := m (S.map e.toEmbedding)
  invFun m T := m (T.map e.symm.toEmbedding)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv m := by funext T; simp [Finset.map_map]
  right_inv m := by funext S; simp [Finset.map_map]

omit [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J] in
@[scoped simp] theorem reindexLin_apply (e : I ≃ J) (m : Finset J → M) (S : Finset I) :
    reindexLin P M e m S = m (S.map e.toEmbedding) := rfl

omit [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J] in
@[scoped simp] theorem reindexLin_symm (e : I ≃ J) :
    (reindexLin P M e).symm = reindexLin P M e.symm := rfl

omit [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J] in
/-- Relabelling along an equivalence `e` keeps chains supported on finite sets of cardinality `p`
supported on finite sets of cardinality `p`. -/
theorem reindexLin_mem_C (e : I ≃ J) {p : ℕ} {m : Finset J → M}
    (hm : m ∈ C (P := P) (I := J) M p) : reindexLin P M e m ∈ C (P := P) (I := I) M p :=
  fun S hS => hm _ (by rwa [Finset.card_map])

private theorem neg_one_pow_mul_self (n : ℕ) : ((-1 : P) ^ n) * (-1) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

omit [Fintype I] [Fintype J] in
/-- For a strictly monotone embedding `e`, the sign of `e i` relative to the image of `T` under
`e` is the sign of `i` relative to `T`. -/
private theorem sgn_map {e : I ↪ J} (he : StrictMono e) (i : I) (T : Finset I) :
    sgn P (e i) (T.map e) = sgn P i T := by
  rw [sgn, sgn, Finset.filter_map, Finset.card_map]
  simp only [Function.comp_def, he.lt_iff_lt]

omit [Fintype I] [Fintype J] in
/-- For a strictly monotone embedding `e` and a family `x` on its codomain, the differential
coefficient of `x` at `e i` and the image of `T` under `e` is the coefficient of the restricted
family `x ∘ e` at `i` and `T`. -/
private theorem coef_map {e : I ↪ J} (he : StrictMono e) (x : J → P) (i : I) (T : Finset I) :
    coef x (e i) (T.map e) = coef (fun i => x (e i)) i T := by
  simp only [coef, Finset.mem_map', sgn_map he]

/-- An equivalence `e` of linear orders is sign-compatible over `P` when, for some `ε` with
`ε * ε = 1`, the sign of `e i` relative to the image of `T` is `ε ^ T.card` times the sign of `i`
relative to `T`, for every finite `T` and every `i ∉ T`. -/
private def SgnCompat (P : Type u') [CommRing P] (e : I ≃ J) : Prop :=
  ∃ ε : P, ε * ε = 1 ∧ ∀ (i : I) (T : Finset I), i ∉ T →
    sgn P (e i) (T.map e.toEmbedding) = ε ^ T.card * sgn P i T

omit [Fintype I] [Fintype J] in
/-- A strictly monotone equivalence is sign-compatible, with `ε = 1`. -/
private theorem SgnCompat.of_strictMono {e : I ≃ J} (he : StrictMono e) : SgnCompat P e :=
  ⟨1, one_mul 1, fun i T _ => by
    rw [one_pow, one_mul]; exact sgn_map (e := e.toEmbedding) he i T⟩

omit [Fintype I] [Fintype J] in
/-- A strictly antitone equivalence is sign-compatible, with `ε = -1`. -/
private theorem SgnCompat.of_strictAnti {e : I ≃ J} (he : StrictAnti e) : SgnCompat P e := by
  refine ⟨-1, by simp, fun i T hi => ?_⟩
  have hgt : (T.filter fun j => ¬j < i) = T.filter fun j => i < j :=
    Finset.filter_congr fun j hj =>
      ⟨fun h => lt_of_le_of_ne (not_lt.mp h) (ne_of_mem_of_not_mem hj hi).symm,
        fun h => not_lt.mpr h.le⟩
  rw [sgn, sgn, Finset.filter_map, Finset.card_map,
    ← Finset.card_filter_add_card_filter_not (s := T) (· < i), hgt, pow_add, mul_right_comm,
    neg_one_pow_mul_self, one_mul]
  simp only [Function.comp_def, Equiv.coe_toEmbedding, he.lt_iff_gt]

omit [Fintype I] [Fintype J] in
/-- The inverse of a sign-compatible equivalence is sign-compatible. -/
private theorem SgnCompat.symm {e : I ≃ J} (he : SgnCompat P e) : SgnCompat P e.symm := by
  obtain ⟨ε, hε, hs⟩ := he
  refine ⟨ε, hε, fun j S hj => ?_⟩
  have h := hs (e.symm j) (S.map e.symm.toEmbedding) (mt (Finset.mem_map' _).mp hj)
  rw [Finset.card_map, Equiv.apply_symm_apply, Finset.map_map,
    Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding, Finset.map_refl] at h
  rw [h, ← mul_assoc, pow_mul_pow_eq_one _ hε, one_mul]

/-- If `w = x ∘ e` and `ε` is a sign with which the equivalence `e` is sign-compatible, then
relabelling chains along `e` commutes with the Koszul differentials of `x` and `w` up to the
factor `ε ^ T.card` at each finite set `T`. -/
private theorem d_reindexLin {e : I ≃ J} {ε : P} (hε : ε * ε = 1)
    (hs : ∀ (i : I) (T : Finset I), i ∉ T →
      sgn P (e i) (T.map e.toEmbedding) = ε ^ T.card * sgn P i T)
    {x : J → P} {w : I → P} (hw : ∀ i, w i = x (e i)) (m : Finset J → M) (T : Finset I) :
    d w M (reindexLin P M e m) T = ε ^ T.card • d x M m (T.map e.toEmbedding) := by
  rw [d_apply, d_apply, Finset.smul_sum]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [reindexLin_apply, Finset.map_insert, Equiv.coe_toEmbedding, smul_smul]
  have hi' : e i ∈ T.map e.toEmbedding ↔ i ∈ T := Finset.mem_map' _
  by_cases hi : i ∈ T
  · rw [coef_of_mem _ hi, coef_of_mem _ (hi'.mpr hi), mul_zero]
  · rw [coef_of_not_mem _ hi, coef_of_not_mem _ (mt hi'.mp hi), hs i T hi, hw, ← mul_assoc,
      ← mul_assoc, pow_mul_pow_eq_one _ hε, one_mul]

/-- For a sign-compatible equivalence `e` and families with `w = x ∘ e`, relabelling chains along
`e` is a map of Koszul homology data from `x` to `w`. -/
private def reindex (e : I ≃ J) (he : SgnCompat P e) {x : J → P} {w : I → P}
    (hw : ∀ i, w i = x (e i)) : HMap x M w M where
  toLinearMap := reindexLin P M e
  map_Z p m hm := by
    obtain ⟨ε, hε, hs⟩ := he
    refine ⟨reindexLin_mem_C M e hm.1, funext fun T => ?_⟩
    change d w M (reindexLin P M e m) T = 0
    rw [d_reindexLin M hε hs hw, LinearMap.mem_ker.mp hm.2, Pi.zero_apply, smul_zero]
  map_B p m hm := by
    obtain ⟨ε, hε, hs⟩ := he
    obtain ⟨m', hm', rfl⟩ := hm
    refine ⟨ε ^ p • reindexLin P M e m', Submodule.smul_mem _ _ (reindexLin_mem_C M e hm'),
      funext fun T => ?_⟩
    rw [LinearMap.map_smul, Pi.smul_apply, d_reindexLin M hε hs hw, smul_smul]
    change _ = d x M m' (T.map e.toEmbedding)
    by_cases hT : T.card = p
    · rw [hT, pow_mul_pow_eq_one _ hε, one_smul]
    · rw [d_mem_C x M hm' _ (by rwa [Finset.card_map]), smul_zero]

/-- For a sign-compatible equivalence `e` and families with `w = x ∘ e`, relabelling along `e` is
bijective on Koszul homology in every degree. -/
private theorem reindex_mapH_bijective (e : I ≃ J) (he : SgnCompat P e) {x : J → P} {w : I → P}
    (hw : ∀ i, w i = x (e i)) (p : ℕ) : Function.Bijective ((reindex M e he hw).mapH p) :=
  ((reindex M e he hw).mapHEquiv
    (reindex M e.symm he.symm fun j => by rw [hw, Equiv.apply_symm_apply])
    (LinearMap.ext fun m => (reindexLin P M e).symm_apply_apply m)
    (LinearMap.ext fun m => (reindexLin P M e).apply_symm_apply m) p).bijective

end Reindex
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

section Ends

variable {P : Type u'} [CommRing P] {I : Type} [LinearOrder I] [Fintype I]
variable (x : I → P) (M : Type v') [AddCommGroup M] [Module P M]

omit [LinearOrder I] in
theorem C_eq_bot_of_card_lt {p : ℕ} (hp : Fintype.card I < p) : C (P := P) (I := I) M p = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun m hm => funext fun T => hm T ?_
  have := Finset.card_le_univ T
  omega

theorem subsingleton_H_of_card_lt {p : ℕ} (hp : Fintype.card I < p) : Subsingleton (H x M p) := by
  have hZ : ∀ z : Z x M p, z = 0 := fun z => by
    have h : (z : Finset I → M) ∈ C (P := P) (I := I) M p := z.2.1
    rw [C_eq_bot_of_card_lt M hp, Submodule.mem_bot] at h
    exact Subtype.ext h
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [hZ a, hZ b]

omit [Fintype I] in
private theorem coef_smul_of_forall_smul_eq_zero {m : M} (hm : ∀ i, x i • m = 0) (i : I)
    (T : Finset I) : coef x i T • m = 0 := by
  by_cases hi : i ∈ T
  · rw [coef_of_mem x hi, zero_smul]
  · rw [coef_of_not_mem x hi, mul_smul, hm i, smul_zero]

private theorem d_apply_univ_erase (m : Finset I → M) (i : I) :
    d x M m (univ.erase i) = (sgn P i (univ.erase i) * x i) • m univ := by
  rw [d_apply, Finset.sum_eq_single i, coef_of_not_mem x (Finset.notMem_erase i univ),
    Finset.insert_erase (Finset.mem_univ i)]
  · intro j _ hji
    rw [coef_of_mem x (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩), zero_smul]
  · exact fun h => absurd (Finset.mem_univ i) h

private theorem smul_apply_univ_eq_zero {m : Finset I → M} (hm : d x M m = 0) (i : I) :
    x i • m univ = 0 := by
  have h : (sgn P i (univ.erase i) * x i) • m univ = 0 := by
    rw [← d_apply_univ_erase, hm, Pi.zero_apply]
  calc x i • m univ = sgn P i (univ.erase i) • ((sgn P i (univ.erase i) * x i) • m univ) := by
        rw [smul_smul, ← mul_assoc, sgn_mul_self, one_mul]
    _ = 0 := by rw [h, smul_zero]

private theorem d_single_univ (m : Submodule.torsionBySet P M (Set.range x)) :
    d x M (Pi.single (univ : Finset I) (m : M)) = 0 := by
  funext T
  rw [d_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : insert i T = univ
  · rw [h, Pi.single_eq_same]
    exact coef_smul_of_forall_smul_eq_zero x M
      (fun j => (Submodule.mem_torsionBySet_iff _ _).mp m.2 ⟨x j, j, rfl⟩) i T
  · rw [Pi.single_eq_of_ne h, smul_zero]

/-- Evaluation at the full index set identifies the Koszul cycles of `x` on `M` in the top degree
`Fintype.card I` with the elements of `M` killed by every member of the family `x`. -/
private def topCycleEquiv :
    Z x M (Fintype.card I) ≃ₗ[P] Submodule.torsionBySet P M (Set.range x) where
  toFun z := ⟨(z : Finset I → M) univ, (Submodule.mem_torsionBySet_iff _ _).mpr (by
    rintro ⟨_, i, rfl⟩; exact smul_apply_univ_eq_zero x M (LinearMap.mem_ker.mp z.2.2) i)⟩
  invFun m := ⟨Pi.single (univ : Finset I) (m : M), single_mem_C M univ Finset.card_univ (m : M),
    LinearMap.mem_ker.mpr (d_single_univ x M m)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := Subtype.ext (single_eq_self_of_mem_C M (fun _ => Finset.eq_univ_of_card _) z.2.1)
  right_inv m := Subtype.ext (Pi.single_eq_same (M := fun _ : Finset I => M) univ (m : M))

private theorem comap_B_top_eq_bot :
    (B x M (Fintype.card I)).comap (Z x M (Fintype.card I)).subtype = ⊥ := by
  rw [B, C_eq_bot_of_card_lt M (p := Fintype.card I + 1) (Nat.lt_succ_self _), Submodule.map_bot,
    Submodule.comap_bot, Submodule.ker_subtype]

def HTopEquiv :
    H x M (Fintype.card I) ≃ₗ[P] Submodule.torsionBySet P M (Set.range x) :=
  (Submodule.quotEquivOfEqBot _ (comap_B_top_eq_bot x M)).trans (topCycleEquiv x M)

theorem HTopEquiv_mk (z : Z x M (Fintype.card I)) :
    (HTopEquiv x M (Submodule.Quotient.mk z) : M) = (z : Finset I → M) Finset.univ := by
  rfl

omit [Fintype I] in
private theorem sgn_emptyset (i : I) : sgn P i ∅ = 1 := by
  simp [sgn]

private def zeroCycleEquiv : Z x M 0 ≃ₗ[P] M where
  toFun z := (z : Finset I → M) ∅
  invFun m := ⟨Pi.single (∅ : Finset I) m, single_mem_C M ∅ Finset.card_empty m,
    LinearMap.mem_ker.mpr (d_eq_zero_of_mem_C_zero x M (single_mem_C M ∅ Finset.card_empty m))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := Subtype.ext (single_eq_self_of_mem_C M (fun _ => Finset.card_eq_zero.mp) z.2.1)
  right_inv m := Pi.single_eq_same (M := fun _ : Finset I => M) ∅ m

private theorem zeroCycleEquiv_apply (z : Z x M 0) :
    zeroCycleEquiv x M z = (z : Finset I → M) ∅ := rfl

private theorem coe_zeroCycleEquiv_symm (m : M) :
    (((zeroCycleEquiv x M).symm m : Z x M 0) : Finset I → M) = Pi.single (∅ : Finset I) m := rfl

private theorem single_empty_smul_mem_B (i : I) (n : M) :
    Pi.single (∅ : Finset I) (x i • n) ∈ B x M 0 := by
  refine ⟨Pi.single ({i} : Finset I) n, single_mem_C M {i} (Finset.card_singleton i) n, ?_⟩
  funext T
  by_cases hT : T = ∅
  · rw [hT, Pi.single_eq_same, d_apply, Finset.sum_eq_single i]
    · rw [Finset.insert_empty, Pi.single_eq_same, coef_of_not_mem x (Finset.notMem_empty i),
        sgn_emptyset, one_mul]
    · intro j _ hji
      rw [Finset.insert_empty, Pi.single_eq_of_ne (Finset.singleton_injective.ne hji), smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  · rw [Pi.single_eq_of_ne hT]
    exact d_mem_C x M (p := 0) (single_mem_C M {i} (Finset.card_singleton i) n) T
      fun h => hT (Finset.card_eq_zero.mp h)

private theorem map_zeroCycleEquiv_comap_B :
    ((B x M 0).comap (Z x M 0).subtype).map (zeroCycleEquiv x M : Z x M 0 →ₗ[P] M) =
      Ideal.span (Set.range x) • ⊤ := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun z hz => ?_)
    (Submodule.smul_le.mpr fun r hr n _ => ?_)
  · obtain ⟨m, -, hmz⟩ := hz
    have hz0 : d x M m ∅ = (z : Finset I → M) ∅ := congr_fun hmz ∅
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, zeroCycleEquiv_apply, ← hz0, d_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [coef_of_not_mem x (Finset.notMem_empty i)]
    exact Submodule.smul_mem_smul
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))) Submodule.mem_top
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hr
    rw [Finset.sum_smul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_smul]
    refine Submodule.smul_mem _ _ ⟨(zeroCycleEquiv x M).symm (x i • n), ?_,
      (zeroCycleEquiv x M).apply_symm_apply _⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.subtype_apply,
      coe_zeroCycleEquiv_symm]
    exact single_empty_smul_mem_B x M i n

def HZeroEquiv : H x M 0 ≃ₗ[P] M ⧸ (Ideal.span (Set.range x) • ⊤ : Submodule P M) := by
  exact Submodule.Quotient.equiv _ _ (zeroCycleEquiv x M) (map_zeroCycleEquiv_comap_B x M)

theorem HZeroEquiv_mk (z : Z x M 0) :
    HZeroEquiv x M (Submodule.Quotient.mk z) = Submodule.Quotient.mk ((z : Finset I → M) ∅) := by
  rfl

theorem HZeroEquiv_mapH {M' : Type v'} [AddCommGroup M'] [Module P M'] (φ : M →ₗ[P] M')
    (h : H x M 0) :
    HZeroEquiv x M' ((ChainMap.ofLinearMap x φ).mapH 0 h) =
      Submodule.mapQ _ _ φ (fun m hm => by
        refine Submodule.smul_induction_on hm (fun r hr n _ => ?_) fun a b ha hb => add_mem ha hb
        rw [Submodule.mem_comap, map_smul]
        exact Submodule.smul_mem_smul hr Submodule.mem_top) (HZeroEquiv x M h) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rfl

theorem HTopEquiv_mapH {M' : Type v'} [AddCommGroup M'] [Module P M'] (φ : M →ₗ[P] M')
    (h : H x M (Fintype.card I)) :
    (HTopEquiv x M' ((ChainMap.ofLinearMap x φ).mapH _ h) : M') = φ (HTopEquiv x M h) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rfl

end Ends
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

section Htpy

variable (P : Type u') [CommRing P] {I : Type} [LinearOrder I] [Fintype I]
variable (M : Type v') [AddCommGroup M] [Module P M]

def contract (i : I) : (Finset I → M) →ₗ[P] (Finset I → M) where
  toFun m T := if i ∈ T then sgn P i (T.erase i) • m (T.erase i) else 0
  map_add' m m' := by funext T; by_cases h : i ∈ T <;> simp [h]
  map_smul' c m := by funext T; by_cases h : i ∈ T <;> simp [h, smul_comm c]

omit [Fintype I] in
theorem contract_apply (i : I) (m : Finset I → M) (T : Finset I) :
    contract P M i m T = if i ∈ T then sgn P i (T.erase i) • m (T.erase i) else 0 := rfl

variable {P M} (x : I → P)

theorem d_contract_add_contract_d (i : I) (m : Finset I → M) :
    d x M (contract P M i m) + contract P M i (d x M m) = x i • m := by
  funext T
  simp only [Pi.add_apply, Pi.smul_apply, contract_apply, d_apply]
  by_cases hi : i ∈ T
  · obtain ⟨S, hiS, rfl⟩ : ∃ S, i ∉ S ∧ T = insert i S :=
      ⟨T.erase i, Finset.notMem_erase i T, (Finset.insert_erase hi).symm⟩
    rw [ite_eq_left hi, Finset.erase_insert hiS, Finset.smul_sum, ← Finset.sum_add_distrib,
      Finset.sum_eq_single i]
    · rw [coef_of_mem x hi, zero_smul, zero_add, coef_of_not_mem x hiS, smul_smul, ← mul_assoc,
        sgn_mul_self, one_mul]
    · intro j _ hji
      by_cases hjS : j ∈ S
      · rw [coef_of_mem x (Finset.mem_insert_of_mem hjS), coef_of_mem x hjS, zero_smul, zero_add,
          zero_smul, smul_zero]
      have hjT : j ∉ insert i S := by simp [hji, hjS]
      rw [ite_eq_left
          (Finset.mem_insert_of_mem (Finset.mem_insert_self i S) : i ∈ insert j (insert i S)),
        (Finset.erase_insert_of_ne hji).trans (congrArg _ (Finset.erase_insert hiS)),
        coef_of_not_mem x hjT, coef_of_not_mem x hjS, smul_smul, smul_smul, ← add_smul]
      suffices h0 : sgn P j (insert i S) * x j * sgn P i (insert j S) + sgn P i S *
          (sgn P j S * x j) = 0 by
        rw [h0, zero_smul]
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [sgn_insert_of_lt P hjS hlt, sgn_insert_of_not_lt P (not_lt.mpr hlt.le)]; ring
      · rw [sgn_insert_of_not_lt P (not_lt.mpr hgt.le), sgn_insert_of_lt P hiS hgt]; ring
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [ite_eq_right hi, add_zero, Finset.sum_eq_single i]
    · rw [ite_eq_left (Finset.mem_insert_self i T), Finset.erase_insert hi, coef_of_not_mem x hi,
          smul_smul,
        mul_right_comm, sgn_mul_self, one_mul]
    · intro j _ hji
      rw [ite_eq_right, smul_zero]
      simp [Ne.symm hji, hi]
    · intro h; exact absurd (Finset.mem_univ i) h

omit [Fintype I] in
theorem contract_mem_C (i : I) {p : ℕ} {m : Finset I → M} (hm : m ∈ C (P := P) (I := I) M p) :
    contract P M i m ∈ C (P := P) (I := I) M (p + 1) := by
  intro T hT
  rw [contract_apply]
  split_ifs with hiT
  · rw [hm _ (fun h => hT (by rw [← Finset.card_erase_add_one hiT, h])), smul_zero]
  · rfl

variable {x}

theorem smul_H_eq_zero (i : I) {p : ℕ} (h : H x M p) : x i • h = 0 := by
  induction h using Submodule.Quotient.induction_on with
  | H z =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.coe_smul]
    refine ⟨contract P M i z, contract_mem_C i z.2.1, ?_⟩
    have h := d_contract_add_contract_d x i (z : Finset I → M)
    rwa [LinearMap.mem_ker.mp z.2.2, map_zero, add_zero] at h

theorem smul_H_eq_zero_of_mem_span {p : ℕ} (a : P) (ha : a ∈ Ideal.span (Set.range x))
    (h : H x M p) :
    a • h = 0 := by
  induction ha using Submodule.span_induction with
  | mem r hr => obtain ⟨i, rfl⟩ := hr; exact smul_H_eq_zero i h
  | zero => exact zero_smul P h
  | add r s _ _ hr hs => rw [add_smul, hr, hs, add_zero]
  | smul r s _ hs => rw [smul_eq_mul, mul_smul, hs, smul_zero]

variable (x M) in
theorem span_range_le_annihilator (p : ℕ) :
    Ideal.span (Set.range x) ≤ Module.annihilator P (H x M p) := fun a ha =>
  Module.mem_annihilator.mpr fun h => smul_H_eq_zero_of_mem_span a ha h

end Htpy
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

section ClassLemmas

variable {P : Type u'} [CommRing P] {I : Type} [LinearOrder I] [Fintype I]
variable {x : I → P} {M : Type v'} [AddCommGroup M] [Module P M]

theorem H_mk_eq_zero_iff {p : ℕ} (z : Z x M p) :
    (Submodule.Quotient.mk z : H x M p) = 0 ↔ (z : Finset I → M) ∈ B x M p := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]

theorem H_mk_eq_mk_iff {p : ℕ} (z z' : Z x M p) :
    (Submodule.Quotient.mk z : H x M p) = Submodule.Quotient.mk z' ↔ (z : Finset I → M) - z' ∈ B x
        M p := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]

end ClassLemmas
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

section Cone

variable {P : Type u'} [CommRing P] {I : Type} [LinearOrder I] [Fintype I]
variable {U : Type} [LinearOrder U] [Fintype U] [Unique U]
variable {J : Type} [LinearOrder J] [Fintype J]

variable (U) in
def snoc (x : I → P) (t : P) : I ⊕ₗ U → P := fun k => Sum.elim x (fun _ => t) (ofLex k)

variable (I U) in
def top : I ⊕ₗ U := toLex (Sum.inr default)

variable (U) in
def inlₗ : I ↪ I ⊕ₗ U := ⟨fun i => toLex (Sum.inl i),
    fun _ _ h => Sum.inl_injective (toLex.injective h)⟩

omit [CommRing P] [LinearOrder I] [Fintype I] [LinearOrder U] [Fintype U] [Unique U] in
@[scoped simp] theorem snoc_inl (x : I → P) (t : P) (i : I) : snoc U x t (inlₗ U i) = x i := rfl
omit [CommRing P] [LinearOrder I] [Fintype I] [LinearOrder U] [Fintype U] in
@[scoped simp] theorem snoc_top (x : I → P) (t : P) : snoc U x t (top I U) = t := rfl

omit [LinearOrder I] [Fintype I] [LinearOrder U] [Fintype U] in
theorem lex_cases (k : I ⊕ₗ U) : (∃ i, k = inlₗ U i) ∨ k = top I U := by
  obtain ⟨k, rfl⟩ := toLex.surjective k
  rcases k with i | u
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (by rw [Subsingleton.elim u default]; rfl)

omit [Fintype I] [Fintype U] [Unique U] in
/-- The inclusion of `I` as the left block of the lexicographic sum `I ⊕ₗ U` of two linear orders
is strictly monotone. -/
theorem inlₗ_strictMono : StrictMono (inlₗ U : I ↪ I ⊕ₗ U) := fun _ _ => Sum.Lex.inl_lt_inl_iff.mpr

omit [Fintype I] [Fintype U] in
theorem inlₗ_lt_top (i : I) : inlₗ U i < top I U := Sum.Lex.inl_lt_inr _ _

omit [Fintype I] [Fintype U] in
theorem not_top_lt_inlₗ (i : I) : ¬top I U < inlₗ U i := Sum.Lex.not_inr_lt_inl

omit [LinearOrder I] [Fintype I] [LinearOrder U] [Fintype U] in
theorem inlₗ_ne_top (i : I) : inlₗ U i ≠ top I U := fun h => Sum.inl_ne_inr (toLex.injective h)

omit [LinearOrder I] [Fintype I] [LinearOrder U] [Fintype U] in
theorem top_notMem_map (T : Finset I) : top I U ∉ T.map (inlₗ U) := by
  simp only [Finset.mem_map, not_exists, not_and]
  exact fun i _ h => inlₗ_ne_top i h

variable (U) in
private noncomputable def down (S : Finset (I ⊕ₗ U)) : Finset I
    := S.preimage (inlₗ U) (inlₗ U).injective.injOn

omit [LinearOrder I] [Fintype I] [LinearOrder U] [Fintype U] [Unique U] in
@[scoped simp] theorem mem_down {S : Finset (I ⊕ₗ U)} {i : I} : i ∈ down U S ↔ inlₗ U i ∈ S :=
  Finset.mem_preimage

omit [LinearOrder I] [Fintype I] [LinearOrder U] [Fintype U] [Unique U] in
@[scoped simp] theorem down_map (T : Finset I) : down U (T.map (inlₗ U)) = T := by
  ext i; simp

omit [Fintype I] [Fintype U] in
@[scoped simp] theorem down_insert_top (S : Finset (I ⊕ₗ U)) : down U (insert (top I U) S) = down U
    S := by
  ext i; simp [inlₗ_ne_top]

omit [LinearOrder I] [Fintype I] [LinearOrder U] [Fintype U] in
theorem eq_map_down {S : Finset (I ⊕ₗ U)} (h : top I U ∉ S) : S = (down U S).map (inlₗ U) := by
  ext k
  rcases lex_cases k with ⟨i, rfl⟩ | rfl
  · simp
  · simp only [top_notMem_map, iff_false]; exact h

omit [Fintype I] [Fintype U] in
theorem eq_insert_map_down {S : Finset (I ⊕ₗ U)} (h : top I U ∈ S) :
    S = insert (top I U) ((down U S).map (inlₗ U)) := by
  ext k
  rcases lex_cases k with ⟨i, rfl⟩ | rfl
  · simp [inlₗ_ne_top]
  · simp only [Finset.mem_insert, true_or, iff_true]; exact h

omit [LinearOrder I] [Fintype I] [LinearOrder U] [Fintype U] in
theorem card_down_of_notMem {S : Finset (I ⊕ₗ U)} (h : top I U ∉ S) : (down U S).card = S.card := by
  rw [← Finset.card_map (inlₗ U), ← eq_map_down h]

omit [Fintype I] [Fintype U] in
theorem card_insert_top_map (T : Finset I) :
    (insert (top I U) (T.map (inlₗ U))).card = T.card + 1 := by
  rw [Finset.card_insert_of_notMem (top_notMem_map T), Finset.card_map]

omit [Fintype I] [Fintype U] in
theorem card_down_of_mem {S : Finset (I ⊕ₗ U)} (h : top I U ∈ S) :
    (down U S).card + 1 = S.card := by
  rw [← card_insert_top_map (U := U) (down U S), ← eq_insert_map_down h]

omit [Fintype I] [Fintype U] [Unique U] in
theorem map_insert_inlₗ (i : I) (T : Finset I) :
    (insert i T).map (inlₗ U) = insert (inlₗ U i) (T.map (inlₗ U)) := Finset.map_insert _ _ _

omit [LinearOrder I] [LinearOrder U] in
theorem sum_lex {A : Type*} [AddCommMonoid A] (f : I ⊕ₗ U → A) :
    ∑ k, f k = ∑ i, f (inlₗ U i) + f (top I U) := by
  rw [← Fintype.sum_equiv toLex (fun k => f (toLex k)) f (fun _ => rfl), Fintype.sum_sum_type]
  congr 1
  exact Fintype.sum_unique (fun u : U => f (toLex (Sum.inr u)))

omit [Fintype I] [Fintype U] in
theorem sgn_inlₗ_insert_top (i : I) (T : Finset I) :
    sgn P (inlₗ U i) (insert (top I U) (T.map (inlₗ U))) = sgn P i T := by
  erw [sgn_insert_of_not_lt P (not_top_lt_inlₗ i)]
  exact sgn_map inlₗ_strictMono i T

omit [Fintype I] [Fintype U] in
theorem sgn_top_map (T : Finset I) : sgn P (top I U) (T.map (inlₗ U)) = (-1) ^ T.card := by
  rw [sgn, Finset.filter_true_of_mem, Finset.card_map]
  simp only [Finset.mem_map, forall_exists_index, and_imp]
  rintro _ i _ rfl; exact inlₗ_lt_top i

omit [Fintype I] [Fintype U] in
theorem coef_snoc_inlₗ_insert_top (x : I → P) (t : P) (i : I) (T : Finset I) :
    coef (snoc U x t) (inlₗ U i) (insert (top I U) (T.map (inlₗ U))) = coef x i T := by
  have hmem : inlₗ U i ∈ insert (top I U) (T.map (inlₗ U)) ↔ i ∈ T := by
    simp [inlₗ_ne_top]
  by_cases hi : i ∈ T
  · rw [coef_of_mem _ (hmem.mpr hi), coef_of_mem _ hi]
  · rw [coef_of_not_mem _ (fun h => hi (hmem.mp h)), coef_of_not_mem _ hi, sgn_inlₗ_insert_top,
        snoc_inl]

omit [Fintype I] [Fintype U] in
theorem coef_snoc_top_map (x : I → P) (t : P) (T : Finset I) :
    coef (snoc U x t) (top I U) (T.map (inlₗ U)) = (-1) ^ T.card * t := by
  rw [coef_of_not_mem _ (top_notMem_map T), sgn_top_map, snoc_top]

theorem d_snoc_apply_map (x : I → P) (t : P) {M : Type v'} [AddCommGroup M] [Module P M]
    (m : Finset (I ⊕ₗ U) → M) (T : Finset I) :
    d (snoc U x t) M m (T.map (inlₗ U)) =
      ∑ i, coef x i T • m ((insert i T).map (inlₗ U)) + ((-1) ^ T.card * t) • m
          (insert (top I U) (T.map (inlₗ U))) := by
  rw [d_apply, sum_lex]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by
      rw [coef_map inlₗ_strictMono, map_insert_inlₗ]; rfl
  · rw [coef_snoc_top_map]; rfl

theorem d_snoc_apply_insert_top (x : I → P) (t : P) {M : Type v'} [AddCommGroup M] [Module P M]
    (m : Finset (I ⊕ₗ U) → M) (T : Finset I) :
    d (snoc U x t) M m (insert (top I U) (T.map (inlₗ U))) =
      ∑ i, coef x i T • m (insert (top I U) ((insert i T).map (inlₗ U))) := by
  rw [d_apply, sum_lex, coef_of_mem _ (Finset.mem_insert_self _ _), zero_smul, add_zero]
  exact Finset.sum_congr rfl fun i _ => by
    rw [coef_snoc_inlₗ_insert_top, map_insert_inlₗ, Finset.insert_comm]; rfl

variable (x : I → P) (t : P) (M : Type v') [AddCommGroup M] [Module P M]
variable {y : J → P} {N : Type v'} [AddCommGroup N] [Module P N]

variable (P U) in
def coneRes : (Finset (I ⊕ₗ U) → M) →ₗ[P] (Finset I → M) where
  toFun m T := m (T.map (inlₗ U))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (P U) in
def coneProj : (Finset (I ⊕ₗ U) → M) →ₗ[P] (Finset I → M) where
  toFun m T := m (insert (top I U) (T.map (inlₗ U)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (P U) in
noncomputable def coneInclLin : (Finset I → M) →ₗ[P] (Finset (I ⊕ₗ U) → M) where
  toFun m S := if top I U ∈ S then 0 else m (S.preimage (inlₗ U) (inlₗ U).injective.injOn)
  map_add' m m' := by funext S; by_cases h : top I U ∈ S <;> simp [h]
  map_smul' c m := by funext S; by_cases h : top I U ∈ S <;> simp [h]

variable (P U) in
noncomputable def coneCoprojLin : (Finset I → M) →ₗ[P] (Finset (I ⊕ₗ U) → M) where
  toFun m S := if top I U ∈ S then m (S.preimage (inlₗ U) (inlₗ U).injective.injOn) else 0
  map_add' m m' := by funext S; by_cases h : top I U ∈ S <;> simp [h]
  map_smul' c m := by funext S; by_cases h : top I U ∈ S <;> simp [h]

omit [LinearOrder I] [Fintype I] [LinearOrder U] [Fintype U] [Unique U] in
@[scoped simp] theorem coneRes_apply (m : Finset (I ⊕ₗ U) → M) (T : Finset I) :
    coneRes P U M m T = m (T.map (inlₗ U)) := rfl

omit [Fintype I] [Fintype U] in
@[scoped simp] theorem coneProj_apply (m : Finset (I ⊕ₗ U) → M) (T : Finset I) :
    coneProj P U M m T = m (insert (top I U) (T.map (inlₗ U))) := rfl

omit [Fintype I] [Fintype U] in
theorem coneInclLin_apply_of_mem (m : Finset I → M) {S : Finset (I ⊕ₗ U)} (h : top I U ∈ S) :
    coneInclLin P U M m S = 0 := ite_eq_left h

omit [Fintype I] [Fintype U] in
theorem coneInclLin_apply_of_notMem (m : Finset I → M) {S : Finset (I ⊕ₗ U)} (h : top I U ∉ S) :
    coneInclLin P U M m S = m (down U S) := ite_eq_right h

omit [Fintype I] [Fintype U] in
@[scoped simp] theorem coneInclLin_apply_map (m : Finset I → M) (T : Finset I) :
    coneInclLin P U M m (T.map (inlₗ U)) = m T := by
  rw [coneInclLin_apply_of_notMem _ _ (top_notMem_map T), down_map]

omit [Fintype I] [Fintype U] in
@[scoped simp] theorem coneInclLin_apply_insert_top (m : Finset I → M) (S : Finset (I ⊕ₗ U)) :
    coneInclLin P U M m (insert (top I U) S) = 0 :=
  coneInclLin_apply_of_mem _ _ (Finset.mem_insert_self _ _)

omit [Fintype I] [Fintype U] in
theorem coneCoprojLin_apply_of_mem (m : Finset I → M) {S : Finset (I ⊕ₗ U)} (h : top I U ∈ S) :
    coneCoprojLin P U M m S = m (down U S) := ite_eq_left h

omit [Fintype I] [Fintype U] in
theorem coneCoprojLin_apply_of_notMem (m : Finset I → M) {S : Finset (I ⊕ₗ U)} (h : top I U ∉ S) :
    coneCoprojLin P U M m S = 0 := ite_eq_right h

omit [Fintype I] [Fintype U] in
@[scoped simp] theorem coneCoprojLin_apply_map (m : Finset I → M) (T : Finset I) :
    coneCoprojLin P U M m (T.map (inlₗ U)) = 0 :=
  coneCoprojLin_apply_of_notMem _ _ (top_notMem_map T)

omit [Fintype I] [Fintype U] in
@[scoped simp] theorem coneCoprojLin_apply_insert_top_map (m : Finset I → M) (T : Finset I) :
    coneCoprojLin P U M m (insert (top I U) (T.map (inlₗ U))) = m T := by
  rw [coneCoprojLin_apply_of_mem _ _ (Finset.mem_insert_self _ _), down_insert_top, down_map]

omit [Fintype I] [Fintype U] in
theorem coneInclLin_coneRes_add (m : Finset (I ⊕ₗ U) → M) :
    coneInclLin P U M (coneRes P U M m) + coneCoprojLin P U M (coneProj P U M m) = m := by
  funext S
  rw [Pi.add_apply]
  by_cases h : top I U ∈ S
  · rw [coneInclLin_apply_of_mem _ _ h, coneCoprojLin_apply_of_mem _ _ h, zero_add, coneProj_apply,
      ← eq_insert_map_down h]
  · rw [coneInclLin_apply_of_notMem _ _ h, coneCoprojLin_apply_of_notMem _ _ h, add_zero,
        coneRes_apply,
      ← eq_map_down h]

omit [Fintype I] [Fintype U] in
@[scoped simp] theorem coneRes_coneInclLin (m : Finset I → M) : coneRes P U M (coneInclLin P U M m)
    = m := by
  funext T; simp
omit [Fintype I] [Fintype U] in
@[scoped simp] theorem coneProj_coneInclLin (m : Finset I → M) : coneProj P U M
    (coneInclLin P U M m) = 0 := by
  funext T; simp
omit [Fintype I] [Fintype U] in
@[scoped simp] theorem coneRes_coneCoprojLin (m : Finset I → M) : coneRes P U M
    (coneCoprojLin P U M m) = 0 := by
  funext T; simp
omit [Fintype I] [Fintype U] in
@[scoped simp] theorem coneProj_coneCoprojLin (m : Finset I → M) : coneProj P U M
    (coneCoprojLin P U M m) = m := by
  funext T; simp

omit [Fintype I] [Fintype U] in
theorem cone_ext {m m' : Finset (I ⊕ₗ U) → M} (h₁ : coneRes P U M m = coneRes P U M m')
    (h₂ : coneProj P U M m = coneProj P U M m') : m = m' := by
  rw [← coneInclLin_coneRes_add (P := P) M m, ← coneInclLin_coneRes_add (P := P) M m', h₁, h₂]

def coneTw : (Finset I → M) →ₗ[P] (Finset I → M) where
  toFun m T := ((-1 : P) ^ T.card * t) • m T
  map_add' m m' := by funext T; simp [smul_add]
  map_smul' c m := by funext T; simp [smul_comm c]

omit [LinearOrder I] [Fintype I] in
@[scoped simp] theorem coneTw_apply (m : Finset I → M) (T : Finset I) :
    coneTw t M m T = ((-1 : P) ^ T.card * t) • m T := rfl

omit [LinearOrder I] [Fintype I] in
theorem coneTw_of_mem_C {p : ℕ} {m : Finset I → M} (hm : m ∈ C (P := P) (I := I) M p) :
    coneTw t M m = ((-1 : P) ^ p * t) • m := by
  funext T
  rw [coneTw_apply, Pi.smul_apply]
  by_cases hT : T.card = p
  · rw [hT]
  · rw [hm T hT, smul_zero, smul_zero]

omit [LinearOrder I] [Fintype I] in
theorem coneTw_mem_C {p : ℕ} {m : Finset I → M} (hm : m ∈ C (P := P) (I := I) M p) :
    coneTw t M m ∈ C (P := P) (I := I) M p := by
  rw [coneTw_of_mem_C t M hm]; exact Submodule.smul_mem _ _ hm

theorem coneProj_d (m : Finset (I ⊕ₗ U) → M) :
    coneProj P U M (d (snoc U x t) M m) = d x M (coneProj P U M m) := by
  funext T
  rw [coneProj_apply, d_snoc_apply_insert_top, d_apply]
  rfl

theorem coneRes_d (m : Finset (I ⊕ₗ U) → M) (T : Finset I) :
    coneRes P U M (d (snoc U x t) M m) T =
      d x M (coneRes P U M m) T + ((-1 : P) ^ T.card * t) • coneProj P U M m T := by
  rw [coneRes_apply, d_snoc_apply_map, d_apply]
  rfl

theorem coneRes_d' (m : Finset (I ⊕ₗ U) → M) :
    coneRes P U M (d (snoc U x t) M m) =
      d x M (coneRes P U M m) + coneTw t M (coneProj P U M m) := by
  funext T; rw [coneRes_d]; rfl

theorem d_coneInclLin (a : Finset I → M) :
    d (snoc U x t) M (coneInclLin P U M a) = coneInclLin P U M (d x M a) := by
  apply cone_ext (P := P) M
  · rw [coneRes_d', coneRes_coneInclLin, coneProj_coneInclLin, map_zero, add_zero,
        coneRes_coneInclLin]
  · rw [coneProj_d, coneProj_coneInclLin, coneProj_coneInclLin, map_zero]

theorem d_coneCoprojLin (b : Finset I → M) :
    d (snoc U x t) M (coneCoprojLin P U M b) =
      coneInclLin P U M (coneTw t M b) + coneCoprojLin P U M (d x M b) := by
  apply cone_ext (P := P) M
  · rw [coneRes_d', coneRes_coneCoprojLin, coneProj_coneCoprojLin, map_zero, zero_add, map_add,
      coneRes_coneInclLin, coneRes_coneCoprojLin, add_zero]
  · rw [coneProj_d, coneProj_coneCoprojLin, map_add, coneProj_coneInclLin, coneProj_coneCoprojLin,
        zero_add]

omit [LinearOrder I] [Fintype I] [LinearOrder U] [Fintype U] [Unique U] in
theorem coneRes_mem_C {p : ℕ} {m : Finset (I ⊕ₗ U) → M} (hm : m ∈ C (P := P) (I := I ⊕ₗ U) M p) :
    coneRes P U M m ∈ C (P := P) (I := I) M p := fun T hT =>
  hm _ (by rwa [Finset.card_map])

omit [Fintype I] [Fintype U] in
theorem coneProj_mem_C {p : ℕ} {m : Finset (I ⊕ₗ U) → M}
    (hm : m ∈ C (P := P) (I := I ⊕ₗ U) M (p + 1)) :
    coneProj P U M m ∈ C (P := P) (I := I) M p := fun T hT =>
  hm _ (by rw [card_insert_top_map]; omega)

omit [Fintype I] [Fintype U] in
theorem coneProj_eq_zero_of_mem_C_zero {m : Finset (I ⊕ₗ U) → M}
    (hm : m ∈ C (P := P) (I := I ⊕ₗ U) M 0) :
    coneProj P U M m = 0 := funext fun T =>
  hm _ (by rw [card_insert_top_map]; omega)

omit [Fintype I] [Fintype U] in
theorem coneInclLin_mem_C {p : ℕ} {a : Finset I → M} (ha : a ∈ C (P := P) (I := I) M p) :
    coneInclLin P U M a ∈ C (P := P) (I := I ⊕ₗ U) M p := by
  intro S hS
  by_cases h : top I U ∈ S
  · exact coneInclLin_apply_of_mem _ _ h
  · rw [coneInclLin_apply_of_notMem _ _ h]
    exact ha _ (by rwa [card_down_of_notMem h])

omit [Fintype I] [Fintype U] in
theorem coneCoprojLin_mem_C {p : ℕ} {b : Finset I → M} (hb : b ∈ C (P := P) (I := I) M p) :
    coneCoprojLin P U M b ∈ C (P := P) (I := I ⊕ₗ U) M (p + 1) := by
  intro S hS
  by_cases h : top I U ∈ S
  · rw [coneCoprojLin_apply_of_mem _ _ h]
    exact hb _ (fun h' => hS (by rw [← card_down_of_mem h, h']))
  · exact coneCoprojLin_apply_of_notMem _ _ h

noncomputable def coneIncl : ChainMap x M (snoc U x t) M where
  toLinearMap := coneInclLin P U M
  comm := LinearMap.ext fun a => (d_coneInclLin x t M a).symm
  map_C _ _ ha := coneInclLin_mem_C M ha

@[scoped simp] theorem coneIncl_toLinearMap : (coneIncl x t M (U := U)).toLinearMap = coneInclLin P
    U M := rfl

theorem coneProj_mem_Z {p : ℕ} {m : Finset (I ⊕ₗ U) → M} (hm : m ∈ Z (snoc U x t) M (p + 1)) :
    coneProj P U M m ∈ Z x M p :=
  ⟨coneProj_mem_C M hm.1, by
    change d x M (coneProj P U M m) = 0
    rw [← coneProj_d, LinearMap.mem_ker.mp hm.2, map_zero]⟩

theorem coneProj_mem_B {p : ℕ} {m : Finset (I ⊕ₗ U) → M} (hm : m ∈ B (snoc U x t) M (p + 1)) :
    coneProj P U M m ∈ B x M p := by
  obtain ⟨n, hn, rfl⟩ := hm
  exact ⟨coneProj P U M n, coneProj_mem_C M hn, (coneProj_d x t M n).symm⟩

def coneProjH (p : ℕ) : H (snoc U x t) M (p + 1) →ₗ[P] H x M p :=
  Submodule.mapQ _ _ ((coneProj P U M).restrict fun _ hm => coneProj_mem_Z x t M hm)
    fun _ hm => coneProj_mem_B x t M hm

theorem coneProjH_mk (p : ℕ) (z : Z (snoc U x t) M (p + 1)) :
    coneProjH x t M p (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨coneProj P U M z, coneProj_mem_Z x t M z.2⟩ := rfl

@[scoped simp] theorem coneIncl_coe_mapZ {p : ℕ} (z : Z x M p) :
    ((coneIncl x t M (U := U)).toHMap.mapZ p z : Finset (I ⊕ₗ U) → M) = coneInclLin P U M z := rfl

theorem cone_exact₁ (p : ℕ) :
    Function.Exact (fun h : H x M p => t • h) ((coneIncl x t M (U := U)).mapH p) := by
  intro h
  constructor
  · intro h0
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    rw [HMap.mapH_mk, H_mk_eq_zero_iff, coneIncl_coe_mapZ] at h0
    obtain ⟨w, hw, hdw⟩ := h0
    have hres : (z : Finset I → M) =
        d x M (coneRes P U M w) + ((-1 : P) ^ p * t) • coneProj P U M w := by
      have h1 := congrArg (coneRes P U M) hdw
      rwa [coneRes_d', coneRes_coneInclLin, coneTw_of_mem_C t M (coneProj_mem_C M hw),
          eq_comm] at h1
    have hproj : coneProj P U M w ∈ LinearMap.ker (d x M) := by
      have h2 := congrArg (coneProj P U M) hdw
      rwa [coneProj_d, coneProj_coneInclLin] at h2
    refine ⟨((-1 : P) ^ p) • Submodule.Quotient.mk ⟨coneProj P U M w, coneProj_mem_C M hw, hproj⟩,
        ?_⟩
    change t • ((-1 : P) ^ p • _) = _
    rw [smul_smul, ← Submodule.Quotient.mk_smul, H_mk_eq_mk_iff, Submodule.coe_smul]
    refine ⟨-coneRes P U M w, Submodule.neg_mem _ (coneRes_mem_C M hw), ?_⟩
    rw [map_neg, hres, mul_comm t]
    abel
  · rintro ⟨h₀, rfl⟩
    obtain ⟨z₀, rfl⟩ := Submodule.Quotient.mk_surjective _ h₀
    change (coneIncl x t M).mapH p (t • Submodule.Quotient.mk z₀) = 0
    rw [← Submodule.Quotient.mk_smul, HMap.mapH_mk, H_mk_eq_zero_iff, coneIncl_coe_mapZ,
        Submodule.coe_smul]
    refine ⟨((-1 : P) ^ p) • coneCoprojLin P U M z₀,
      Submodule.smul_mem _ _ (coneCoprojLin_mem_C M z₀.2.1), ?_⟩
    rw [map_smul, d_coneCoprojLin, LinearMap.mem_ker.mp z₀.2.2, map_zero, add_zero,
      coneTw_of_mem_C t M z₀.2.1, map_smul, smul_smul, ← mul_assoc, neg_one_pow_mul_self, one_mul,
      map_smul]

/-- A cycle `m` of the family `x` extended by `t` whose components at the finite sets containing the
added index vanish is the extension by zero of a cycle of `x`. -/
private theorem exists_coneInclLin_eq {p : ℕ} {m : Finset (I ⊕ₗ U) → M}
    (hm : m ∈ Z (snoc U x t) M p) (hproj : coneProj P U M m = 0) :
    ∃ z : Z x M p, coneInclLin P U M z = m := by
  refine ⟨⟨coneRes P U M m, coneRes_mem_C M hm.1, ?_⟩, ?_⟩
  · change d x M _ = 0
    have h1 := coneRes_d' x t M m
    rw [LinearMap.mem_ker.mp hm.2, map_zero, hproj, map_zero, add_zero] at h1
    exact h1.symm
  · have hsplit := coneInclLin_coneRes_add (P := P) M m
    rwa [hproj, map_zero, add_zero] at hsplit

theorem cone_exact₂ (p : ℕ) :
    Function.Exact ((coneIncl x t M (U := U)).mapH (p + 1)) (coneProjH x t M (U := U) p) := by
  intro h'
  constructor
  · intro h0
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ h'
    rw [coneProjH_mk, H_mk_eq_zero_iff] at h0
    obtain ⟨n, hn, hdn⟩ := h0
    have hm'proj : coneProj P U M
        ((m : Finset (I ⊕ₗ U) → M) - d (snoc U x t) M (coneCoprojLin P U M n)) = 0 := by
      rw [map_sub, coneProj_d, coneProj_coneCoprojLin, hdn]; exact sub_self _
    have hB : d (snoc U x t) M (coneCoprojLin P U M n) ∈ B (snoc U x t) M (p + 1) :=
      ⟨_, coneCoprojLin_mem_C M hn, rfl⟩
    obtain ⟨z, hz⟩ := exists_coneInclLin_eq x t M (sub_mem m.2 (B_le_Z _ _ _ hB)) hm'proj
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    rw [HMap.mapH_mk, H_mk_eq_mk_iff, coneIncl_coe_mapZ, hz, sub_sub_cancel_left]
    exact Submodule.neg_mem _ hB
  · rintro ⟨h, rfl⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    rw [HMap.mapH_mk, coneProjH_mk, H_mk_eq_zero_iff]
    change coneProj P U M (coneInclLin P U M (z : Finset I → M)) ∈ _
    rw [coneProj_coneInclLin]
    exact Submodule.zero_mem _

theorem cone_surjective₀ : Function.Surjective ((coneIncl x t M (U := U)).mapH 0) := by
  intro h'
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ h'
  obtain ⟨z, hz⟩ := exists_coneInclLin_eq x t M m.2 (coneProj_eq_zero_of_mem_C_zero M m.2.1)
  exact ⟨Submodule.Quotient.mk z, congrArg Submodule.Quotient.mk (Subtype.ext hz)⟩

theorem cone_exact₃ (p : ℕ) :
    Function.Exact (coneProjH x t M (U := U) p) (fun h : H x M p => t • h) := by
  intro h
  constructor
  · intro h0
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    change t • Submodule.Quotient.mk b = 0 at h0
    rw [← Submodule.Quotient.mk_smul, H_mk_eq_zero_iff, Submodule.coe_smul] at h0
    obtain ⟨a, ha, hda⟩ := h0
    have hmC : coneCoprojLin P U M b + coneInclLin P U M ((-((-1 : P) ^ p)) • a) ∈
        C (P := P) (I := I ⊕ₗ U) M (p + 1) :=
      add_mem (coneCoprojLin_mem_C M b.2.1) (coneInclLin_mem_C M (Submodule.smul_mem _ _ ha))
    have hmd : coneCoprojLin P U M b + coneInclLin P U M ((-((-1 : P) ^ p)) • a) ∈
        LinearMap.ker (d (snoc U x t) M) := by
      change d (snoc U x t) M _ = 0
      rw [map_add, d_coneCoprojLin, d_coneInclLin, LinearMap.mem_ker.mp b.2.2, map_zero, add_zero,
          map_smul,
        hda, coneTw_of_mem_C t M b.2.1, ← map_add, smul_smul, ← add_smul]
      convert map_zero (coneInclLin P U M)
      convert zero_smul P (b : Finset I → M) using 2
      ring
    refine ⟨Submodule.Quotient.mk ⟨_, hmC, hmd⟩, ?_⟩
    rw [coneProjH_mk]
    congr 1
    apply Subtype.ext
    change coneProj P U M (coneCoprojLin P U M b + coneInclLin P U M ((-((-1 : P) ^ p)) • a)) = b
    rw [map_add, coneProj_coneCoprojLin, coneProj_coneInclLin, add_zero]
  · rintro ⟨h', rfl⟩
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ h'
    change t • coneProjH x t M p (Submodule.Quotient.mk m) = 0
    rw [coneProjH_mk, ← Submodule.Quotient.mk_smul, H_mk_eq_zero_iff, Submodule.coe_smul]
    change t • coneProj P U M (m : Finset (I ⊕ₗ U) → M) ∈ B x M p
    have h1 := coneRes_d' x t M (m : Finset (I ⊕ₗ U) → M)
    rw [LinearMap.mem_ker.mp m.2.2, map_zero, coneTw_of_mem_C t M (coneProj_mem_C M m.2.1)] at h1
    refine ⟨(-((-1 : P) ^ p)) • coneRes P U M m, Submodule.smul_mem _ _ (coneRes_mem_C M m.2.1), ?_⟩
    rw [map_smul, eq_neg_of_add_eq_zero_left h1.symm, smul_neg, neg_smul, neg_neg, smul_smul,
        ← mul_assoc,
      neg_one_pow_mul_self, one_mul]

variable (P) in
def homog (p : ℕ) : (Finset I → M) →ₗ[P] (Finset I → M) where
  toFun m T := if T.card = p then m T else 0
  map_add' m m' := by funext T; by_cases h : T.card = p <;> simp [h]
  map_smul' c m := by funext T; by_cases h : T.card = p <;> simp [h]

omit [LinearOrder I] [Fintype I] in
theorem homog_mem_C (p : ℕ) (m : Finset I → M) : homog P M p m ∈ C (P := P) (I := I) M p :=
  fun _ hT => ite_eq_right hT

omit [LinearOrder I] in
theorem sum_homog (m : Finset I → M) :
    ∑ p ∈ Finset.range (Fintype.card I + 1), homog P M p m = m := by
  funext T
  rw [Finset.sum_apply, Finset.sum_eq_single T.card]
  · exact ite_eq_left rfl
  · intro p _ hp; exact ite_eq_right (Ne.symm hp)
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ T))) h

omit [LinearOrder I] [LinearOrder J] [Fintype J] [Fintype I] in
theorem map_coneTw [Finite I] (f : (Finset I → M) →ₗ[P] (Finset J → N))
    (hf : ∀ p, C (P := P) (I := I) M p ≤ (C (P := P) (I := J) N p).comap f) (m : Finset I → M) :
    f (coneTw t M m) = coneTw t N (f m) := by
  have := Fintype.ofFinite I
  conv_lhs => rw [← sum_homog (P := P) M m]
  conv_rhs => rw [← sum_homog (P := P) M m]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coneTw_of_mem_C t M (homog_mem_C M p m), map_smul,
      coneTw_of_mem_C t N (hf p (homog_mem_C M p m))]

omit [Fintype U] in
theorem coneRes_coneMapLin (f : ChainMap x M y N) (m : Finset (I ⊕ₗ U) → M) :
    coneRes P U N ((coneInclLin P U N ∘ₗ f.toLinearMap ∘ₗ coneRes P U M +
      coneCoprojLin P U N ∘ₗ f.toLinearMap ∘ₗ coneProj P U M) m) = f.toLinearMap
          (coneRes P U M m) := by
  rw [LinearMap.add_apply, map_add, LinearMap.comp_apply, LinearMap.comp_apply, coneRes_coneInclLin,
    LinearMap.comp_apply, LinearMap.comp_apply, coneRes_coneCoprojLin, add_zero]

omit [Fintype U] in
theorem coneProj_coneMapLin (f : ChainMap x M y N) (m : Finset (I ⊕ₗ U) → M) :
    coneProj P U N ((coneInclLin P U N ∘ₗ f.toLinearMap ∘ₗ coneRes P U M +
      coneCoprojLin P U N ∘ₗ f.toLinearMap ∘ₗ coneProj P U M) m) = f.toLinearMap
          (coneProj P U M m) := by
  rw [LinearMap.add_apply, map_add, LinearMap.comp_apply, LinearMap.comp_apply,
      coneProj_coneInclLin,
    LinearMap.comp_apply, LinearMap.comp_apply, coneProj_coneCoprojLin, zero_add]

noncomputable def coneMap (f : ChainMap x M y N) : ChainMap (snoc U x t) M (snoc U y t) N where
  toLinearMap := coneInclLin P U N ∘ₗ f.toLinearMap ∘ₗ coneRes P U M +
    coneCoprojLin P U N ∘ₗ f.toLinearMap ∘ₗ coneProj P U M
  comm := by
    refine LinearMap.ext fun m => cone_ext (P := P) N ?_ ?_
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, coneRes_coneMapLin, coneRes_d', coneRes_d',
          map_add,
        f.comm_apply, map_coneTw t M (f := f.toLinearMap) (fun p _ hm => f.map_C p hm),
            coneRes_coneMapLin,
        coneProj_coneMapLin]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, coneProj_coneMapLin, coneProj_d, coneProj_d,
          f.comm_apply,
        coneProj_coneMapLin]
  map_C p m hm := by
    rw [Submodule.mem_comap, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply]
    cases p with
    | zero =>
      rw [coneProj_eq_zero_of_mem_C_zero M hm, map_zero, map_zero, add_zero]
      exact coneInclLin_mem_C N (f.map_C 0 (coneRes_mem_C M hm))
    | succ q =>
      exact add_mem (coneInclLin_mem_C N (f.map_C (q + 1) (coneRes_mem_C M hm)))
        (coneCoprojLin_mem_C N (f.map_C q (coneProj_mem_C M hm)))

@[scoped simp] theorem coneMap_toLinearMap_apply (f : ChainMap x M y N) (m : Finset (I ⊕ₗ U) → M) :
    (coneMap x t M f (U := U)).toLinearMap m =
      coneInclLin P U N (f.toLinearMap (coneRes P U M m)) + coneCoprojLin P U N
          (f.toLinearMap (coneProj P U M m)) :=
  rfl

theorem coneMap_mapH_inclMapH (f : ChainMap x M y N) (p : ℕ) (h : H x M p) :
    (coneMap x t M f).mapH p ((coneIncl x t M (U := U)).mapH p h) =
      (coneIncl y t N (U := U)).mapH p (f.mapH p h) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rw [HMap.mapH_mk, HMap.mapH_mk, HMap.mapH_mk, HMap.mapH_mk]
  congr 1
  apply Subtype.ext
  change (coneMap x t M f (U := U)).toLinearMap (coneInclLin P U M z) = coneInclLin P U N
      (f.toLinearMap z)
  rw [coneMap_toLinearMap_apply, coneRes_coneInclLin, coneProj_coneInclLin, map_zero, map_zero,
      add_zero]

theorem coneProjH_coneMap_mapH (f : ChainMap x M y N) (p : ℕ) (h : H (snoc U x t) M (p + 1)) :
    coneProjH y t N p ((coneMap x t M f).mapH (p + 1) h) = f.mapH p (coneProjH x t M p h) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rw [HMap.mapH_mk, coneProjH_mk, coneProjH_mk, HMap.mapH_mk]
  congr 1
  apply Subtype.ext
  change coneProj P U N ((coneMap x t M f (U := U)).toLinearMap m) = f.toLinearMap
      (coneProj P U M m)
  exact coneProj_coneMapLin x M f (m : Finset (I ⊕ₗ U) → M)

end Cone
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

section Peel

variable {P : Type u'} [CommRing P] {J : Type} [LinearOrder J] [Fintype J] {I : Type}
    [LinearOrder I] [Fintype I]
variable (y : J → P) (x : I → P) (M : Type v') [AddCommGroup M] [Module P M]

def concat (y : J → P) (x : I → P) : J ⊕ₗ I → P := fun k => Sum.elim y x (ofLex k)

variable (J) in
def inrₗ : I ↪ J ⊕ₗ I := ⟨fun i => toLex (Sum.inr i),
    fun _ _ h => Sum.inr_injective (toLex.injective h)⟩

abbrev ModSpan (y : J → P) (M : Type v') [AddCommGroup M] [Module P M] : Type v' :=
  M ⧸ (Ideal.span (Set.range y) • ⊤ : Submodule P M)

/-- Let `e` be a strictly monotone embedding of index types and let `z` be a family each of whose
members is either indexed by the image of `e` or a member of the family `y`. Restricting chains
along `e` and reducing modulo `(y)` is a chain map from the Koszul data of `z` on `M` to that of
`z ∘ e` on `M / (y) M`. -/
private def restrictMod {K : Type} [LinearOrder K] [Fintype K] {e : I ↪ K} (he : StrictMono e)
    (z : K → P) (hz : ∀ k ∉ Set.range e, z k ∈ Set.range y) :
    ChainMap z M (fun i => z (e i)) (ModSpan y M) where
  toLinearMap :=
    { toFun := fun m T => Submodule.Quotient.mk (m (T.map e))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm := by
    refine LinearMap.ext fun m => funext fun T => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, d_apply _ (ModSpan y M)]
    change (Ideal.span (Set.range y) • ⊤ : Submodule P M).mkQ (d z M m (T.map e)) = _
    rw [d_apply, map_sum]
    refine (Fintype.sum_of_injective e e.injective _ _ (fun k hk => ?_) fun i => ?_).symm
    · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, coef]
      split_ifs
      · rw [zero_smul]; exact Submodule.zero_mem _
      · rw [mul_smul]
        exact Submodule.smul_mem _ _
          (Submodule.smul_mem_smul (Ideal.subset_span (hz k hk)) Submodule.mem_top)
    · rw [map_smul, coef_map he, ← Finset.map_insert]; rfl
  map_C p m hm T hT := by
    change Submodule.Quotient.mk (m (T.map e)) = 0
    rw [hm _ (by rwa [Finset.card_map]), Submodule.Quotient.mk_zero]

omit [LinearOrder J] [Fintype J] [LinearOrder I] [Fintype I] in
theorem lex_cases₂ (k : J ⊕ₗ I) : (∃ j, k = inlₗ I j) ∨ ∃ i, k = inrₗ J i := by
  obtain ⟨k, rfl⟩ := toLex.surjective k
  rcases k with j | i
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

def peel : ChainMap (concat y x) M x (ModSpan y M) :=
  restrictMod y M (e := inrₗ J) (fun _ _ => Sum.Lex.inr_lt_inr_iff.mpr) (concat y x) fun k hk => by
    rcases lex_cases₂ k with ⟨j, rfl⟩ | ⟨i, rfl⟩
    exacts [⟨j, rfl⟩, absurd ⟨i, rfl⟩ hk]

@[scoped simp] theorem peel_apply (m : Finset (J ⊕ₗ I) → M) (T : Finset I) :
    (peel y x M).toLinearMap m T = Submodule.Quotient.mk (m (T.map (inrₗ J))) := rfl

def peelTop : ChainMap (concat y x) M y (ModSpan x M) :=
  restrictMod x M (e := inlₗ I) inlₗ_strictMono (concat y x) fun k hk => by
    rcases lex_cases₂ k with ⟨j, rfl⟩ | ⟨i, rfl⟩
    exacts [absurd ⟨j, rfl⟩ hk, ⟨i, rfl⟩]

end Peel
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

end Koszul
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

namespace Koszul

open Finset

universe u v

section PeelStep

variable {P : Type u} [CommRing P]
variable {J : Type} [LinearOrder J] [Fintype J] {I : Type} [LinearOrder I] [Fintype I]
variable {I' : Type} [LinearOrder I'] [Fintype I'] {U : Type} [LinearOrder U] [Fintype U] [Unique U]
variable (y : J → P) (x : I → P) (M : Type v) [AddCommGroup M] [Module P M] (e : I' ⊕ₗ U ≃o I)

variable (J) in
def liftIso (e : I' ⊕ₗ U ≃o I) : (J ⊕ₗ I') ⊕ₗ U ≃o J ⊕ₗ I :=
  (OrderIso.sumLexAssoc J I' U).trans (OrderIso.sumLexCongr (OrderIso.refl J) e)

omit [Fintype J] [Fintype I] [Fintype I'] [Fintype U] [Unique U] in
theorem liftIso_inl_inl (j : J) : liftIso J e (inlₗ U (inlₗ I' j)) = inlₗ I j := rfl

omit [Fintype J] [Fintype I] [Fintype I'] [Fintype U] [Unique U] in
theorem liftIso_inl_inr (i : I') : liftIso J e (inlₗ U (inrₗ J i)) = inrₗ J (e (inlₗ U i)) := rfl

omit [Fintype J] [Fintype I] [Fintype I'] [Fintype U] in
theorem liftIso_top : liftIso J e (top (J ⊕ₗ I') U) = inrₗ J (e (top I' U)) := rfl

def shorten : I' → P := fun i => x (e (inlₗ U i))

omit [CommRing P] [Fintype I] [Fintype I'] [Fintype U] in
theorem comp_eq_snoc : x ∘ e = snoc U (shorten x e) (x (e (top I' U))) := by
  funext k
  rcases lex_cases k with ⟨i, rfl⟩ | rfl <;> rfl

omit [CommRing P] [Fintype J] [Fintype I] [Fintype I'] [Fintype U] in
theorem concat_comp_liftIso :
    concat y x ∘ liftIso J e = snoc U (concat y (shorten x e)) (x (e (top I' U))) := by
  funext k
  rcases lex_cases k with ⟨k, rfl⟩ | rfl
  · rcases lex_cases₂ k with ⟨j, rfl⟩ | ⟨i, rfl⟩ <;> rfl
  · rfl

omit [Fintype J] [Fintype I] [Fintype I'] [Fintype U] [Unique U] in
theorem map_map_liftIso (T : Finset I') :
    ((T.map (inlₗ U)).map e.toEquiv.toEmbedding).map (inrₗ J) =
      ((T.map (inrₗ J)).map (inlₗ U)).map (liftIso J e).toEquiv.toEmbedding := by
  simp only [Finset.map_map]
  rfl

theorem reindexLin_peel (m : Finset (J ⊕ₗ I) → M) :
    reindexLin P (ModSpan y M) e.toEquiv ((peel y x M).toLinearMap m) =
      (coneMap (concat y (shorten x e)) (x (e (top I' U))) M (peel y (shorten x e) M)
          (U := U)).toLinearMap
        (reindexLin P M (liftIso J e).toEquiv m) := by
  funext S
  rw [reindexLin_apply, peel_apply, coneMap_toLinearMap_apply, Pi.add_apply]
  by_cases hS : top I' U ∈ S
  · rw [coneInclLin_apply_of_mem _ _ hS, coneCoprojLin_apply_of_mem _ _ hS, zero_add, peel_apply,
      coneProj_apply, reindexLin_apply]
    conv_lhs => rw [eq_insert_map_down hS, Finset.map_insert, Finset.map_insert, map_map_liftIso]
    rw [Finset.map_insert]
    rfl
  · rw [coneInclLin_apply_of_notMem _ _ hS, coneCoprojLin_apply_of_notMem _ _ hS, add_zero,
        peel_apply,
      coneRes_apply, reindexLin_apply]
    conv_lhs => rw [eq_map_down hS, map_map_liftIso]

theorem coneMap_mapH_bijective {c : I' → P} (t : P) {N : Type v} [AddCommGroup N] [Module P N]
    {c₂ : I → P} (f : ChainMap c M c₂ N) (hf : ∀ q, Function.Bijective (f.mapH q)) (q : ℕ) :
    Function.Bijective ((coneMap c t M f (U := U)).mapH q) := by
  have hsq : ∀ r, (t • LinearMap.id : H c₂ N r →ₗ[P] H c₂ N r).comp (f.mapH r) =
      (f.mapH r).comp (t • LinearMap.id) := fun r => by
    ext h
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  have hincl : ∀ r, ((coneIncl c₂ t N (U := U)).mapH r).comp (f.mapH r) =
      ((coneMap c t M f (U := U)).mapH r).comp ((coneIncl c t M (U := U)).mapH r) := fun r =>
    LinearMap.ext fun h => (coneMap_mapH_inclMapH c t M f r h).symm
  cases q with
  | zero =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
      (t • LinearMap.id) ((coneIncl c t M (U := U)).mapH 0) (t • LinearMap.id)
          ((coneIncl c₂ t N (U := U)).mapH 0)
      (f.mapH 0) (f.mapH 0) ((coneMap c t M f (U := U)).mapH 0) (hsq 0) (hincl 0)
      (cone_exact₁ c t M (U := U) 0) (cone_exact₁ c₂ t N (U := U) 0) (hf 0).2 (hf 0)
      (cone_surjective₀ c t M) (cone_surjective₀ c₂ t N)
  | succ p =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (t • LinearMap.id) ((coneIncl c t M (U := U)).mapH (p + 1)) (coneProjH c t M (U := U) p)
          (t • LinearMap.id)
      (t • LinearMap.id) ((coneIncl c₂ t N (U := U)).mapH (p + 1)) (coneProjH c₂ t N (U := U) p)
      (t • LinearMap.id)
      (f.mapH (p + 1)) (f.mapH (p + 1)) ((coneMap c t M f (U := U)).mapH (p + 1)) (f.mapH p)
          (f.mapH p)
      (hsq (p + 1)) (hincl (p + 1)) (LinearMap.ext fun h => coneProjH_coneMap_mapH c t M f p h)
          (hsq p)
      (cone_exact₁ c t M (U := U) (p + 1)) (cone_exact₂ c t M (U := U) p)
          (cone_exact₃ c t M (U := U) p)
      (cone_exact₁ c₂ t N (U := U) (p + 1)) (cone_exact₂ c₂ t N (U := U) p)
          (cone_exact₃ c₂ t N (U := U) p)
      (hf (p + 1)).2 (hf (p + 1)) (hf p) (hf p).1

omit [Fintype U] in
theorem peel_mapH_bijective_step [Finite U]
    (hIH : ∀ q, Function.Bijective ((peel y (shorten x e) M).mapH q)) (p : ℕ) :
    Function.Bijective ((peel y x M).mapH p) := by
  have := Fintype.ofFinite U
  let F := (reindex (ModSpan y M) e.toEquiv (.of_strictMono e.strictMono)
    fun k => (congr_fun (comp_eq_snoc x e) k).symm).comp (peel y x M).toHMap
  let G := (coneMap (concat y (shorten x e)) (x (e (top I' U))) M (peel y (shorten x e) M)
    (U := U)).toHMap.comp (reindex M (liftIso J e).toEquiv (.of_strictMono (liftIso J e).strictMono)
      fun k => (congr_fun (concat_comp_liftIso y x e) k).symm)
  have hFG : F.mapH p = G.mapH p :=
    HMap.mapH_congr (LinearMap.ext fun m => reindexLin_peel y x M e m) p
  have hG : Function.Bijective (F.mapH p) := by
    rw [hFG, HMap.mapH_comp, LinearMap.coe_comp]
    exact (coneMap_mapH_bijective M _ (peel y (shorten x e) M) hIH p).comp
      (reindex_mapH_bijective M _ _ _ p)
  rw [HMap.mapH_comp, LinearMap.coe_comp] at hG
  exact (Function.Bijective.of_comp_iff' (reindex_mapH_bijective _ _ _ _ p) _).mp hG

end PeelStep
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

section PeelMain

variable {P : Type u} [CommRing P]
variable {J : Type} [LinearOrder J] [Fintype J] {I : Type} [LinearOrder I] [Fintype I]
variable (y : J → P) (x : I → P) (M : Type v) [AddCommGroup M] [Module P M]

omit [CommRing P] [Fintype J] [Fintype I] in
theorem concat_eq_comp_sumLexEmpty [IsEmpty I] :
    concat y x = y ∘ (OrderIso.sumLexEmpty : J ⊕ₗ I ≃o J) := by
  funext k
  obtain ⟨k, rfl⟩ := toLex.surjective k
  rcases k with j | i
  · rfl
  · exact isEmptyElim i

theorem peel_mapH_bijective_of_isEmpty [IsEmpty I] (hy : ∀ p,
    0 < p → Subsingleton (H y M p)) (p : ℕ) :
    Function.Bijective ((peel y x M).mapH p) := by
  cases p with
  | succ p =>
    have : Subsingleton (H (concat y x) M (p + 1)) := by
      have := hy (p + 1) p.succ_pos
      exact (reindex_mapH_bijective M (OrderIso.sumLexEmpty : J ⊕ₗ I ≃o J).toEquiv
        (.of_strictMono (OrderIso.sumLexEmpty : J ⊕ₗ I ≃o J).strictMono)
        (congr_fun (concat_eq_comp_sumLexEmpty y x)) (p + 1)).2.subsingleton
    have : Subsingleton (H x (ModSpan y M) (p + 1)) :=
      subsingleton_H_of_card_lt x (ModSpan y M) (by rw [Fintype.card_eq_zero]; exact p.succ_pos)
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  | zero =>
    have hx : (Ideal.span (Set.range x) • ⊤ : Submodule P (ModSpan y M)) = ⊥ := by
      rw [Set.range_eq_empty x, Ideal.span_empty, Submodule.bot_smul]
    have hle : (Ideal.span (Set.range y) • ⊤ : Submodule P M) ≤ Ideal.span (Set.range (concat y x))
        • ⊤ :=
      Submodule.smul_mono_left (Ideal.span_mono fun a ⟨j, hj⟩ => ⟨inlₗ I j, hj⟩)
    constructor
    · rw [injective_iff_map_eq_zero]
      intro h hh
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
      have h1 := congrArg (HZeroEquiv x (ModSpan y M)) hh
      rw [map_zero, HMap.mapH_mk, HZeroEquiv_mk, HMap.coe_mapZ, ChainMap.toHMap_toLinearMap,
          peel_apply,
        Finset.map_empty, Submodule.Quotient.mk_eq_zero, hx, Submodule.mem_bot,
            Submodule.Quotient.mk_eq_zero] at h1
      rw [← (HZeroEquiv (concat y x) M).map_eq_zero_iff, HZeroEquiv_mk,
          Submodule.Quotient.mk_eq_zero]
      exact hle h1
    · intro h'
      obtain ⟨z', rfl⟩ := Submodule.Quotient.mk_surjective _ h'
      obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ ((z' : Finset I → ModSpan y M) ∅)
      refine ⟨Submodule.Quotient.mk ((zeroCycleEquiv (concat y x) M).symm v),
        (HZeroEquiv x (ModSpan y M)).injective ?_⟩
      rw [HMap.mapH_mk, HZeroEquiv_mk, HZeroEquiv_mk, HMap.coe_mapZ, ChainMap.toHMap_toLinearMap,
          peel_apply,
        Finset.map_empty, ← hv]
      exact congrArg _ (congrArg _ (Pi.single_eq_same (M := fun _ : Finset (J ⊕ₗ I) => M) ∅ v))

theorem peel_mapH_bijective_aux (hy : ∀ p, 0 < p → Subsingleton (H y M p)) (n : ℕ) :
    ∀ {I : Type} [LinearOrder I] [Fintype I] (x : I → P), Fintype.card I = n →
      ∀ p, Function.Bijective ((peel y x M).mapH p) := by
  induction n with
  | zero =>
    intro I _ _ x hI p
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp hI
    exact peel_mapH_bijective_of_isEmpty y x M hy p
  | succ k ih =>
    intro I _ _ x hI p
    have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset I) id Finset.univ_nonempty
    let e := OrderIso.sumLexIioIci i₀
    let _ : Unique (Set.Ici i₀) :=
      { default := ⟨i₀, le_rfl⟩
        uniq := fun i => Subtype.ext (le_antisymm (hi₀ i (Finset.mem_univ _)) i.2) }
    have hcard : Fintype.card (Set.Iio i₀) = k := by
      have hc := Fintype.card_congr e.toEquiv
      rw [Fintype.card_lex, Fintype.card_sum, Fintype.card_unique (α := Set.Ici i₀)] at hc
      omega
    exact peel_mapH_bijective_step y x M e (fun q => ih (shorten x e) hcard q) p

theorem peel_bijective (hy : ∀ p, 0 < p → Subsingleton (H y M p)) (p : ℕ) :
    Function.Bijective ((peel y x M).mapH p) :=
  peel_mapH_bijective_aux y M hy (Fintype.card I) x rfl p

end PeelMain
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

section PeelTopProof

variable {P : Type u} [CommRing P]
variable {I : Type} [LinearOrder I] [Fintype I] {J : Type} [LinearOrder J] [Fintype J]
variable (x : I → P) (y : J → P) (M : Type v) [AddCommGroup M] [Module P M]

theorem peelTop_bijective (hy : ∀ p, 0 < p → Subsingleton (H y M p)) (p : ℕ) :
    Function.Bijective ((peelTop x y M).mapH p) := by
  have hanti {K : Type} [LinearOrder K] : SgnCompat P (OrderDual.ofDual : Kᵒᵈ ≃ K) :=
    .of_strictAnti fun _ _ h => h
  have hy' : ∀ q, 0 < q → Subsingleton (H (y ∘ OrderDual.ofDual) M q) := fun q hq =>
    haveI := hy q hq
    (reindex_mapH_bijective M _ hanti (x := y) (fun _ => rfl) q).2.subsingleton
  let F := reindex (ModSpan (y ∘ OrderDual.ofDual) M) (OrderDual.toDual : I ≃ Iᵒᵈ) hanti.symm
    (x := x ∘ OrderDual.ofDual) (w := x) fun _ => rfl
  let G := reindex M ((OrderIso.sumLexDualAntidistrib I J).symm.toEquiv.trans OrderDual.ofDual)
    (.of_strictAnti fun _ _ h => (OrderIso.sumLexDualAntidistrib I J).symm.strictMono h)
    (x := concat x y) (w := concat (y ∘ OrderDual.ofDual) (x ∘ OrderDual.ofDual)) fun k => by
      rcases lex_cases₂ k with ⟨j, rfl⟩ | ⟨i, rfl⟩ <;> rfl
  have key : (peelTop x y M).toHMap.toLinearMap =
      (F.comp ((peel (y ∘ OrderDual.ofDual) (x ∘ OrderDual.ofDual) M).toHMap.comp
        G)).toLinearMap := by
    refine LinearMap.ext fun m => funext fun T => congrArg (fun S => Submodule.Quotient.mk (m S)) ?_
    simp only [Finset.map_map]
    rfl
  have h := (reindex_mapH_bijective _ _ _ _ p : Function.Bijective (F.mapH p)).comp
    ((peel_bijective (y ∘ OrderDual.ofDual) (x ∘ OrderDual.ofDual) M hy' p).comp
      (reindex_mapH_bijective _ _ _ _ p : Function.Bijective (G.mapH p)))
  rw [← LinearMap.coe_comp, ← LinearMap.coe_comp, ← HMap.mapH_comp, ← HMap.mapH_comp] at h
  change Function.Bijective ((peelTop x y M).toHMap.mapH p)
  rw [HMap.mapH_congr key p]
  exact h

end PeelTopProof
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

end Koszul
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

namespace Koszul

open Finset ExteriorAlgebra Set.powersetCard
open KoszulComplex (familyFunctional familyFunctional_single)

universe u v u' v'

section Exterior

variable {I : Type} [LinearOrder I] {n : ℕ}

def eraseNth (s : Set.powersetCard I (n + 1)) (k : Fin (n + 1)) : Set.powersetCard I n :=
  ofFinEmbEquiv ((Fin.succAboveOrderEmb k).trans (ofFinEmbEquiv.symm s))

theorem ofFinEmbEquiv_symm_eraseNth (s : Set.powersetCard I (n + 1)) (k : Fin (n + 1)) :
    ofFinEmbEquiv.symm (eraseNth s k) = (Fin.succAboveOrderEmb k).trans (ofFinEmbEquiv.symm s) :=
  Equiv.symm_apply_apply _ _

theorem coe_ofFinEmbEquiv_symm_eraseNth (s : Set.powersetCard I (n + 1)) (k : Fin (n + 1)) :
    ⇑(ofFinEmbEquiv.symm (eraseNth s k)) = Fin.removeNth k ⇑(ofFinEmbEquiv.symm s) := by
  rw [ofFinEmbEquiv_symm_eraseNth]; rfl

theorem mem_eraseNth_iff (s : Set.powersetCard I (n + 1)) (k : Fin (n + 1)) (i : I) :
    i ∈ eraseNth s k ↔ i ∈ s ∧ i ≠ ofFinEmbEquiv.symm s k := by
  rw [← mem_range_ofFinEmbEquiv_symm_iff_mem, coe_ofFinEmbEquiv_symm_eraseNth,
    ← mem_range_ofFinEmbEquiv_symm_iff_mem]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨_, rfl⟩, fun h => Fin.succAbove_ne k j ((ofFinEmbEquiv.symm s).injective h)⟩
  · rintro ⟨⟨j, rfl⟩, hne⟩
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (fun h => hne (congrArg _ h))
    exact ⟨j', rfl⟩

theorem val_eraseNth (s : Set.powersetCard I (n + 1)) (k : Fin (n + 1)) :
    (eraseNth s k : Finset I) = (s : Finset I).erase (ofFinEmbEquiv.symm s k) := by
  ext i
  rw [Finset.mem_erase, mem_coe_iff, mem_eraseNth_iff, mem_coe_iff, and_comm]

theorem card_filter_lt_ofFinEmbEquiv_symm (s : Set.powersetCard I n) (k : Fin n) :
    ((s : Finset I).filter (· < ofFinEmbEquiv.symm s k)).card = k := by
  have hS : (s : Finset I) = Finset.univ.map (ofFinEmbEquiv.symm s).toEmbedding := by
    ext i
    rw [Finset.mem_map, mem_coe_iff, ← mem_range_ofFinEmbEquiv_symm_iff_mem]
    simp
  rw [hS, Finset.filter_map, Finset.card_map]
  have : (Finset.univ.filter ((· < ofFinEmbEquiv.symm s k) ∘ (ofFinEmbEquiv.symm s).toEmbedding)) =
      Finset.Iio k := by
    ext j; simp [(ofFinEmbEquiv.symm s).lt_iff_lt]
  rw [this, Fin.card_Iio]

end Exterior
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

section Chains

variable {P : Type u} [CommRing P] {I : Type} (M : Type v) [AddCommGroup M] [Module P M]

def C.equivFun (p : ℕ) : C (P := P) (I := I) M p ≃ₗ[P] (Set.powersetCard I p → M) where
  toFun m s := (m : Finset I → M) s
  invFun c := ⟨fun T => if h : T.card = p then c ⟨T, mem_iff.mpr h⟩ else 0,
    fun T hT => dite_eq_right hT⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv m := by
    refine Subtype.ext (funext fun T => ?_)
    dsimp only
    split_ifs with h
    · rfl
    · exact (m.2 T h).symm
  right_inv c := by
    funext s
    dsimp only
    rw [dite_eq_left (mem_iff.mp s.prop)]

variable {M}

theorem C.equivFun_apply {p : ℕ} (m : C (P := P) (I := I) M p) (s : Set.powersetCard I p) :
    C.equivFun M p m s = (m : Finset I → M) s := rfl

theorem C.equivFun_symm_apply {p : ℕ} (c : Set.powersetCard I p → M) (T : Finset I)
    (hT : T.card = p) :
    ((C.equivFun (P := P) M p).symm c : Finset I → M) T = c ⟨T, mem_iff.mpr hT⟩ := dite_eq_left hT

end Chains
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

section Basis

variable {P : Type u} [CommRing P] {I : Type} [LinearOrder I] [Fintype I]

variable (P I)

noncomputable def toExterior (p : ℕ) : C (P := P) (I := I) P p ≃ₗ[P] ⋀[P]^p (I → P) :=
  (C.equivFun P p).trans ((Pi.basisFun P I).exteriorPower p).equivFun.symm

variable {P I}

theorem toExterior_apply {p : ℕ} (m : C (P := P) (I := I) P p) :
    toExterior P I p m = ∑ s : Set.powersetCard I p, (m : Finset I → P) s •
        (Pi.basisFun P I).exteriorPower p s := by
  rw [toExterior, LinearEquiv.trans_apply, Module.Basis.equivFun_symm_apply]; rfl

theorem toExterior_symm_apply {p : ℕ} (ω : ⋀[P]^p (I → P)) (T : Finset I) (hT : T.card = p) :
    ((toExterior P I p).symm ω : Finset I → P) T = ((Pi.basisFun P I).exteriorPower p).repr ω ⟨T,
        mem_iff.mpr hT⟩ := by
  rw [toExterior, LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    C.equivFun_symm_apply _ T hT, Module.Basis.equivFun_apply]

theorem toExterior_symm_apply_of_card_ne {p : ℕ} (ω : ⋀[P]^p (I → P)) (T : Finset I)
    (hT : T.card ≠ p) :
    ((toExterior P I p).symm ω : Finset I → P) T = 0 :=
  ((toExterior P I p).symm ω).2 T hT

theorem toExterior_single (S : Finset I) {p : ℕ} (hS : S.card = p) :
    toExterior P I p ⟨Pi.single S 1, single_mem_C P S hS 1⟩ = (Pi.basisFun P I).exteriorPower p ⟨S,
        mem_iff.mpr hS⟩ := by
  rw [toExterior_apply, Finset.sum_eq_single ⟨S, mem_iff.mpr hS⟩]
  · simp
  · intro s _ hs
    change (Pi.single S (1 : P) : Finset I → P) s • _ = 0
    rw [Pi.single_eq_of_ne (fun h => hs (Subtype.ext h)), zero_smul]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem toExterior_symm_basis {p : ℕ} (s : Set.powersetCard I p) :
    (toExterior P I p).symm ((Pi.basisFun P I).exteriorPower p s) =
      ⟨Pi.single (s : Finset I) 1, single_mem_C P (s : Finset I) (mem_iff.mp s.prop) 1⟩ := by
  rw [LinearEquiv.symm_apply_eq, toExterior_single (s : Finset I) (mem_iff.mp s.prop)]

theorem familyDifferential_basisFun (x : I → P) {p : ℕ} (s : Set.powersetCard I (p + 1)) :
    KoszulComplex.differential P (I → P) (familyFunctional P x) p
        ((Pi.basisFun P I).exteriorPower (p + 1) s) =
      ∑ k : Fin (p + 1), ((-1 : P) ^ (k : ℕ) * x (ofFinEmbEquiv.symm s k)) •
        (Pi.basisFun P I).exteriorPower p (eraseNth s k) := by
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Function.comp_def,
    Pi.basisFun_apply]
  rw [KoszulComplex.familyDifferential_apply_basis P x p (ofFinEmbEquiv.symm s)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_ofFinEmbEquiv_symm_eraseNth]
  rfl

omit [Fintype I] in
theorem ofFinEmbEquiv_symm_mem {p : ℕ} (s : Set.powersetCard I p) (k : Fin p) :
    ofFinEmbEquiv.symm s k ∈ (s : Finset I) :=
  mem_coe_iff.mpr ((mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨k, rfl⟩)

theorem eq_sum_single {p : ℕ} {m : Finset I → P} (hm : m ∈ C (P := P) (I := I) P p) :
    m = ∑ s : Set.powersetCard I p, m s • (Pi.single (s : Finset I) (1 : P) : Finset I → P) := by
  funext T
  rw [Finset.sum_apply]
  by_cases hT : T.card = p
  · rw [Finset.sum_eq_single ⟨T, mem_iff.mpr hT⟩]
    · simp
    · intro s _ hs
      rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h => hs (Subtype.ext h.symm)), smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [hm T hT, Finset.sum_eq_zero]
    intro s _
    rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h : T = ↑s => hT (by
      rw [h]; exact mem_iff.mp s.prop)),
      smul_zero]

theorem d_single (x : I → P) {p : ℕ} (s : Set.powersetCard I (p + 1)) :
    d x P (Pi.single (s : Finset I) (1 : P)) =
      ∑ k : Fin (p + 1), ((-1 : P) ^ (k : ℕ) * x (ofFinEmbEquiv.symm s k)) •
        (Pi.single ((eraseNth s k : Set.powersetCard I p) : Finset I) (1 : P) : Finset I → P) := by
  funext T
  rw [d_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, val_eraseNth]
  by_cases hT : ∃ i ∈ (s : Finset I), (s : Finset I).erase i = T
  · obtain ⟨i₀, hi₀, rfl⟩ := hT
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, ofFinEmbEquiv.symm s k₀ = i₀ :=
      (mem_range_ofFinEmbEquiv_symm_iff_mem s i₀).mpr (mem_coe_iff.mp hi₀)
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single k₀]
    · rw [Finset.insert_erase hi₀, Pi.single_eq_same, hk₀, Pi.single_eq_same, mul_one, mul_one,
        coef_of_not_mem x (Finset.notMem_erase i₀ _), sgn, Finset.filter_erase,
        Finset.erase_eq_of_notMem (by simp), ← hk₀, card_filter_lt_ofFinEmbEquiv_symm]
    · intro k _ hk
      rw [Pi.single_eq_of_ne, mul_zero]
      intro h
      apply hk
      apply (ofFinEmbEquiv.symm s).injective
      rw [hk₀]
      by_contra hne
      have hmem : ofFinEmbEquiv.symm s k ∈ (s : Finset I).erase i₀ :=
        Finset.mem_erase.mpr ⟨hne, ofFinEmbEquiv_symm_mem s k⟩
      rw [h] at hmem
      exact Finset.notMem_erase _ _ hmem
    · exact fun h => (h (Finset.mem_univ _)).elim
    · intro i _ hi
      by_cases hiT : i ∈ (s : Finset I).erase i₀
      · rw [coef_of_mem x hiT, zero_mul]
      · rw [Pi.single_eq_of_ne, mul_zero]
        intro h
        have hiS : i ∈ (s : Finset I) := h ▸ Finset.mem_insert_self i _
        exact hiT (Finset.mem_erase.mpr ⟨hi, hiS⟩)
    · exact fun h => (h (Finset.mem_univ _)).elim
  · push Not at hT
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro k _
      rw [Pi.single_eq_of_ne (fun h => hT _ (ofFinEmbEquiv_symm_mem s k) h.symm), mul_zero]
    · intro i _
      by_cases hiT : i ∈ T
      · rw [coef_of_mem x hiT, zero_mul]
      · rw [Pi.single_eq_of_ne, mul_zero]
        intro h
        exact hT i (h ▸ Finset.mem_insert_self i T) (by rw [← h, Finset.erase_insert hiT])

theorem toExterior_d (x : I → P) {p : ℕ} (m : Finset I → P)
    (hm : m ∈ C (P := P) (I := I) P (p + 1)) :
    toExterior P I p ⟨d x P m, d_mem_C x P hm⟩ =
      KoszulComplex.differential P (I → P) (familyFunctional P x) p
        (toExterior P I (p + 1) ⟨m, hm⟩) := by
  rw [← LinearEquiv.eq_symm_apply]
  apply Subtype.ext
  change d x P m = _
  rw [toExterior_apply, map_sum, map_sum]
  simp only [map_smul, familyDifferential_basisFun, map_sum, toExterior_symm_basis,
    Submodule.coe_sum, Submodule.coe_smul]
  conv_lhs => rw [eq_sum_single hm, map_sum]
  simp only [map_smul, d_single]

theorem d_toExterior_symm (x : I → P) {p : ℕ} (ω : ⋀[P]^(p + 1) (I → P)) :
    d x P ((toExterior P I (p + 1)).symm ω) =
      (toExterior P I p).symm
        (KoszulComplex.differential P (I → P) (familyFunctional P x) p ω) := by
  have h := toExterior_d x ((toExterior P I (p + 1)).symm ω) ((toExterior P I (p + 1)).symm ω).2
  rw [Subtype.coe_eta, LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply] at h
  exact congrArg Subtype.val h

end Basis
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

section Cycle

variable {P : Type u} [CommRing P]

omit [CommRing P] in
theorem concat_inl {J I : Type} (f : J → P) (x : I → P)
    (j : J) : concat f x (toLex (Sum.inl j)) = f j := rfl

omit [CommRing P] in
theorem concat_inr {J I : Type} (f : J → P) (x : I → P)
    (i : I) : concat f x (toLex (Sum.inr i)) = x i := rfl

variable {n : ℕ}

def inlOrderEmb (n : ℕ) : Fin n ↪o Fin n ⊕ₗ Fin n :=
  OrderEmbedding.ofStrictMono (fun j => toLex (Sum.inl j)) fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h

def inrOrderEmb (n : ℕ) : Fin n ↪o Fin n ⊕ₗ Fin n :=
  OrderEmbedding.ofStrictMono (fun i => toLex (Sum.inr i)) fun _ _ h => Sum.Lex.inr_lt_inr_iff.mpr h

theorem inlOrderEmb_apply (j : Fin n) : inlOrderEmb n j = toLex (Sum.inl j) := rfl
theorem inrOrderEmb_apply (i : Fin n) : inrOrderEmb n i = toLex (Sum.inr i) := rfl

def inlBlock (n : ℕ) : Finset (Fin n ⊕ₗ Fin n) := Finset.univ.map (inlₗ (Fin n))

def inrBlock (n : ℕ) : Finset (Fin n ⊕ₗ Fin n) := Finset.univ.map (inrₗ (Fin n))

theorem card_inlBlock (n : ℕ) : (inlBlock n).card = n := by simp [inlBlock]
theorem card_inrBlock (n : ℕ) : (inrBlock n).card = n := by simp [inrBlock]

theorem ofFinEmbEquiv_symm_inlBlock :
    ofFinEmbEquiv.symm ⟨inlBlock n, mem_iff.mpr (card_inlBlock n)⟩ = inlOrderEmb n := by
  rw [ofFinEmbEquiv_symm_apply]
  exact (Finset.orderEmbOfFin_unique' (card_inlBlock n) fun j => Finset.mem_map_of_mem _
      (Finset.mem_univ j)).symm

theorem ofFinEmbEquiv_symm_inrBlock :
    ofFinEmbEquiv.symm ⟨inrBlock n, mem_iff.mpr (card_inrBlock n)⟩ = inrOrderEmb n := by
  rw [ofFinEmbEquiv_symm_apply]
  exact (Finset.orderEmbOfFin_unique' (card_inrBlock n) fun j => Finset.mem_map_of_mem _
      (Finset.mem_univ j)).symm

def cycleVec (g : Matrix (Fin n) (Fin n) P) (j : Fin n) : Fin n ⊕ₗ Fin n → P :=
  Pi.single (toLex (Sum.inl j)) 1 - ∑ i, g j i • Pi.single (toLex (Sum.inr i)) 1

theorem familyFunctional_concat_cycleVec (f x : Fin n → P) (g : Matrix (Fin n) (Fin n) P)
    (hf : ∀ j, f j = ∑ i, g j i * x i) (j : Fin n) :
    familyFunctional P (concat f x) (cycleVec g j) = 0 := by
  rw [cycleVec, map_sub, map_sum, familyFunctional_single, concat_inl, hf, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, familyFunctional_single, concat_inr, smul_eq_mul]

noncomputable def tateCycle (g : Matrix (Fin n) (Fin n) P) : ⋀[P]^n (Fin n ⊕ₗ Fin n → P) :=
  exteriorPower.ιMulti P n (cycleVec g)

/-- If `f j = ∑ i, g j i * x i` for every `j`, then the exterior product of the vectors
`cycleVec g j` is a cycle for the Koszul differential of the family `concat f x`. -/
theorem differential_tateCycle (f x : Fin (n + 1) → P)
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) P) (hf : ∀ j, f j = ∑ i, g j i * x i) :
    KoszulComplex.differential P _ (familyFunctional P (concat f x)) n (tateCycle g) = 0 := by
  rw [tateCycle, KoszulComplex.differential_apply_ιMulti]
  simp [familyFunctional_concat_cycleVec f x g hf]

noncomputable def tateChain (g : Matrix (Fin n) (Fin n) P) : Finset (Fin n ⊕ₗ Fin n) → P :=
  (toExterior P (Fin n ⊕ₗ Fin n) n).symm (tateCycle g)

theorem tateChain_mem_C (g : Matrix (Fin n) (Fin n) P) : tateChain g ∈ C (P := P) P n :=
  ((toExterior P (Fin n ⊕ₗ Fin n) n).symm (tateCycle g)).2

theorem d_tateChain (f x : Fin n → P) (g : Matrix (Fin n) (Fin n) P) (hf : ∀ j, f j = ∑ i,
    g j i * x i) :
    d (concat f x) P (tateChain g) = 0 := by
  cases n with
  | zero =>
    funext T
    rw [d_apply]
    exact Finset.sum_eq_zero fun i _ => isEmptyElim (ofLex i : Fin 0 ⊕ Fin 0)
  | succ n =>
    rw [tateChain, d_toExterior_symm, differential_tateCycle f x g hf, map_zero]
    rfl

theorem tateChain_apply (g : Matrix (Fin n) (Fin n) P) (T : Finset (Fin n ⊕ₗ Fin n))
    (hT : T.card = n) :
    tateChain g T = (Matrix.of fun i j => cycleVec g i (ofFinEmbEquiv.symm ⟨T,
        mem_iff.mpr hT⟩ j)).det := by
  rw [tateChain, toExterior_symm_apply _ T hT, exteriorPower.basis_repr_apply, tateCycle,
    exteriorPower.ιMultiDual_apply_ιMulti]
  simp only [Module.Basis.coord_apply, Pi.basisFun_repr]

theorem cycleVec_inl (g : Matrix (Fin n) (Fin n) P) (i j : Fin n) :
    cycleVec g i (toLex (Sum.inl j)) = (1 : Matrix (Fin n) (Fin n) P) i j := by
  simp [cycleVec, Pi.single_apply, Matrix.one_apply, eq_comm]

theorem cycleVec_inr (g : Matrix (Fin n) (Fin n) P) (i j : Fin n) :
    cycleVec g i (toLex (Sum.inr j)) = -g i j := by
  simp [cycleVec, Pi.single_apply]

theorem tateChain_inlBlock (g : Matrix (Fin n) (Fin n) P) : tateChain g (inlBlock n) = 1 := by
  rw [tateChain_apply g _ (card_inlBlock n), ofFinEmbEquiv_symm_inlBlock]
  have : (Matrix.of fun i j => cycleVec g i (inlOrderEmb n j)) = 1 := by
    ext i j; exact cycleVec_inl g i j
  rw [this, Matrix.det_one]

theorem tateChain_inrBlock (g : Matrix (Fin n) (Fin n) P) : tateChain g (inrBlock n) = (-1) ^ n *
    g.det := by
  rw [tateChain_apply g _ (card_inrBlock n), ofFinEmbEquiv_symm_inrBlock]
  have : (Matrix.of fun i j => cycleVec g i (inrOrderEmb n j)) = -g := by
    ext i j; exact cycleVec_inr g i j
  rw [this, Matrix.det_neg, Fintype.card_fin]

end Cycle
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

section Func

variable {P : Type u} [CommRing P] {I : Type} [LinearOrder I] [Fintype I] (x : I → P)
variable {N : Type v} [AddCommGroup N] [Module P N] (r : P)

open scoped Pointwise in
/-- Suppose `r` is a nonzerodivisor on `N`, multiplication by `r` is zero on the Koszul homology of
`x` on `N` in degree `p`, and the Koszul homology of `x` on `N / r N` vanishes in degree `p + 1`.
Then the Koszul homology of `x` on `N` vanishes in degree `p`. -/
theorem subsingleton_H_of_subsingleton_H_quotSMulTop (hr : IsSMulRegular N r) {p : ℕ}
    (htpy : ∀ h : H x N p, r • h = 0) (hq : Subsingleton (H x (QuotSMulTop r N) (p + 1))) :
    Subsingleton (H x N p) := by
  refine subsingleton_of_forall_eq 0 fun h => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  have hz := htpy (Submodule.Quotient.mk z)
  rw [← Submodule.Quotient.mk_smul, H_mk_eq_zero_iff, Submodule.coe_smul] at hz
  obtain ⟨w, hw, hdw⟩ := hz
  let π := ChainMap.ofLinearMap x (r • (⊤ : Submodule P N)).mkQ
  have hπw : π.toLinearMap w ∈ Z x (QuotSMulTop r N) (p + 1) := by
    refine ⟨π.map_C _ hw, ?_⟩
    change d x (QuotSMulTop r N) (π.toLinearMap w) = 0
    rw [← π.comm_apply, hdw]
    exact funext fun T => (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_mem_pointwise_smul _ r ⊤ Submodule.mem_top)
  obtain ⟨v', hv', hdv'⟩ := (H_mk_eq_zero_iff ⟨_, hπw⟩).mp (Subsingleton.elim _ _)
  have hv : ∀ T, ∃ n, (r • (⊤ : Submodule P N)).mkQ n = v' T ∧ (T.card ≠ p + 2 → n = 0) :=
    fun T => by
      by_cases hT : T.card = p + 2
      · obtain ⟨n, hn⟩ := Submodule.mkQ_surjective _ (v' T)
        exact ⟨n, hn, fun h => absurd hT h⟩
      · exact ⟨0, by rw [map_zero, hv' T hT], fun _ => rfl⟩
  choose v hv hvC using hv
  have hu : ∀ T, ∃ n, r • n = (w - d x N v) T := fun T => by
    have h : (r • (⊤ : Submodule P N)).mkQ ((w - d x N v) T) = 0 := by
      have h1 := congr_fun (π.comm_apply v) T
      rw [show π.toLinearMap v = v' from funext hv, hdv'] at h1
      rw [Pi.sub_apply, map_sub]
      exact sub_eq_zero.mpr h1.symm
    obtain ⟨n, -, hn⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    exact ⟨n, hn⟩
  choose u hu using hu
  have hsub := sub_mem hw (d_mem_C x N hvC)
  refine (H_mk_eq_zero_iff z).mpr ⟨u, fun T hT => hr ?_, funext fun T => hr ?_⟩
  · dsimp only
    rw [hu, hsub T hT, smul_zero]
  · have h : d x N (r • u) = r • (z : Finset I → N) := by
      rw [show r • u = w - d x N v from funext hu, map_sub, d_d, sub_zero, hdw]
    rw [map_smul] at h
    exact congr_fun h T

/-- If `rs` is a weakly regular sequence on `M` whose members lie in the ideal `(x)`, then the
Koszul homology of `x` on `M` vanishes in every degree `p` with
`Fintype.card I < p + rs.length`. -/
theorem subsingleton_H_of_isWeaklyRegular (M : Type v) [AddCommGroup M] [Module P M] (rs : List P)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M rs) (hrs : ∀ r ∈ rs, r ∈ Ideal.span (Set.range x))
    (p : ℕ) (hp : Fintype.card I < p + rs.length) : Subsingleton (H x M p) := by
  induction rs generalizing M p with
  | nil => exact subsingleton_H_of_card_lt x M (by simpa using hp)
  | cons r rs ih =>
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hreg
    refine subsingleton_H_of_subsingleton_H_quotSMulTop x r hreg.1
      (smul_H_eq_zero_of_mem_span r (hrs r List.mem_cons_self))
      (ih (QuotSMulTop r M) hreg.2 (fun s hs => hrs s (List.mem_cons_of_mem r hs)) (p + 1) ?_)
    rw [List.length_cons] at hp
    omega

theorem subsingleton_H_of_isWeaklyRegular_of_card_eq (M : Type v) [AddCommGroup M] [Module P M]
    {r : ℕ}
    (y : Fin r → P) (hy : RingTheory.Sequence.IsWeaklyRegular M (List.ofFn y))
    (hyx : ∀ k, y k ∈ Ideal.span (Set.range x)) (hr : r = Fintype.card I) (p : ℕ) (hp : 0 < p) :
    Subsingleton (H x M p) :=
  subsingleton_H_of_isWeaklyRegular x M (List.ofFn y) hy
    (fun a ha => by obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha; exact hyx k) p
    (by rw [List.length_ofFn]; omega)

end Func
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

section Wiebe

variable {P : Type u} [CommRing P] {n : ℕ} (x f : Fin n → P) (g : Matrix (Fin n) (Fin n) P)

theorem mem_span_of_eq (hf : ∀ i, f i = ∑ j,
    g i j * x j) (i : Fin n) : f i ∈ Ideal.span (Set.range x) := by
  rw [hf i]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem span_le_span_of_eq (hf : ∀ i, f i = ∑ j, g i j * x j) :
    Ideal.span (Set.range f) ≤ Ideal.span (Set.range x) :=
  Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact mem_span_of_eq x f g hf i)

theorem mul_det_mem_span (hf : ∀ i, f i = ∑ j, g i j * x j) (j : Fin n) :
    x j * g.det ∈ Ideal.span (Set.range f) := by
  have hgx : g.mulVec x = f := funext fun i => (hf i).symm
  have key : x j * g.det = g.adjugate.mulVec f j := by
    rw [← hgx, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [key]
  change ∑ i, g.adjugate j i * f i ∈ _
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

theorem mul_det_mem_span_of_mem (hf : ∀ i, f i = ∑ j, g i j * x j) {a : P}
    (ha : a ∈ Ideal.span (Set.range x)) : a * g.det ∈ Ideal.span (Set.range f) := by
  induction ha using Submodule.span_induction with
  | mem b hb => obtain ⟨j, rfl⟩ := hb; exact mul_det_mem_span x f g hf j
  | zero => rw [zero_mul]; exact Ideal.zero_mem _
  | add b c _ _ hb hc => rw [add_mul]; exact Ideal.add_mem _ hb hc
  | smul r b _ hb => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r hb

theorem mk_det_mem_torsionBySet (hf : ∀ i, f i = ∑ j, g i j * x j) :
    Ideal.Quotient.mk (Ideal.span (Set.range f)) g.det ∈
      Submodule.torsionBySet P (P ⧸ Ideal.span (Set.range f)) (Set.range x) := by
  rw [Submodule.mem_torsionBySet_iff]
  rintro ⟨_, j, rfl⟩
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact mul_det_mem_span x f g hf j

noncomputable def wiebeMap (hf : ∀ i, f i = ∑ j, g i j * x j) :
    (P ⧸ Ideal.span (Set.range x)) →ₗ[P]
      Submodule.torsionBySet P (P ⧸ Ideal.span (Set.range f)) (Set.range x) :=
  Submodule.liftQ (Ideal.span (Set.range x))
    (LinearMap.toSpanSingleton P _ ⟨_, mk_det_mem_torsionBySet x f g hf⟩) (by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      apply Subtype.ext
      have h : Ideal.Quotient.mk (Ideal.span (Set.range f)) g.det ∈ Submodule.torsionBySet P
          (P ⧸ Ideal.span (Set.range f)) ↑(Ideal.span (Set.range x)) := by
        rw [← Submodule.torsionBySet_eq_torsionBySet_span]
        exact mk_det_mem_torsionBySet x f g hf
      exact (Submodule.mem_torsionBySet_iff _ _).mp h ⟨a, ha⟩)

theorem coe_wiebeMap_mk (hf : ∀ i, f i = ∑ j, g i j * x j) (a : P) :
    (wiebeMap x f g hf (Ideal.Quotient.mk _ a) : P ⧸ Ideal.span (Set.range f)) =
      Ideal.Quotient.mk _ (a * g.det) := by
  change ((LinearMap.toSpanSingleton P _ ⟨_, mk_det_mem_torsionBySet x f g hf⟩ a :
    Submodule.torsionBySet P (P ⧸ Ideal.span (Set.range f)) (Set.range x)) : P ⧸ Ideal.span
        (Set.range f)) = _
  rw [LinearMap.toSpanSingleton_apply, Submodule.coe_smul, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq,
    map_mul]

theorem wiebeMap_mk_eq_zero_iff (hf : ∀ i, f i = ∑ j, g i j * x j) (a : P) :
    wiebeMap x f g hf (Ideal.Quotient.mk _ a) = 0 ↔ a * g.det ∈ Ideal.span (Set.range f) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← coe_wiebeMap_mk x f g hf a]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩

theorem colon_span_eq_of_surjective (hf : ∀ i, f i = ∑ j, g i j * x j)
    (hs : Function.Surjective (wiebeMap x f g hf)) :
    (Ideal.span (Set.range f)).colon (Ideal.span (Set.range x)) =
      Ideal.span (Set.range f) ⊔ Ideal.span {g.det} := by
  apply le_antisymm
  · intro a ha
    rw [Submodule.mem_colon] at ha
    have hmem : Ideal.Quotient.mk (Ideal.span (Set.range f)) a ∈
        Submodule.torsionBySet P (P ⧸ Ideal.span (Set.range f)) (Set.range x) := by
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨_, j, rfl⟩
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem, mul_comm]
      exact ha (x j) (Ideal.subset_span ⟨j, rfl⟩)
    obtain ⟨q, hq⟩ := hs ⟨_, hmem⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hq' := congrArg Subtype.val hq
    rw [coe_wiebeMap_mk, Ideal.Quotient.eq] at hq'
    rw [show a = b * g.det - (b * g.det - a) by ring]
    exact Submodule.sub_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨b, rfl⟩))
      (Ideal.mem_sup_left hq')
  · rw [sup_le_iff]
    constructor
    · intro a ha
      rw [Submodule.mem_colon]
      intro s _
      rw [smul_eq_mul, mul_comm]
      exact Ideal.mul_mem_left _ s ha
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_colon]
      intro s hs
      rw [smul_eq_mul, mul_comm]
      exact mul_det_mem_span_of_mem x f g hf hs

theorem colon_det_eq_of_injective (hf : ∀ i, f i = ∑ j, g i j * x j)
    (hi : Function.Injective (wiebeMap x f g hf)) :
    (Ideal.span (Set.range f)).colon (Ideal.span {g.det}) = Ideal.span (Set.range x) := by
  apply le_antisymm
  · intro a ha
    rw [Ideal.mem_colon_span_singleton] at ha
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact hi ((wiebeMap_mk_eq_zero_iff x f g hf a).mpr ha ▸ (map_zero _).symm)
  · intro a ha
    rw [Ideal.mem_colon_span_singleton]
    exact mul_det_mem_span_of_mem x f g hf ha

theorem det_not_mem_span_of_injective (hf : ∀ i, f i = ∑ j, g i j * x j)
    (hi : Function.Injective (wiebeMap x f g hf)) (hx : Ideal.span (Set.range x) ≠ ⊤) :
    g.det ∉ Ideal.span (Set.range f) := by
  intro h
  apply hx
  rw [Ideal.eq_top_iff_one]
  exact (colon_det_eq_of_injective x f g hf hi).le (Ideal.mem_colon_span_singleton.mpr (by
    rwa [one_mul]))

end Wiebe
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

end Koszul
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

namespace Koszul

open Finset

universe u v

section WiebeAssembly

variable {P : Type u} [CommRing P] {n : ℕ} (x f : Fin n → P) (g : Matrix (Fin n) (Fin n) P)

theorem mem_smul_top_iff {I : Ideal P} {a : P} : a ∈ I • (⊤ : Submodule P P) ↔ a ∈ I := by
  rw [show I • (⊤ : Submodule P P) = I * ⊤ from rfl, Ideal.mul_top]

noncomputable def tateZ (hf : ∀ i, f i = ∑ j,
    g i j * x j) : Z (concat f x) P (Fintype.card (Fin n)) :=
  ⟨tateChain g, ⟨by rw [Fintype.card_fin]; exact tateChain_mem_C g,
    LinearMap.mem_ker.mpr (d_tateChain f x g hf)⟩⟩

@[scoped simp] theorem coe_tateZ (hf : ∀ i, f i = ∑ j, g i j * x j) :
    ((tateZ x f g hf : Z (concat f x) P _) : Finset (Fin n ⊕ₗ Fin n) → P) = tateChain g := rfl

noncomputable def tateClass (hf : ∀ i, f i = ∑ j,
    g i j * x j) : H (concat f x) P (Fintype.card (Fin n)) :=
  Submodule.Quotient.mk (tateZ x f g hf)

theorem coe_HTopEquiv_peel_smul_tateClass (hf : ∀ i, f i = ∑ j, g i j * x j) (a : P) :
    ((HTopEquiv x (ModSpan f P) ((peel f x P).mapH _ (a • tateClass x f g hf)) :
        Submodule.torsionBySet P (ModSpan f P) (Set.range x)) : ModSpan f P) =
      Submodule.Quotient.mk (a * ((-1) ^ n * g.det)) := by
  rw [map_smul, map_smul, Submodule.coe_smul, tateClass, ChainMap.mapH, HMap.mapH_mk, HTopEquiv_mk,
    HMap.coe_mapZ, ChainMap.toHMap_toLinearMap, coe_tateZ]
  change a • (Submodule.Quotient.mk (tateChain g (inrBlock n)) : ModSpan f P) = _
  rw [tateChain_inrBlock, ← Submodule.Quotient.mk_smul]
  rfl

theorem coe_HTopEquiv_peelTop_smul_tateClass (hf : ∀ i, f i = ∑ j, g i j * x j) (a : P) :
    ((HTopEquiv f (ModSpan x P) ((peelTop f x P).mapH _ (a • tateClass x f g hf)) :
        Submodule.torsionBySet P (ModSpan x P) (Set.range f)) : ModSpan x P) =
      Submodule.Quotient.mk a := by
  rw [map_smul, map_smul, Submodule.coe_smul, tateClass, ChainMap.mapH, HMap.mapH_mk, HTopEquiv_mk,
    HMap.coe_mapZ, ChainMap.toHMap_toLinearMap, coe_tateZ]
  change a • (Submodule.Quotient.mk (tateChain g (inlBlock n)) : ModSpan x P) = _
  rw [tateChain_inlBlock, ← Submodule.Quotient.mk_smul]
  exact congrArg _ (mul_one a)

theorem exists_eq_smul_tateClass (hf : ∀ i, f i = ∑ j, g i j * x j)
    (hxK : ∀ p, 0 < p → Subsingleton (H x P p)) (h : H (concat f x) P (Fintype.card (Fin n))) :
    ∃ b : P, h = b • tateClass x f g hf := by
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _
    ((HTopEquiv f (ModSpan x P) ((peelTop f x P).mapH (Fintype.card (Fin n)) h) :
      Submodule.torsionBySet P (ModSpan x P) (Set.range f)) : ModSpan x P)
  refine ⟨b, (peelTop_bijective f x P hxK (Fintype.card (Fin n))).1
    ((HTopEquiv f (ModSpan x P)).injective (Subtype.ext ?_))⟩
  rw [coe_HTopEquiv_peelTop_smul_tateClass]
  exact hb.symm

theorem wiebeMap_bijective (hf : ∀ i, f i = ∑ j, g i j * x j)
    (hxK : ∀ p, 0 < p → Subsingleton (H x P p)) (hfK : ∀ p, 0 < p → Subsingleton (H f P p)) :
    Function.Bijective (wiebeMap x f g hf) := by
  have hu := neg_one_pow_mul_self (P := P) n
  let E₁ : H (concat f x) P (Fintype.card (Fin n)) ≃ₗ[P]
      Submodule.torsionBySet P (ModSpan f P) (Set.range x) :=
    (LinearEquiv.ofBijective _ (peel_bijective f x P hfK _)).trans (HTopEquiv x (ModSpan f P))
  have hE₁ : ∀ a : P, (E₁ (a • tateClass x f g hf) : ModSpan f P) =
      Submodule.Quotient.mk (a * ((-1) ^ n * g.det)) := fun a =>
    coe_HTopEquiv_peel_smul_tateClass x f g hf a
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [wiebeMap_mk_eq_zero_iff] at hq
    have h1 : E₁ (((-1) ^ n * a) • tateClass x f g hf) = 0 := by
      apply Subtype.ext
      rw [hE₁, Submodule.coe_zero, Submodule.Quotient.mk_eq_zero, mem_smul_top_iff,
        show (-1 : P) ^ n * a * ((-1) ^ n * g.det) = ((-1 : P) ^ n * (-1) ^ n) * (a * g.det) by
          ring, hu,
        one_mul]
      exact hq
    have h2 : ((-1) ^ n * a) • tateClass x f g hf = 0 := E₁.injective (by rw [h1, map_zero])
    have h3 := coe_HTopEquiv_peelTop_smul_tateClass x f g hf ((-1) ^ n * a)
    rw [h2, map_zero, map_zero, Submodule.coe_zero, eq_comm, Submodule.Quotient.mk_eq_zero,
      mem_smul_top_iff] at h3
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have h4 := Ideal.mul_mem_left _ ((-1 : P) ^ n) h3
    rwa [← mul_assoc, hu, one_mul] at h4
  · intro t
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (t : P ⧸ Ideal.span (Set.range f))
    have hs' : (Submodule.Quotient.mk s : ModSpan f P) ∈
        Submodule.torsionBySet P (ModSpan f P) (Set.range x) := by
      refine (Submodule.mem_torsionBySet_iff _ _).mpr fun a => ?_
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_smul_top_iff,
          smul_eq_mul]
      have := (Submodule.mem_torsionBySet_iff _ _).mp t.2 a
      rw [← hs, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem] at this
      exact this
    obtain ⟨b, hb⟩ := exists_eq_smul_tateClass x f g hf hxK (E₁.symm ⟨_, hs'⟩)
    have hb' := congrArg (fun h => (E₁ h : ModSpan f P)) hb
    simp only [LinearEquiv.apply_symm_apply] at hb'
    rw [hE₁, Submodule.Quotient.eq, mem_smul_top_iff] at hb'
    refine ⟨Ideal.Quotient.mk _ (b * (-1) ^ n), Subtype.ext ?_⟩
    rw [coe_wiebeMap_mk, ← hs, Ideal.Quotient.eq,
        show b * (-1) ^ n * g.det - s = -(s - b * ((-1) ^ n * g.det)) by ring]
    exact neg_mem hb'

end WiebeAssembly
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

end Koszul
open scoped ColonSpanDet.Koszul.HMap ColonSpanDet.Koszul.ChainMap ColonSpanDet.Koszul

end ColonSpanDet

@[expose] public section

/-- **Colon ideals for a square matrix relation.** Let `P` be a commutative ring, let `x` and `f` be
`n`-tuples of elements of `P`, and let `g` be an `n × n` matrix over `P` with `f = g • x`.
Suppose the ideal `(f)` contains a weakly regular sequence of length `n`. Then
`(f) : (x) = (f) + (det g)` and `(f) : (det g) = (x)`.

Source: A. Corso, C. Polini and W. V. Vasconcelos, *Links of prime ideals*, Math. Proc.
Cambridge Philos. Soc. 115 (1994), 431–436, Theorem 2.5 (b) and (c), which it attributes to
D. G. Northcott, *A homological investigation of a certain residual ideal*, Math. Ann. 150
(1963), 99–110. It states both identities for a Noetherian ring in which `(f)` has grade `n` and
`(f) + (det g) ≠ P`, the second in the form `(f) : ((f) + (det g)) = (x)`; the two colon ideals
agree. In a Noetherian ring with `(f) ≠ P` the hypothesis here gives grade `n`: a weakly regular
sequence in a proper ideal is regular, and Krull's height theorem bounds the grade of `(f)` by
`n`. -/
public theorem Ideal.colon_span_eq_sup_span_det_of_isWeaklyRegular
    {P : Type*} [CommRing P] {n : ℕ} (x f : Fin n → P) (g : Matrix (Fin n) (Fin n) P)
    (hf : ∀ i, f i = ∑ j, g i j * x j)
    (hy : ∃ y : Fin n → P, RingTheory.Sequence.IsWeaklyRegular P (List.ofFn y) ∧
      ∀ i, y i ∈ Ideal.span (Set.range f)) :
    (Ideal.span (Set.range f)).colon (Ideal.span (Set.range x)) =
        Ideal.span (Set.range f) ⊔ Ideal.span {g.det} ∧
      (Ideal.span (Set.range f)).colon (Ideal.span {g.det}) = Ideal.span (Set.range x) := by
  obtain ⟨y, hy, hyf⟩ := hy
  have hfK : ∀ p, 0 < p → Subsingleton (ColonSpanDet.Koszul.H f P p) :=
    ColonSpanDet.Koszul.subsingleton_H_of_isWeaklyRegular_of_card_eq f P y hy hyf
      (Fintype.card_fin n).symm
  have hxK : ∀ p, 0 < p → Subsingleton (ColonSpanDet.Koszul.H x P p) :=
    ColonSpanDet.Koszul.subsingleton_H_of_isWeaklyRegular_of_card_eq x P y hy
      (fun k => ColonSpanDet.Koszul.span_le_span_of_eq x f g hf (hyf k)) (Fintype.card_fin n).symm
  have hb := ColonSpanDet.Koszul.wiebeMap_bijective x f g hf hxK hfK
  exact ⟨ColonSpanDet.Koszul.colon_span_eq_of_surjective x f g hf hb.2,
    ColonSpanDet.Koszul.colon_det_eq_of_injective x f g hf hb.1⟩

end
