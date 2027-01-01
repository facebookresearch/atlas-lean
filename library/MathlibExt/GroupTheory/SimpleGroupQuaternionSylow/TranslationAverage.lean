/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.SectionTrace
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.SectionShift
import Mathlib.Algebra.Ring.Idempotent

/-!
# Removing an odd translation from a trace at a fourth root of unity

Average over an odd subgroup in the centralizer and split the integral projector into fixed
and complementary summands. The latter has vanishing restriction modulo two.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open Matrix

private abbrev leftM {G : Type} [Group G] [DecidableEq G] (R : Type) [CommRing R] (n : G) :=
  (Equiv.mulLeft n : Equiv.Perm G).permMatrix R

private theorem leftM_mul {G R : Type} [Group G] [DecidableEq G] [Fintype G] [CommRing R]
    (a b : G) : leftM R a * leftM R b = leftM R (b * a) := by
  rw [leftM, leftM, ← Matrix.permMatrix_mul]
  apply congrArg (fun σ : Equiv.Perm G ↦ σ.permMatrix R)
  ext x
  exact (mul_assoc ..).symm

private theorem average_properties {G N R : Type} [Group G] [Group N] [Fintype G] [DecidableEq G]
    [Fintype N] [CommRing R] (f : N →* G) (z : R) (hz : z * Fintype.card N = 1) :
    let L := fun n : N ↦ leftM R (f n)
    let Q := z • ∑ n, L n
    Q * Q = Q ∧ (∀ n, Q * L n = Q ∧ L n * Q = Q) ∧
      ∀ A : Matrix G G R, (∀ n, Commute A (L n)) → Commute A Q := by
  intro L Q
  have hmul (a b : N) : L a * L b = L (b * a) := by simp only [L, map_mul, leftM_mul]
  have hfix (n : N) : Q * L n = Q ∧ L n * Q = Q := by
    constructor
    · change (z • ∑ a, L a) * L n = _
      rw [smul_mul_assoc, Finset.sum_mul]
      simp only [hmul]
      exact congrArg (z • ·) (Equiv.sum_comp (Equiv.mulLeft n) L)
    · change L n * (z • ∑ a, L a) = _
      rw [mul_smul_comm, Finset.mul_sum]
      simp only [hmul]
      exact congrArg (z • ·) (Equiv.sum_comp (Equiv.mulRight n) L)
  refine ⟨?_, hfix, fun A h ↦ (Commute.sum_right _ _ _ fun n _ ↦ h n).smul_right z⟩
  change Q * (z • ∑ n, L n) = Q
  rw [mul_smul_comm, Finset.mul_sum, Finset.sum_congr rfl (fun n _ ↦ (hfix n).1),
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul, hz, one_smul]

/-- **Trace invariance under a local odd translation.** Let $w^4=1$ in a finite group $G$ and
$f:N\to C_G(w)$ be a group map from a finite group whose order is invertible in the coefficient
domain $R$ of characteristic zero. Fix $a\in N$ with $f(a)$ of odd order, and let $q$ have odd
order and commute with $w$. Let $E$ be an idempotent commuting with all left-right translations.
Suppose, after reduction to a nonzero ring of characteristic two, its entries on $C_G(w)$ are
unchanged upon left-translating the first index by $f(N)$. Then the trace of $E$ times the
permutation $x\mapsto wf(a)xw^{-1}q$ equals that for $x\mapsto wxw^{-1}q$. The map $f$ need not
be injective.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, comparison of ordinary values in Theorem 13.11)][dade1971simple]. -/
public theorem trace_shift_odd_factor {G N R K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Group N] [Fintype N] [CommRing R] [IsDomain R] [CharZero R] [CommRing K] [Nontrivial K]
    [CharP K 2] (r : R →+* K) (E : Matrix G G R) (hE : IsIdempotentElem E) (w q : G)
    (hw : w ^ 4 = 1) (hq : Commute w q) (hoq : Odd (orderOf q)) (f : N →* G)
    (hwf : ∀ n, Commute w (f n)) (a : N) (hoa : Odd (orderOf (f a)))
    (hz : IsUnit (Fintype.card N : R))
    (hcomm : ∀ g h : G, Commute (Equiv.Perm.permMatrix R
      ((Equiv.mulLeft g).trans (Equiv.mulRight h))) E)
    (hrow : ∀ n : N, ∀ x ∈ Subgroup.centralizer ({w} : Set G), ∀ y ∈ Subgroup.centralizer {w},
      r (E (f n * x) y) = r (E x y)) :
    let T (b : G) : Equiv.Perm G := (Equiv.mulLeft (w * b)).trans (Equiv.mulRight (w⁻¹ * q))
    (E * (T (f a)).permMatrix R).trace = (E * (T 1).permMatrix R).trace := by
  classical
  intro T
  let L (n : N) := leftM R (f n)
  let z := Ring.inverse (Fintype.card N : R)
  have hc : z * Fintype.card N = 1 := Ring.inverse_mul_cancel _ hz
  let Q := z • ∑ n, L n
  obtain ⟨hQ, hfix, havg⟩ := average_properties f z hc
  have hL (n : N) : Commute E (L n) := by
    have he : (Equiv.mulLeft (f n)).trans (Equiv.mulRight (1 : G)) = Equiv.mulLeft (f n) := by
      ext x
      exact mul_one _
    have h := (hcomm (f n) 1).symm
    rw [he] at h
    exact h
  have heq : Commute E Q := havg E hL
  let V := (1 - Q) * E
  have hv : IsIdempotentElem V := IsIdempotentElem.mul_of_commute
    ((Commute.one_left E).sub_left heq.symm) (IsIdempotentElem.one_sub hQ) hE
  let H := Subgroup.centralizer ({w} : Set G)
  have hres (x : G) (hx : x ∈ H) (y : G) (hy : y ∈ H) : r (V x y) = 0 := by
    have hval (n : N) : (L n * E) x y = E (f n * x) y := by
      simp only [L, leftM, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
        submatrix_apply, id_eq, Equiv.coe_mulLeft]
    change r (((1 - Q) * E) x y) = 0
    simp only [sub_mul, one_mul, Matrix.sub_apply, Q, smul_mul_assoc, Finset.sum_mul,
      Matrix.smul_apply, Matrix.sum_apply, hval, smul_eq_mul, map_sub, map_mul, map_sum,
      hrow _ x hx y hy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, ← map_natCast r, ← map_mul, hc, map_one, one_mul, sub_self]
  let M (b : G) := (T b).permMatrix R
  have hbase (n : N) : Commute (M 1) (L n) := by
    change (T 1).permMatrix R * (Equiv.mulLeft (f n) : Equiv.Perm G).permMatrix R =
      (Equiv.mulLeft (f n) : Equiv.Perm G).permMatrix R * (T 1).permMatrix R
    rw [← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul]
    apply congrArg (fun σ : Equiv.Perm G ↦ σ.permMatrix R)
    ext x
    change f n * (w * 1 * x * (w⁻¹ * q)) = w * 1 * (f n * x) * (w⁻¹ * q)
    simp only [mul_one, mul_assoc, (hwf n).symm.left_comm]
  have heM (b : G) : Commute (M b) E := hcomm _ _
  have hcomp (n : N) : M (f n) = L n * M 1 := by
    change _ = (Equiv.mulLeft (f n) : Equiv.Perm G).permMatrix R * (T 1).permMatrix R
    rw [← Matrix.permMatrix_mul]
    apply congrArg (fun σ : Equiv.Perm G ↦ σ.permMatrix R)
    ext x
    change w * f n * x * (w⁻¹ * q) = w * 1 * (f n * x) * (w⁻¹ * q)
    rw [mul_one, mul_assoc w]
  have htq : Commute (M 1) Q := havg _ hbase
  have hqa : Commute (L a) Q := (hfix a).2.trans (hfix a).1.symm
  have htqa : Commute (M (f a)) Q := (hcomp a).symm ▸ hqa.mul_left htq
  have hzero (b : G) (hb : Commute w b) (ho : Odd (orderOf b)) (hbc : Commute (M b) Q) :
      (V * M b).trace = 0 := by
    obtain ⟨hS, hper⟩ := section_shift_periods w b q hw hb hq ho hoq
    exact trace_zero_off_even_cycles r V (T b) H hv
      (((Commute.one_right _).sub_right hbc).mul_right (heM b)) hS hper hres
  have hz1 := hzero 1 (.one_right _) (by simp) htq
  have hza := hzero (f a) (hwf a) hoa htqa
  have htr (b : G) (hb : (V * M b).trace = 0) : (E * M b).trace = (Q * E * M b).trace := by
    simpa only [V, sub_mul, one_mul, Matrix.trace_sub, sub_eq_zero] using hb
  rw [htr _ hza, htr _ hz1, hcomp, ← mul_assoc, mul_assoc Q E, (hL a).eq,
    ← mul_assoc Q, (hfix a).1]

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
