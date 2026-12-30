/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
public import Mathlib.LinearAlgebra.Matrix.Permutation
import MathlibExt.LinearAlgebra.Matrix.GlynnPermanent
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Tactic.Linarith
/-!
# Unambiguous comparison with multiple copies

## i. Overview

Two sources provide $k$ copies of one unknown pure state and $l$ copies of another. A measurement
may declare them different or give an inconclusive outcome; it must never declare identical
inputs different. One fixed projector is optimal for every pair of inputs, not just on average.

## ii. Key results

* `MulticopyComparison.symmetric_power_span` identifies the symmetric subspace with the span of
  the tensor powers of single-system unit kets.
* `MulticopyComparison.greatest_effect` proves that the complement of the symmetric projector
  dominates every admissible different-outcome effect and is itself admissible.
* `MulticopyComparison.optimal_comparison` gives the pointwise maximum in terms of the copy counts
  and the squared overlap of the two kets, together with its explicit attainment.

## iii. Table of contents

* A. Permutations and the symmetric projector
* B. Tensor powers span the invariant subspace
* C. Universal no-error comparisons
* D. Counting exchanged labels and evaluating the success probability

## iv. References

M. Sedlák, M. Ziman, V. Bužek and M. Hillery, *Unambiguous comparison of ensembles of quantum
states*, Physical Review A 77 (2008), no. 4, 042304,
[DOI](https://doi.org/10.1103/PhysRevA.77.042304), read in arXiv:0712.1616v1, §II, (2.1)–(2.12),
p. 2. The paper derives the support constraint by averaging equal inputs, citing Hayashi et al.
[6] for (2.3); that earlier work was not consulted here. The span argument by polarization is
proved here. The coherent-state restriction and the Haar-averaged success rate are not treated.
-/

@[expose] public section

noncomputable section
open Matrix Complex Finset Equiv Submodule

open scoped Matrix ComplexOrder

namespace MulticopyComparison

variable {S H : Type*} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]

/-! ## A. Permutations and the symmetric projector -/

/-- Complex amplitudes indexed by assignments of basis labels to the copy slots. -/
private abbrev Vec (S H : Type*) := (S → H) → ℂ

/-- Matrices acting on the joint computational basis of all copy slots. -/
private abbrev Mat (S H : Type*) := Matrix (S → H) (S → H) ℂ

/-- Product of one local amplitude per slot, evaluated on a joint basis assignment. -/
private def tens (v : S → H → ℂ) : Vec S H := fun x ↦ ∏ s, v s (x s)

/-- Tensor power with the same (possibly unnormalized) amplitude vector at every slot. -/
private def powV (S : Type*) [Fintype S] (u : H → ℂ) : Vec S H := tens fun _ ↦ u

/-- Permutation of joint basis assignments obtained by precomposing with a slot permutation. -/
private def slot (g : Perm S) : Perm (S → H) where
  toFun x := x ∘ g
  invFun x := x ∘ g.symm
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

/-- Permutation matrix implementing the relabelling of slots on the joint space. -/
private def U (H : Type*) [DecidableEq H] (g : Perm S) : Mat S H :=
  Equiv.Perm.permMatrix ℂ (slot g)

private lemma Ua (g : Perm S) (w : Vec S H) :
    U H g *ᵥ w = fun x ↦ w (x ∘ g) := Matrix.permMatrix_mulVec _

private lemma Um (g h : Perm S) : U H g * U H h = U H (g*h) := by
  rw [U, U, ←Matrix.permMatrix_mul]; rfl

omit [DecidableEq S] [Fintype H] in
private lemma Us (g : Perm S) : (U H g)ᴴ = U H g⁻¹ := by
  rw [U, Matrix.conjTranspose_permMatrix]; rfl

/-- Reciprocal of the number of slot permutations, the weight assigned to each permutation. -/
private def c (S : Type*) [Fintype S] [DecidableEq S] : ℂ := (Fintype.card (Perm S) : ℂ)⁻¹

/-- Uniform average of the slot-permutation matrices. -/
private def P (S H : Type*) [Fintype S] [DecidableEq S] [DecidableEq H] : Mat S H :=
  c S • ∑ g : Perm S, U H g

/-- **Projector onto tensors symmetric in the copy slots.** The tensor basis is indexed by functions
from the finite set of slots $S$ to a single-system basis $H$. Average the permutation matrices
of all slot permutations with coefficient $1/|S|!$. This operator keeps exactly the vectors
invariant under permuting slots.

Source: M. Sedlák et al., *Unambiguous comparison of ensembles of quantum states*, Physical
Review A 77 (2008), no. 4, 042304, [DOI](https://doi.org/10.1103/PhysRevA.77.042304), read in
[arXiv:0712.1616v1, §II, (2.5)–(2.8), p. 2](https://arxiv.org/pdf/0712.1616v1#page=2). -/
def symmetrizer (S H : Type*) [Fintype S] [DecidableEq S] [DecidableEq H] :
    Matrix (S → H) (S → H) ℂ :=
  let perm (g : Perm S) : Perm (S → H) := {
    toFun := fun x ↦ x ∘ g
    invFun := fun x ↦ x ∘ g.symm
    left_inv := by intro x; ext i; simp
    right_inv := by intro x; ext i; simp }
  (Fintype.card (Perm S) : ℂ)⁻¹ • ∑ g : Perm S, Equiv.Perm.permMatrix ℂ (perm g)

private lemma act (w : Vec S H) :
    P S H *ᵥ w = c S • ∑ g : Perm S, (fun x ↦ w (x ∘ g)) := by
  simp only [P, Matrix.smul_mulVec, Matrix.sum_mulVec, Ua]

private lemma U_P (g : Perm S) : U H g * P S H = P S H := by
  unfold P
  rw [Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  simp_rw [Um]
  exact Equiv.sum_comp (Equiv.mulLeft g) _

private lemma P_U (g : Perm S) : P S H * U H g = P S H := by
  unfold P
  rw [Matrix.smul_mul, Matrix.sum_mul]
  congr 1
  simp_rw [Um]
  exact Equiv.sum_comp (Equiv.mulRight g) _

private lemma P_sq : P S H * P S H = P S H := by
  conv_lhs => lhs; unfold P
  rw [Matrix.smul_mul, Matrix.sum_mul]
  simp only [U_P, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp [c]

omit [Fintype H] in
private lemma P_h : (P S H).IsHermitian := by
  change (P S H)ᴴ = _
  simp only [P, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Us]
  rw [show star (c S)=c S by simp [c]]
  congr 1
  exact Equiv.sum_comp (Equiv.inv (Perm S)) _

private lemma inv_pow (u : H → ℂ) : P S H *ᵥ powV S u = powV S u := by
  rw [act]
  funext x
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have h (g : Perm S) : powV S u (x ∘ g) = powV S u x := Equiv.prod_comp g (fun i ↦ u (x i))
  simp [h, c]

omit [DecidableEq H] in
private lemma dot_tens (u v : S → H → ℂ) : star (tens u) ⬝ᵥ tens v = ∏ s, star (u s) ⬝ᵥ v s := by
  simp only [tens, dotProduct, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (a : H) ↦ star (u i a)*v i a)).symm

/-! ## B. Tensor powers span the invariant subspace -/

/-- Complex span of the identical tensor powers of single-system unit kets. -/
private def sp (S H : Type*) [Fintype S] [Fintype H] :=
  Submodule.span ℂ (Set.range fun ψ : Ket H ↦ powV S (ψ : H → ℂ))

omit [DecidableEq S] [DecidableEq H] in
private lemma raw_pow_mem [Nonempty S] (u : H → ℂ) : powV S u ∈ sp S H := by
  classical
  by_cases h : ∃ j, u j ≠ 0
  · let a := Real.sqrt (∑ j, ‖u j‖^2)
    have ha : 0 < a := by
      apply Real.sqrt_pos.mpr
      obtain ⟨j, hj⟩ := h
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨j, mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hj)⟩
    let ψ := Ket.normalize u h
    have hu (j : H) : u j = (a:ℂ)*ψ j := by
      change _ = (a:ℂ)*(u j/(a:ℂ)); field_simp [ne_of_gt ha]
    have e : powV S u = ((a:ℂ)^Fintype.card S) • powV S (ψ : H → ℂ) := by
      funext x; change (∏ i, u (x i)) = (a:ℂ)^Fintype.card S * ∏ i, ψ (x i)
      calc
        _ = ∏ i, ((a:ℂ)*ψ (x i)) := Finset.prod_congr rfl fun i _ ↦ hu _
        _ = _ := by simp [Finset.prod_mul_distrib]
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ψ, rfl⟩)
  · push Not at h; have hz : powV S u = 0 := by ext x; simp [powV, tens, h]
    rw [hz]; exact Submodule.zero_mem _

-- Polarization: at each joint basis assignment, the sum over slot permutations is a permanent.
-- Glynn's sign formula turns it into a signed sum of tensor powers.
private lemma ps_tens [Nonempty S] (v : S → H → ℂ) : P S H *ᵥ tens v ∈ sp S H := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := S))
  let e := (Fintype.equivFinOfCardEq hn).symm
  let δ (b : Fin n → Bool) : Fin (n + 1) → ℂ := Fin.cons 1 fun i ↦ if b i then -1 else 1
  have h : (2:ℂ)^n • ∑ g : Perm S, (fun x ↦ tens v (x ∘ g)) =
      ∑ b, (∏ i, δ b i) • powV S fun a ↦ ∑ i, δ b i * v (e i) a := by
    ext x
    let A : Matrix S S ℂ := .of fun i j ↦ v i (x j)
    have hA : Aᵀ.permanent = (A.submatrix e e).permanent := by
      rw [permanent_transpose]
      exact (Fintype.sum_equiv e.permCongr _ _ fun σ ↦ Fintype.prod_equiv e _ _ (by simp)).symm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change _ * Aᵀ.permanent = _
    rw [hA, permanent_glynn_sign_formula]
    exact Finset.sum_congr rfl fun b _ ↦ congrArg _ (e.prod_comp fun s ↦ ∑ i, δ b i * v (e i) (x s))
  rw [act]
  refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (pow_ne_zero n (two_ne_zero' ℂ))).mp ?_)
  exact h ▸ Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (raw_pow_mem _)

private lemma col_mem [Nonempty S] (z : S → H) : P S H *ᵥ (Pi.single z 1) ∈ sp S H := by
  let v (i : S) (a : H) : ℂ := if z i = a then 1 else 0
  have hx : tens v = Pi.single z 1 := by
    funext x
    simp only [tens, v, Fintype.prod_ite_zero, Finset.prod_const_one, Pi.single_apply]
    by_cases h : x = z
    · simp [h]
    · simp [h, show ¬∀ i, z i = x i from fun hu ↦ h (funext hu).symm]
  rw [← hx]; exact ps_tens _

private lemma span_eq [Nonempty S] : LinearMap.range (P S H).mulVecLin = sp S H := by
  classical
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have e : v = ∑ z, (v z) • Pi.single z 1 := by
      ext x
      simp [Pi.single_apply, smul_eq_mul, mul_ite]
    have hv := congrArg (P S H).mulVecLin e
    change (P S H).mulVecLin v ∈ sp S H
    rw [hv]
    simp only [map_sum, map_smul]
    exact Submodule.sum_mem _ (fun z _ ↦ Submodule.smul_mem _ _ (col_mem z))
  · apply Submodule.span_le.mpr; rintro _ ⟨u, rfl⟩; exact ⟨_, inv_pow (u:H → ℂ)⟩

private lemma eig_one (v : Vec S H) : P S H *ᵥ v = v ↔ ∀ g : Perm S, (fun x ↦ v (x ∘ g)) = v := by
  constructor
  · intro h g; calc
      _ = U H g *ᵥ v := (Ua g _).symm
      _ = U H g *ᵥ (P S H *ᵥ v) := by rw [h]
      _ = v := by rw [Matrix.mulVec_mulVec, U_P, h]
  · intro h
    rw [act]
    simp_rw [h]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    simp [c]

/-- **Tensor powers span the symmetric subspace.** With a nonempty finite set $S$ of copies,
the range of permutation averaging is the complex linear span of all $u^{\otimes |S|}$ with
$u$ a single-system unit ket. A vector is fixed by this projector exactly when it is fixed
by every slot permutation.

Source: M. Sedlák et al., *Unambiguous comparison of ensembles of quantum states*, Physical
Review A 77 (2008), no. 4, 042304, [DOI](https://doi.org/10.1103/PhysRevA.77.042304), read in
[arXiv:0712.1616v1, §II, (2.1)–(2.3), (2.7), p. 2](https://arxiv.org/pdf/0712.1616v1#page=2)
for the support of identical inputs and permutation averaging. The span identity is proved here. -/
theorem symmetric_power_span [Nonempty S] :
    LinearMap.range (symmetrizer S H).mulVecLin = Submodule.span ℂ
      (Set.range fun u : Ket H ↦ ((Ket.piProd (fun _ : S ↦ u)) : (S → H) → ℂ)) ∧
    ∀ v : (S → H) → ℂ, symmetrizer S H *ᵥ v = v ↔
      ∀ g : Perm S, (fun x ↦ v (x ∘ g)) = v := by
  exact ⟨span_eq, eig_one⟩

/-! ## C. Universal no-error comparisons -/

/-- Born quadratic form of an effect on a joint amplitude vector, taking its real part. -/
private def born (E : Mat S H) (x : Vec S H) := (star x ⬝ᵥ E *ᵥ x).re

/-- The two positivity conditions for a binary effect and its zero response on all identical unit
inputs, in amplitude-vector notation. -/
private def admiss (E : Mat S H) :=
  E.PosSemidef ∧ (1 - E).PosSemidef ∧ ∀ ψ : Ket H, born E (powV S (ψ : H → ℂ)) = 0

/-- **Unambiguous different-outcome effect.** The two outcomes are “different”, with effect
$E$, and “inconclusive”, with effect $I-E$. Both must be positive semidefinite. On every
identical pure input $u^{\otimes n}$ the Born probability of “different” must vanish. The same
measurement must satisfy this condition for every unit ket, not only for two specified states.

Source: M. Sedlák et al., *Unambiguous comparison of ensembles of quantum states*, Physical
Review A 77 (2008), no. 4, 042304, [DOI](https://doi.org/10.1103/PhysRevA.77.042304), read in
[arXiv:0712.1616v1, §II, (2.1), (2.4)–(2.6), p. 2](https://arxiv.org/pdf/0712.1616v1#page=2). -/
def IsComparisonEffect (E : Matrix (S → H) (S → H) ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef ∧ ∀ u : Ket H,
    let x : (S → H) → ℂ := Ket.piProd (fun _ : S ↦ u)
    (star x ⬝ᵥ E *ᵥ x).re = 0

private lemma dom [Nonempty S] {E : Mat S H} (h : admiss E) : ((1-P S H)-E).PosSemidef := by
  obtain ⟨hp, hq, hn⟩ := h
  have hs : sp S H ≤ LinearMap.ker E.mulVecLin := by
    apply Submodule.span_le.mpr; rintro _ ⟨ψ, rfl⟩; apply hp.dotProduct_mulVec_zero_iff.mp
    exact Complex.ext (hn ψ) (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg _)).2.symm
  have hEP : E * P S H = 0 := by
    apply Matrix.ext_of_mulVec_single; intro j
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]; apply hs; exact col_mem j
  have hPE : P S H * E = 0 := by
    simpa only [Matrix.conjTranspose_mul, P_h.eq, hp.1.eq,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hEP
  have hc := hq.mul_mul_conjTranspose_same (1-P S H)
  convert hc using 1
  rw [(isHermitian_one.sub P_h).eq]
  simp only [sub_mul, mul_sub, one_mul, mul_one, P_sq, hPE, hEP, zero_mul]
  abel

open scoped MatrixOrder in
private lemma test_admiss : admiss ((1:Mat S H)-P S H) := by
  have h : IsStarProjection (P S H) := ⟨P_sq, P_h⟩
  refine ⟨h.one_sub_nonneg.posSemidef, by simpa using h.nonneg.posSemidef, fun ψ ↦ ?_⟩
  simp [born, Matrix.sub_mulVec, inv_pow]

/-- **Greatest unambiguous state-comparison effect.** For a nonempty finite set of slots,
the complement $I-P_{\rm sym}$ of the fully symmetric projector is a valid
different-outcome effect. For every other valid effect
$E$, the difference $(I-P_{\rm sym})-E$ is positive semidefinite. Consequently this one fixed
measurement is optimal for each pure input pair.

Source: M. Sedlák et al., *Unambiguous comparison of ensembles of quantum states*, Physical
Review A 77 (2008), no. 4, 042304, [DOI](https://doi.org/10.1103/PhysRevA.77.042304), read in
[arXiv:0712.1616v1, §II, (2.1)–(2.12), p. 2](https://arxiv.org/pdf/0712.1616v1#page=2).
Sedlák et al. attribute the optimal measurement to Chefles, Andersson and Jex [2] (not read).
They formulate average success in (2.4), identify the optimal measurement in (2.5), and compute
its conditional probability in (2.12). Here $E\le I-P_{\rm sym}$ proves that this measurement is
optimal for every input pair separately. -/
theorem greatest_effect [Nonempty S] :
    IsComparisonEffect (1 - symmetrizer S H) ∧ ∀ E : Matrix (S → H) (S → H) ℂ,
      IsComparisonEffect E → ((1 - symmetrizer S H) - E).PosSemidef := by
  exact ⟨test_admiss, fun _ h ↦ dom h⟩

/-! ## D. Counting exchanged labels and evaluating the success probability -/

open scoped Pointwise

/-- Subsets of a slot type having the prescribed number of elements. -/
private abbrev Comb (S : Type*) (k : ℕ) := Set.powersetCard S k

/-- Product ket in amplitude coordinates for a labelled placement: use $p$ on the selected slots
and $q$ on their complement. -/
private def w (s : Finset S) (p q : Ket H) := tens (fun i ↦ if i∈s then (p:H → ℂ) else (q:H → ℂ))

omit [DecidableEq H] in
private lemma shift_w (s : Finset S) (p q : Ket H) (g : Perm S) :
    (fun x ↦ w s p q (x ∘ g)) = w (g • s) p q := by
  funext x
  unfold w tens
  rw [← Equiv.prod_comp g (fun i ↦ (if i ∈ g • s then (p:H → ℂ) else q) (x i))]
  apply Finset.prod_congr rfl
  intro i _
  have he : g i ∈ g • s ↔ i∈s := Finset.smul_mem_smul_finset_iff g
  simp only [he, Function.comp_apply]

private lemma equiv_w {k : ℕ} (s t : Comb S k) (p q : Ket H) :
    P S H *ᵥ w s.val p q = P S H *ᵥ w t.val p q := by
  let : MulAction.IsPretransitive (Perm S) (Comb S k) := Set.powersetCard.isPretransitive
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Perm S) s t
  have h : U H g *ᵥ w s.val p q = w t.val p q := by
    rw [Ua, shift_w, ← Set.powersetCard.coe_smul, hg]
  rw [← h, Matrix.mulVec_mulVec, P_U]
-- Average also over all subsets of the same size. Transitivity makes their projections
-- identical, and the sum of the unsymmetrized vectors is itself invariant.

private lemma avg_w (s : Finset S) (p q : Ket H) :
    ((Fintype.card S).choose s.card : ℂ) • (P S H *ᵥ w s p q) =
      ∑ t : Comb S s.card, w t.val p q := by
  classical
  let s₀ : Comb S s.card := ⟨s, rfl⟩
  have card : Fintype.card (Comb S s.card) = (Fintype.card S).choose s.card := by
    simpa only [Nat.card_eq_fintype_card] using Set.powersetCard.card (α:=S) (n:=s.card)
  have he (g : Perm S) : (∑ t : Comb S s.card, fun x ↦ w t.val p q (x ∘ g)) =
      ∑ t : Comb S s.card, w t.val p q := by
    simp_rw [shift_w, ← Set.powersetCard.coe_smul]
    exact Equiv.sum_comp (MulAction.toPerm g) (fun t : Comb S s.card ↦ w t.val p q)
  calc
    _ = ∑ t : Comb S s.card, P S H *ᵥ w t.val p q := by
      simp_rw [fun t ↦ equiv_w t s₀ p q]
      simp only [Finset.sum_const, Finset.card_univ, card, Nat.cast_smul_eq_nsmul]
      rfl
    _ = _ := by
      simp_rw [act]
      rw [← Finset.smul_sum, Finset.sum_comm]
      simp_rw [he]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      simp [c]

/-- Single-system complex overlap, conjugate-linear in the first ket. -/
private def alpha (p q : Ket H) := star (p : H → ℂ) ⬝ᵥ (q : H → ℂ)

omit [DecidableEq H] in
private lemma alpha_self (p : Ket H) : alpha p p = 1 := by
  unfold alpha dotProduct
  simp only [Pi.star_apply]
  simp_rw [mul_comm (star _) _, Complex.star_def, Complex.mul_conj]
  rw [←Complex.ofReal_sum, p.normalized, Complex.ofReal_one]

omit [DecidableEq H] in
private lemma alpha_rev (p q : Ket H) : alpha q p = star (alpha p q) := by
  simp only [alpha, dotProduct, star_sum, Pi.star_apply, star_mul, star_star]

private lemma prod_pow (s : Finset S) (z : ℂ) : (∏ i : S, if i∈s then z else 1) = z^s.card := by
  simp

omit [DecidableEq H] in
private lemma dot_w (s t : Finset S) (p q : Ket H) (ht : s.card = t.card) :
    star (w s p q) ⬝ᵥ w t p q = (Complex.normSq (alpha p q) : ℂ)^(s\t).card := by
  unfold w; rw [dot_tens]
  have he (i : S) :
      (star (if i∈s then (p:H → ℂ) else q) ⬝ᵥ (if i∈t then (p:H → ℂ) else q)) =
        (if i∈s\t then alpha p q else 1)*(if i∈t\s then star (alpha p q) else 1) := by
    by_cases hs : i∈s <;> by_cases hh : i∈t <;> simp only [hs, hh, Finset.mem_sdiff,
      not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true, ite_false, one_mul,
      mul_one] <;> first | exact alpha_self _ | exact alpha_rev _ _ | rfl
  simp_rw [he]
  rw [Finset.prod_mul_distrib, prod_pow, prod_pow, ← Finset.card_sdiff_comm ht, ←mul_pow,
    RCLike.star_def, Complex.mul_conj]

-- Record a target subset by the slots deleted from s and the slots added from its complement.
-- Both sets have the same size, bounded by the smaller copy count.
private lemma count (s : Finset S) (z : ℂ) :
    (∑ t : Comb S s.card, z^(s\t.val).card) =
      ∑ j : Fin (min s.card sᶜ.card+1),
        (s.card.choose j : ℂ)*(sᶜ.card.choose j : ℂ)*z^(j:ℕ) := by
  calc
    _ = ∑ t ∈ univ.powersetCard s.card, z^(s\t).card :=
      (Finset.sum_subtype _ (by simp [Set.powersetCard]) _).symm
    _ = ∑ a ∈ (range (min s.card sᶜ.card+1)).sigma fun j ↦ s.powersetCard j ×ˢ sᶜ.powersetCard j,
        z^a.1 := by
      refine Finset.sum_nbij' (fun t ↦ ⟨(s\t).card, s\t, t\s⟩) (fun a ↦ s\a.2.1 ∪ a.2.2)
        ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro t ht
        have h1 := Finset.card_sdiff_comm (mem_powersetCard.mp ht).2.symm
        have h2 : t\s ⊆ sᶜ := by grind [mem_compl]
        grind [card_le_card h2]
      · grind [mem_compl, card_union_of_disjoint, disjoint_left]
      · grind
      · rintro ⟨j, A, B⟩ h
        have h1 : s\(s\A ∪ B) = A := by grind [mem_compl]
        have h2 : (s\A ∪ B)\s = B := by grind [mem_compl]
        grind
    _ = _ := by simp [Finset.sum_sigma, Finset.sum_range]

omit [DecidableEq H] in
private lemma w_norm (s : Finset S) (p q : Ket H) : star (w s p q) ⬝ᵥ w s p q = 1 := by
  rw [dot_w s s p q rfl]; simp

private lemma scalar_w (s : Finset S) (p q : Ket H) :
    ((Fintype.card S).choose s.card:ℂ) * (star (w s p q) ⬝ᵥ (P S H *ᵥ w s p q)) =
    ∑ j : Fin (min s.card sᶜ.card+1),
        (s.card.choose j:ℂ)*(sᶜ.card.choose j:ℂ)*(Complex.normSq (alpha p q) : ℂ)^(j:ℕ) := by
  have h := congrArg (fun v : Vec S H ↦ star (w s p q) ⬝ᵥ v) (avg_w s p q)
  simp only [dotProduct_smul, smul_eq_mul, dotProduct_sum] at h
  rw [h]; simp_rw [fun (t : Comb S s.card) ↦ dot_w s t.val p q t.prop.symm]; exact count _ _

/-- One minus the normalized sum of squared overlaps over all possible exchange counts. -/
private def formula (k l : ℕ) (z : ℝ) :=
  1 - (∑ j : Fin (min k l+1), (k.choose j:ℝ)*(l.choose j:ℝ)*z^(j:ℕ))/((k+l).choose k:ℝ)

private lemma hit (s : Finset S) (p q : Ket H) :
    born (1-P S H) (w s p q) = formula s.card sᶜ.card (Complex.normSq (alpha p q)) := by
  let A := star (w s p q) ⬝ᵥ (P S H *ᵥ w s p q)
  have hc : 0 < (Fintype.card S).choose s.card := Nat.choose_pos (Finset.card_le_univ _)
  have he := congrArg Complex.re (scalar_w s p q)
  simp only [Complex.re_sum] at he
  have hA : ((Fintype.card S).choose s.card:ℝ)*A.re =
      ∑ j : Fin (min s.card sᶜ.card+1),
        (s.card.choose j:ℝ)*(sᶜ.card.choose j:ℝ)*(Complex.normSq (alpha p q))^(j:ℕ) := by
    simpa [A, Complex.mul_re, ← Complex.ofReal_pow] using he
  unfold born formula
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, w_norm, Complex.sub_re, Complex.one_re]
  congr 1
  have hcard : s.card+sᶜ.card = Fintype.card S := by
    rw [Finset.card_compl]; have := Finset.card_le_univ s; omega
  rw [hcard, ← hA]; change A.re = _; field_simp

private lemma maxBorn [Nonempty S] (s : Finset S) (p q : Ket H) :
    IsGreatest {t : ℝ | ∃ E : Mat S H, admiss E ∧ born E (w s p q) = t}
      (formula s.card sᶜ.card (Complex.normSq (alpha p q))) := by
  refine ⟨⟨1-P S H, test_admiss, hit s p q⟩, ?_⟩
  rintro _ ⟨E, hE, rfl⟩; rw [← hit]; have h := (dom hE).re_dotProduct_nonneg (w s p q)
  change 0 ≤ (star (w s p q) ⬝ᵥ ((1-P S H-E) *ᵥ w s p q)).re at h
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at h; exact sub_nonneg.mp h

/-- **Optimal success probability for comparing two batches of unknown pure states.** Put the
unit ket $p$ in the $k$ slots of $s$ and $q$ in the remaining $l$ slots. Over all universally
unambiguous different/inconclusive measurements, the greatest probability of declaring these
states different is one minus
$$\binom{k+l}{k}^{-1}\sum_{j=0}^{\min(k,l)}\binom{k}{j}\binom{l}{j}|\langle p,q\rangle|^{2j}.$$
The complement of the symmetric projector attains this probability for every input pair.
The labels of the slots are arbitrary; the result depends only on $k,l$ and the overlap.
Either batch may be empty, but not both. If either is empty, the optimum is zero.

Source: M. Sedlák et al., *Unambiguous comparison of ensembles of quantum states*, Physical
Review A 77 (2008), no. 4, 042304, [DOI](https://doi.org/10.1103/PhysRevA.77.042304), read in
[arXiv:0712.1616v1, §II, (2.4)–(2.12), p. 2](https://arxiv.org/pdf/0712.1616v1#page=2).
Sedlák et al. attribute the optimal measurement to Chefles, Andersson and Jex [2] (not read).
They formulate average success in (2.4), identify the optimal measurement in (2.5), and compute
its conditional probability in (2.12). Here $E\le I-P_{\rm sym}$ proves that this measurement is
optimal for every input pair separately. -/
theorem optimal_comparison [Nonempty S] (s : Finset S) (p q : Ket H) :
    let k := s.card
    let l := sᶜ.card
    let x : (S → H) → ℂ := Ket.piProd (fun i ↦ if i ∈ s then p else q)
    let prob := fun E : Matrix (S → H) (S → H) ℂ ↦ (star x ⬝ᵥ E *ᵥ x).re
    let z := Complex.normSq (Braket.dot p q)
    let value :=
      1 - (∑ j : Fin (min k l + 1), (k.choose j : ℝ) * (l.choose j : ℝ) * z^(j:ℕ)) /
      ((k+l).choose k : ℝ)
    IsGreatest {t : ℝ | ∃ E, IsComparisonEffect E ∧ prob E = t} value ∧
      prob (1 - symmetrizer S H) = value := by
  intro k l x prob z value
  have hx : x = w s p q := by
    funext y; change (∏ i, (if i ∈ s then p else q) (y i)) = ∏ i, _
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∈ s <;> simp only [h, ite_true, ite_false]
  have hv : value = formula s.card sᶜ.card (Complex.normSq (alpha p q)) := rfl
  have hb (E : Mat S H) : prob E = born E (w s p q) := by dsimp only [prob]; rw [hx]; rfl
  simp only [hb, hv]; exact ⟨maxBorn s p q, hit s p q⟩

end MulticopyComparison
