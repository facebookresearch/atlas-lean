/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Factorizations.SVD
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Universal entanglement embezzlement with harmonic catalysts

Local unitaries can approximately extract any bipartite pure target while returning the catalyst
arbitrarily close to its initial state, without communicating or measuring.

## i. Overview

The catalyst has Schmidt amplitudes $a_j=1/\sqrt{jH_n}$, where $H_n=\sum_{j=1}^n1/j$.
Alice and Bob each have a catalyst register of dimension $n$ and a blank register of dimension
$m$. The ideal joint output is the original catalyst tensored with the chosen target. Closeness
is measured by the **unsquared** absolute inner product with that entire ideal output, not by
the target's marginal alone. A coefficient matrix $T$ denotes the ket $\sum_{ij}T_{ij}|i,j\rangle$.
With this convention Alice's $U$ and Bob's $V$ act as $T\mapsto U T V^{\mathsf T}$.

## ii. Key results

* `HarmonicEmbezzlement.schmidt_permutation` gives a common local permutation for a target
  already in Schmidt form. It reaches overlap at least $H_{\lfloor n/m\rfloor}/H_n$.
* `HarmonicEmbezzlement.universal_bound` allows any normalized complex target, not necessarily
  diagonal, real or full rank. It exhibits two local unitaries on the enlarged registers.
* `HarmonicEmbezzlement.universal_accuracy` gives one catalyst size threshold for all targets
  of a prescribed local dimension and any positive error tolerance.

## iii. Table of contents

* A. Sorted Schmidt products
* B. Mass in the largest coefficients
* C. The bipartite action of local unitaries
* D. Harmonic ratios and universal embezzlement

## iv. References

W. van Dam and P. Hayden, *Universal entanglement transformations without communication*, Phys.
Rev. A 67 (2003), no. 6, 060302(R), [DOI](https://doi.org/10.1103/PhysRevA.67.060302), read in
[arXiv:quant-ph/0201041v1](https://arxiv.org/pdf/quant-ph/0201041v1), titled *Embezzling
Entangled Quantum States*, (1), p. 1 and (2)–(4), p. 2. The middle sum in (4) is the harmonic
ratio used here. It is a lower bound, not the optimal overlap. The entropy and trace-distance
estimates (5)–(7) are not part of the result below.
-/

@[expose] public section

noncomputable section

open Matrix Finset Complex Filter
open scoped Matrix Kronecker Topology ComplexConjugate

namespace HarmonicEmbezzlement

/-! ## A. Sorted Schmidt products -/

/-- One local register of catalyst and target labels. -/
private abbrev X (n m : ℕ) :=
  Fin n × Fin m

/-- Real value of the harmonic normalizer. -/
private def H (n : ℕ) : ℝ :=
  (harmonic n : ℚ)

/-- One-based denominator of a zero-based catalyst index. -/
private def denom {n : ℕ} (i : Fin n) : ℝ :=
  i.val + 1

private lemma Hsum (n : ℕ) : ∑ j : Fin n, (denom j)⁻¹ = H n := by
  induction n with
  | zero => simp [H, harmonic]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, H, harmonic_succ, Rat.cast_add]
    change (∑ i : Fin n, (denom i)⁻¹) + (denom (Fin.last n))⁻¹ = _; rw [ih]
    simp [denom, H]

private lemma Hpos (n : ℕ) [NeZero n] : 0 < H n := by
  rw [← Hsum]
  exact Finset.sum_pos (fun i _ ↦ by unfold denom; positivity) Finset.univ_nonempty

/-- One normalized harmonic Schmidt amplitude. -/
private def a (n : ℕ) (i : Fin n) : ℝ :=
  Real.sqrt ((denom i)⁻¹ / H n)

private lemma a2 {n : ℕ} [NeZero n] (i : Fin n) : (a n i) ^ 2 = (denom i)⁻¹ / H n :=
  Real.sq_sqrt (div_nonneg (by unfold denom; positivity) (Hpos n).le)

private lemma unitA (n : ℕ) [NeZero n] : ∑ i : Fin n, (a n i) ^ 2 = 1 := by
  simp only [a2, ← Finset.sum_div, Hsum, div_self (Hpos n).ne']

/-- Squared target product coefficient before division by the harmonic normalizer. -/
private def raw {n m : ℕ} (σ : Fin m → ℝ) (p : X n m) : ℝ :=
  (σ p.2) ^ 2 / denom p.1

/-- Enumerate labels with the catalyst index varying fastest, so the blanks form a prefix. -/
private def enum (n m : ℕ) : X n m ≃ Fin (m * n) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

/-- Products in decreasing order of squared amplitude, with ties resolved by the sort. -/
private def sorted {n m : ℕ} (σ : Fin m → ℝ) : Fin (m * n) ≃ X n m :=
  (Tuple.sortDesc (raw σ ∘ (enum n m).symm)).trans (enum n m).symm

private lemma anti {n m : ℕ} (σ : Fin m → ℝ) : Antitone (raw σ ∘ sorted (n := n) σ) :=
  Tuple.antitone_sortDesc (raw σ ∘ (enum n m).symm)

/-- Rank of one occupied blank-input label in the initial ordering. -/
private def slot {n m : ℕ} [NeZero m] (i : Fin n) : Fin (m * n) :=
  enum n m (i, 0)

private lemma slot_val {n m : ℕ} [NeZero m] (i : Fin n) : (slot (m := m) i).val = i.val :=
  by simp [slot, enum, finProdFinEquiv]

/-- Target product label matched to a given nonzero input coefficient. -/
private def sample {n m : ℕ} [NeZero m] (σ : Fin m → ℝ) (i : Fin n) : X n m :=
  sorted σ (slot i)

private lemma count_lt (n : ℕ) {u : ℝ} (hu : 0 < u) :
    ((univ.filter fun j : Fin n ↦ denom j < u).card : ℝ) < u := by
  let K := univ.filter fun j : Fin n ↦ denom j < u
  by_cases hk : K.Nonempty
  · let j := K.max' hk; have hsub : K ⊆ Iic j := fun x hx ↦ mem_Iic.mpr (K.le_max' _ hx)
    have hmax : denom j < u := (mem_filter.mp (K.max'_mem hk)).2
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iic] at hcard
    exact
      lt_of_le_of_lt (show (K.card : ℝ) ≤ denom j by unfold denom; exact_mod_cast hcard)
        hmax
  · have he := Finset.not_nonempty_iff_eq_empty.mp hk; change (K.card : ℝ) < u
    simp [he, hu]

-- Above the t-th catalyst threshold the fiber in Schmidt column k has size < tσₖ²
-- whenever σₖ is positive. At least one such column gives strictness in the total count.
private lemma rankBound {n m : ℕ} [NeZero m] (σ : Fin m → ℝ) (hs : ∑ k, σ k ^ 2 = 1)
    (i : Fin n) : raw σ (sample σ i) ≤ (denom i)⁻¹ := by
  classical
  by_contra! bad
  let S := univ.filter fun p : X n m ↦ (denom i)⁻¹ < raw σ p
  have inc : (Iic (slot (m := m) i)).map (sorted σ).toEmbedding ⊆ S := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hp
    exact mem_filter.mpr ⟨mem_univ _, bad.trans_le (anti σ (mem_Iic.mp ht))⟩
  have low : denom i ≤ (S.card : ℝ) := by
    have h := card_le_card inc
    rw [card_map, Fin.card_Iic, slot_val] at h; unfold denom; exact_mod_cast h
  have hi : 0 < denom i := by unfold denom; positivity
  let K (k : Fin m) := univ.filter fun j : Fin n ↦ denom j < denom i * σ k ^ 2
  have size : (S.card : ℝ) = ∑ k, ((K k).card : ℝ) := by
    have eq (j : Fin n) (k : Fin m) :
      (denom i)⁻¹ < raw σ (j, k) ↔ denom j < denom i * σ k ^ 2 := by
      unfold raw
      rw [inv_eq_one_div,
        div_lt_div_iff₀ hi (show 0 < denom j by unfold denom; positivity)]
      simp [mul_comm]
    simp only [S, K, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Fintype.sum_prod_type, eq]
    rw [Finset.sum_comm]
  have leK (k : Fin m) : ((K k).card : ℝ) ≤ denom i * σ k ^ 2 := by
    by_cases h : σ k = 0
    · simp [K, h,
        show ∀ j : Fin n, ¬denom j < 0 from fun j ↦
            not_lt.mpr (by unfold denom; positivity)]
    · exact (count_lt n (mul_pos hi (sq_pos_of_ne_zero h))).le
  obtain ⟨k, hk⟩ : ∃ k, σ k ≠ 0 := by by_contra! h; simp [h] at hs
  have lt :=
    Finset.sum_lt_sum (fun k (_ : k ∈ univ) ↦ leK k)
      ⟨k, mem_univ _, count_lt n (mul_pos hi (sq_pos_of_ne_zero hk))⟩
  rw [← Finset.mul_sum, hs, mul_one, ← size] at lt; exact (not_lt.mpr low) lt

/-! ## B. Mass in the largest coefficients -/

private lemma top_mass {N : ℕ} (T S : Finset (Fin N)) (f : Fin N → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hcard : T.card ≤ S.card) (hi : ∀ i ∈ S, c ≤ f i) (ho : ∀ i ∉ S, f i ≤ c) :
    ∑ i ∈ T, f i ≤ ∑ i ∈ S, f i := by
  have h1 : ∑ i ∈ T, (f i - c) ≤ ∑ i ∈ T ∩ S, (f i - c) :=
    Finset.sum_le_sum_of_subset_of_nonpos inter_subset_left
      (by
        intro i hT hn
        exact sub_nonpos.mpr (ho i (fun hS ↦ hn (mem_inter.mpr ⟨hT, hS⟩))))
  have h2 : ∑ i ∈ T ∩ S, (f i - c) ≤ ∑ i ∈ S, (f i - c) :=
    Finset.sum_le_sum_of_subset_of_nonneg inter_subset_right
      (by intro i hS _; exact sub_nonneg.mpr (hi i hS))
  have h := h1.trans h2
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  linarith [mul_le_mul_of_nonneg_right (show (T.card : ℝ) ≤ S.card by exact_mod_cast hcard)
      hc]

/-- Embed the occupied input indices in the ordered list of all product labels. -/
private def slotEmb (n m : ℕ) [NeZero m] : Fin n ↪ Fin (m * n) :=
  ⟨slot, fun i j h ↦ Fin.ext (by simpa only [slot_val] using congrArg Fin.val h)⟩

/-- The first $\lfloor n/m\rfloor$ catalyst indices. -/
private def short (n m : ℕ) : Fin (n / m) ↪ Fin n :=
  Fin.castLEEmb (Nat.div_le_self n m)

/-- Ranks of all product labels in the complete $m$-column rectangle. -/
private def rectangle {n m : ℕ} (σ : Fin m → ℝ) : (Fin (n / m) × Fin m) ↪ Fin (m * n) :=
  ((short n m).prodMap (Function.Embedding.refl (Fin m))).trans (sorted σ).symm.toEmbedding

-- The rectangle contributes exactly H_{⌊n/m⌋} before dividing by H_n.
-- Its size is at most n, so its mass cannot exceed that of the sorted prefix.
private lemma rect_sum {n m : ℕ} [NeZero m] [NeZero n] (σ : Fin m → ℝ)
    (hs : ∑ k, σ k ^ 2 = 1) : H (n / m) ≤ ∑ j : Fin n, raw σ (sample σ j) := by
  let f := raw σ ∘ sorted (n := n) σ; let S := univ.map (slotEmb n m)
  let T := univ.map (rectangle (n := n) σ)
  let z : Fin n := ⟨n - 1, by have := NeZero.pos n; omega⟩; let c := f (slot (m := m) z)
  have hn : T.card ≤ S.card := by simpa [T, S] using Nat.div_mul_le_self n m
  have hc : 0 ≤ c := by dsimp [c, f, Function.comp, raw, denom]; positivity
  have hi : ∀ i ∈ S, c ≤ f i := by
    intro i h; obtain ⟨j, _, rfl⟩ := mem_map.mp h
    apply anti σ; change (slot (m := m) j).val ≤ (slot (m := m) z).val
    rw [slot_val, slot_val]; dsimp [z]; omega
  have ho : ∀ i ∉ S, f i ≤ c := by
    intro i h; apply anti σ; by_contra! hh
    have hval : i.val < (slot (m := m) z).val := hh; rw [slot_val] at hval
    let j : Fin n := ⟨i.val, hval.trans z.isLt⟩; apply h
    refine mem_map.mpr ⟨j, mem_univ _, ?_⟩; apply Fin.ext; exact slot_val j
  have val := top_mass T S f c hc hn hi ho; simp only [T, S, Finset.sum_map] at val
  change
    (∑ p : Fin (n / m) × Fin m, raw σ (sorted σ (rectangle σ p))) ≤
      ∑ j : Fin n, raw σ (sample σ j) at val
  have lab (p : Fin (n / m) × Fin m) : sorted σ (rectangle σ p) = (short n m p.1, p.2) :=
    (sorted σ).apply_symm_apply _
  simp_rw [lab] at val; rw [Fintype.sum_prod_type] at val
  have row (j : Fin (n / m)) : (∑ k : Fin m, raw σ (short n m j, k)) = (denom j)⁻¹ := by
    change (∑ k : Fin m, σ k ^ 2 / denom j) = _; rw [← Finset.sum_div, hs, one_div]
  simpa only [row, Hsum] using val

/-- Product Schmidt amplitude in the ideal joint target. -/
private def b {n m : ℕ} (σ : Fin m → ℝ) (x : X n m) : ℝ :=
  a n x.1 * σ x.2

private lemma b2 {n m : ℕ} [NeZero n] (σ : Fin m → ℝ) (x : X n m) :
    b σ x ^ 2 = raw σ x / H n := by rw [b, mul_pow, a2]; unfold raw; ring

private lemma gain {n m : ℕ} [NeZero n] [NeZero m] (σ : Fin m → ℝ) (hp : ∀ k, 0 ≤ σ k)
    (hs : ∑ k, σ k ^ 2 = 1) : H (n / m) / H n ≤ ∑ i : Fin n, a n i * b σ (sample σ i) := by
  have h : H (n / m) / H n ≤ ∑ i : Fin n, b σ (sample σ i) ^ 2 := by
    simp only [b2, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (rect_sum σ hs) (Hpos n).le
  refine h.trans (Finset.sum_le_sum fun i _ ↦ ?_); let x := sample σ i
  have hb : 0 ≤ b σ x := mul_nonneg (Real.sqrt_nonneg _) (hp _)
  have hh := div_le_div_of_nonneg_right (rankBound σ hs i) (Hpos n).le
  rw [← b2, ← a2] at hh
  have ha : 0 ≤ a n i := Real.sqrt_nonneg _; have hba : b σ x ≤ a n i := by nlinarith
  exact (pow_two _).le.trans (mul_le_mul_of_nonneg_right hba hb)

/-! ## C. The bipartite action of local unitaries -/

/-- Square complex coefficient matrix for a pure bipartite ket. -/
private abbrev Mat (ι : Type*) :=
  Matrix ι ι ℂ

/-- Group of unitaries acting on one local register. -/
private abbrev G (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  Matrix.unitaryGroup ι ℂ

/-- Diagonal coefficient matrix of real Schmidt amplitudes. -/
private def D {ι : Type*} [DecidableEq ι] (v : ι → ℝ) : Mat ι :=
  Matrix.diagonal fun i ↦ (v i : ℂ)

/-- The harmonic diagonal in its Schmidt basis. -/
private def cat (n : ℕ) :=
  D (a n)

/-- Coefficient matrix of the two first-label blank registers. -/
private def blank (m : ℕ) : Mat (Fin m) :=
  D fun k ↦ if k.val = 0 then 1 else 0

/-- Joint input in catalyst–target label order on each side. -/
private def start (n m : ℕ) :=
  cat n ⊗ₖ blank m

/-- Tensor product whose global overlap is tested. -/
private def ideal {m : ℕ} (n : ℕ) (T : Mat (Fin m)) :=
  cat n ⊗ₖ T

/-- Hilbert–Schmidt inner product of two ket coefficient matrices. -/
private def amp {ι : Type*} [Fintype ι] (A B : Mat ι) :=
  (Aᴴ * B).trace

/-- Algebraic two-sided coordinate change with an adjoint on the right. -/
private def rot {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : G ι) (A : Mat ι) :=
  U.val * A * V.valᴴ

private lemma u1 {ι : Type*} [Fintype ι] [DecidableEq ι] (U : G ι) : U.valᴴ * U.val = 1 :=
  U.prop.1

private lemma u2 {ι : Type*} [Fintype ι] [DecidableEq ι] (U : G ι) : U.val * U.valᴴ = 1 :=
  U.prop.2

private lemma rot_amp {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : G ι) (A B : Mat ι) :
    amp (rot U V A) (rot U V B) = amp A B := by
  unfold amp rot; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h : V.val * (Aᴴ * U.valᴴ) * (U.val * B * V.valᴴ) = (V.val * (Aᴴ * B)) * V.valᴴ := by
    calc
      _ = V.val * (Aᴴ * ((U.valᴴ * U.val) * (B * V.valᴴ))) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [u1, Matrix.one_mul]; simp [Matrix.mul_assoc]
  rw [h, Matrix.trace_mul_cycle, u1, Matrix.one_mul]

private lemma diag_amp {ι : Type*} [Fintype ι] [DecidableEq ι] (s t : ι → ℝ) :
    amp (D s) (D t) = ((∑ i, s i * t i : ℝ) : ℂ) := by
  simp [amp, D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]

private lemma tensorD {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (s : ι → ℝ)
    (t : κ → ℝ) : D s ⊗ₖ D t = D (fun p : ι × κ ↦ s p.1 * t p.2) := by
  simp [D, Matrix.diagonal_kronecker_diagonal]

/-- Unitary acting on the target register and leaving the catalyst register unchanged. -/
private def liftU {m : ℕ} (n : ℕ) (U : G (Fin m)) : G (X n m) :=
  ⟨(1 : Mat (Fin n)) ⊗ₖ U.val, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    simp [u2]⟩

private lemma lift_ideal {m : ℕ} (n : ℕ) (U V : G (Fin m)) (T : Mat (Fin m)) :
    ideal n (rot U V T) = rot (liftU n U) (liftU n V) (ideal n T) := by
  unfold ideal rot liftU
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Unitary matrix for a permutation of the local labels. -/
private def permU {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Equiv.Perm ι) : G ι :=
  ⟨p.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp⟩

private lemma permD {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Equiv.Perm ι)
    (v : ι → ℝ) : rot (permU p) (permU p) (D v) = D (v ∘ p) := by
  ext i j; unfold rot permU D; rw [Matrix.mul_apply, Finset.sum_eq_single (p i)]
  · by_cases h : i = j <;>
      simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Matrix.diagonal_apply, h, eq_comm]
  · intro k _ hk
    simp [Matrix.mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hk]
  · simp

/-- Bijection placing the original labels in decreasing product weight order. -/
private def placement {n m : ℕ} (σ : Fin m → ℝ) : Equiv.Perm (X n m) :=
  (enum n m).trans (sorted σ)

private lemma compare {n m : ℕ} [NeZero m] (σ : Fin m → ℝ) :
    let P := permU (placement (n := n) σ).symm
    amp (ideal n (D σ)) (rot P P (start n m)) =
      ((∑ i : Fin n, a n i * b σ (sample σ i) : ℝ) : ℂ) := by
  intro P; unfold ideal start cat blank; rw [tensorD, tensorD, permD, diag_amp]
  apply congrArg Complex.ofReal
  rw [← Equiv.sum_comp (placement (n := n) σ)]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_eq_single (0 : Fin m)]
  · simp [placement, sample, b, slot]; ring
  · intro k _ hk; have hv : k.val ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hv]
  · simp

/-- Entrywise conjugate of a local unitary. -/
private def starU {ι : Type*} [Fintype ι] [DecidableEq ι] (V : G ι) : G ι :=
  ⟨V.val.map star, Matrix.map_star_mem_unitaryGroup_iff.mpr V.prop⟩

/-- Local ket action, which uses the transpose of the physical unitary on Bob’s side. -/
private def act {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : G ι) (A : Mat ι) :=
  U.val * A * V.valᵀ

private lemma op {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : G ι) (P : Equiv.Perm ι)
    (A : Mat ι) :
    act (U * permU P) (starU V * permU P) A = rot U V (rot (permU P) (permU P) A) := by
  have hp : (permU P).valᵀ = (permU P).valᴴ := by
    ext i j
    simp [permU, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.conjTranspose_apply]
  change (U.val * (permU P).val) * A * ((starU V).val * (permU P).val)ᵀ = _
  rw [Matrix.transpose_mul, hp]; change _ * ((permU P).valᴴ * V.valᴴ) = _
  simp [rot, Matrix.mul_assoc]

-- Use the same basis permutation for both Schmidt registers. For the physical action
-- by transpose, the right singular-vector matrix must be conjugated on Bob’s side.
private lemma extraction {n m : ℕ} [NeZero n] [NeZero m] (T : Mat (Fin m))
    (hT : amp T T = 1) :
    ∃ U V : G (X n m), H (n / m) / H n ≤ ‖amp (ideal n T) (act U V (start n m))‖ := by
  obtain ⟨U, V, σ, hp, he⟩ := Matrix.exists_unitaryGroup_diagonal_nonneg T
  change T = rot U V (D σ) at he
  have hs : ∑ k, σ k ^ 2 = 1 := by
    rw [he, rot_amp, diag_amp] at hT
    exact_mod_cast (by simpa [pow_two] using hT : ((∑ k, σ k ^ 2 : ℝ) : ℂ) = 1)
  let p := (placement (n := n) σ).symm
  refine ⟨liftU n U * permU p, starU (liftU n V) * permU p, ?_⟩
  rw [he, lift_ideal, op, rot_amp, compare]; rw [Complex.norm_real, Real.norm_eq_abs]
  exact (gain σ hp hs).trans (le_abs_self _)

/-! ## D. Harmonic ratios and universal embezzlement -/

private lemma Hnext (n : ℕ) : H (n + 1) = H n + (n + 1 : ℝ)⁻¹ := by simp [H, harmonic_succ]

private lemma Hmono : Monotone H :=
  monotone_nat_of_le_succ fun i ↦ by
    rw [Hnext]
    exact le_add_of_nonneg_right (by positivity)

private lemma stretch (k t : ℕ) : H (k + t) ≤ H k + t / (k + 1 : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, Hnext]
    have hh : ((k + t : ℕ) + 1 : ℝ)⁻¹ ≤ (k + 1 : ℝ)⁻¹ := by
      push_cast
      apply inv_anti₀ (by positivity); linarith [Nat.cast_nonneg (α := ℝ) t]
    push_cast at *; rw [add_div, one_div]; linarith

private lemma gap (n m : ℕ) [NeZero m] : H n - H (n / m) ≤ m := by
  let k := n / m; have hk : k ≤ n := Nat.div_le_self n m
  have hh := stretch k (n - k); rw [Nat.add_sub_of_le hk] at hh
  have hn : n < (k + 1) * m := by
    have h := Nat.mod_lt n (NeZero.pos m)
    have eq := Nat.mod_add_div n m; dsimp [k]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (n / m) m]; omega
  have hq : ((n - k : ℕ) : ℝ) / (k + 1 : ℝ) ≤ m := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
      _ ≤ _ := by rw [mul_comm]; exact_mod_cast hn.le
  change H n - H k ≤ _; linarith

private lemma Hlim : Tendsto H atTop atTop := by
  have eq : H = fun n : ℕ ↦ ∑ i ∈ Finset.range n, (1 / (i + 1) : ℝ) := by
    funext n
    simp [H, harmonic, one_div]
  rw [eq]; exact Real.tendsto_sum_range_one_div_nat_succ_atTop

private lemma limit (m : ℕ) [NeZero m] : Tendsto (fun n ↦ H (n / m) / H n) atTop (𝓝 1) := by
  apply
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ ↦ 1 - (m : ℝ) / H n) (h :=
      fun _ : ℕ ↦ (1 : ℝ))
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (Hlim.const_div_atTop (m : ℝ))
  · exact tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn; have : NeZero n := ⟨by omega⟩
    apply (le_div_iff₀ (Hpos n)).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (Hpos n).ne']; linarith [gap n m]
  · filter_upwards [eventually_ge_atTop 1] with n hn; have : NeZero n := ⟨by omega⟩
    apply (div_le_iff₀ (Hpos n)).mpr; rw [one_mul]; exact Hmono (Nat.div_le_self ..)

/-- **Harmonic entanglement catalyst.** For $n\ge1$, the coefficient matrix of the catalyst
is diagonal with positive entries $1/\sqrt{jH_n}$ for $1\le j\le n$. The code uses zero-based
indices, so the denominator at index $i$ uses $i+1$.

Source: W. van Dam and P. Hayden, *Universal entanglement transformations without communication*,
Phys. Rev. A 67 (2003), no. 6, 060302(R), [DOI](https://doi.org/10.1103/PhysRevA.67.060302),
read in
[arXiv:quant-ph/0201041v1, (1)–(2), pp. 1–2](https://arxiv.org/pdf/quant-ph/0201041v1#page=2). -/
def harmonicCatalyst (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (((i.val : ℝ) + 1)⁻¹ / (harmonic n : ℝ)) : ℂ)

/-- **Catalyst with two blank registers.** For $n,m\ge 1$, each party holds one $n$-level
catalyst register
and one $m$-level target register. Both target registers start in their first basis ket, so the
joint input is $|\mu_n\rangle\otimes|0,0\rangle$. The coefficient matrix groups the two
registers on Alice's side as the row label and the two registers on Bob's side as the column.

Source: W. van Dam and P. Hayden, *Universal entanglement transformations without communication*,
Phys. Rev. A 67 (2003), no. 6, 060302(R), [DOI](https://doi.org/10.1103/PhysRevA.67.060302),
read in
[arXiv:quant-ph/0201041v1, (1)–(2), pp. 1–2](https://arxiv.org/pdf/quant-ph/0201041v1#page=2). -/
def blankInput (n m : ℕ) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  harmonicCatalyst n ⊗ₖ Matrix.diagonal fun i : Fin m ↦ ((if i.val = 0 then (1 : ℝ) else 0) : ℂ)

/-- **Bipartite local-unitary action.** With a pure state represented by its coefficient
matrix $M$, applying $U$ to Alice and $V$ to Bob gives $UMV^{\mathsf T}$. The right factor is
a transpose, not a conjugate transpose. Both operators act only on their own registers.

Source: W. van Dam and P. Hayden, *Universal entanglement transformations without communication*,
Phys. Rev. A 67 (2003), no. 6, 060302(R), [DOI](https://doi.org/10.1103/PhysRevA.67.060302),
read in
[arXiv:quant-ph/0201041v1, (1)–(2), pp. 1–2](https://arxiv.org/pdf/quant-ph/0201041v1#page=2). -/
def localAction {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : Matrix.unitaryGroup ι ℂ)
    (M : Matrix ι ι ℂ) : Matrix ι ι ℂ := U.val * M * V.valᵀ

/-- **Joint pure-state overlap amplitude.** For two complex coefficient matrices $M,N$,
the ket inner product is $\operatorname{Tr}(M^*N)$. Its absolute value, not its square, is
the quality measure in the finite-catalyst bound. A normalized state has self-overlap one.

Source: W. van Dam and P. Hayden, *Universal entanglement transformations without communication*,
Phys. Rev. A 67 (2003), no. 6, 060302(R), [DOI](https://doi.org/10.1103/PhysRevA.67.060302),
read in
[arXiv:quant-ph/0201041v1, (2)–(4), p. 2](https://arxiv.org/pdf/quant-ph/0201041v1#page=2).
Their (3) uses the absolute inner product; the middle sum in (4) is the harmonic ratio. -/
def innerAmplitude {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ) : ℂ := (Mᴴ * N).trace

private lemma sourceCat (n : ℕ) : harmonicCatalyst n = cat n := by
  simp [harmonicCatalyst, cat, D, a, denom, H]

private lemma sourceInput (n m : ℕ) : blankInput n m = start n m := by
  simp [blankInput, sourceCat, start, blank, D, apply_ite]

/-- **Normalization of the catalyst and blank input.** For positive dimensions the harmonic
Schmidt weights sum to one, so both $|\mu_n\rangle$ and $|\mu_n\rangle\otimes|0,0\rangle$
are normalized joint kets.

Source: W. van Dam and P. Hayden, *Universal entanglement transformations without communication*,
Phys. Rev. A 67 (2003), no. 6, 060302(R), [DOI](https://doi.org/10.1103/PhysRevA.67.060302),
read in
[arXiv:quant-ph/0201041v1, (1)–(2), pp. 1–2](https://arxiv.org/pdf/quant-ph/0201041v1#page=2). -/
theorem register_normalization (n m : ℕ) [NeZero n] [NeZero m] :
    innerAmplitude (harmonicCatalyst n) (harmonicCatalyst n) = 1 ∧
      innerAmplitude (blankInput n m) (blankInput n m) = 1 := by
  rw [sourceInput, sourceCat]
  change amp (cat n) (cat n) = 1 ∧ amp (start n m) (start n m) = 1
  have h : amp (cat n) (cat n) = 1 := by
    unfold cat; rw [diag_amp]; simp only [← pow_two, unitA, Complex.ofReal_one]
  have hb : amp (blank m) (blank m) = 1 := by
    unfold blank; rw [diag_amp]; simp [Fin.val_eq_zero_iff, mul_ite]
  refine ⟨h, ?_⟩
  unfold start amp; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]; change amp (cat n) (cat n) * amp (blank m) (blank m) = 1
  rw [h, hb, mul_one]

/-- **Embezzling a target already in Schmidt form.** For $n,m\ge 1$, let the nonnegative
amplitudes $\sigma_i$
have squared sum one. There is one permutation matrix $P$ of the $nm$ local basis labels such
that applying $P$ on **both** sides has absolute overlap at least $H_{\lfloor n/m\rfloor}/H_n$
with the joint catalyst and the desired Schmidt ket. Repeated and zero amplitudes are allowed.

Source: W. van Dam and P. Hayden, *Universal entanglement transformations without communication*,
Phys. Rev. A 67 (2003), no. 6, 060302(R), [DOI](https://doi.org/10.1103/PhysRevA.67.060302),
read in
[arXiv:quant-ph/0201041v1, (2)–(4), p. 2](https://arxiv.org/pdf/quant-ph/0201041v1#page=2).
Their (3) uses the absolute inner product; the middle sum in (4) is the harmonic ratio. -/
theorem schmidt_permutation (n m : ℕ) [NeZero n] [NeZero m] (σ : Fin m → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (hn : ∑ i, σ i ^ 2 = 1) :
    ∃ π : Equiv.Perm (Fin n × Fin m),
      let P := π.permMatrix ℂ
      (harmonic (n / m) : ℝ) / (harmonic n : ℝ) ≤ ‖innerAmplitude
        (harmonicCatalyst n ⊗ₖ Matrix.diagonal (fun i ↦ (σ i : ℂ))) (P * blankInput n m * Pᵀ)‖ := by
  let p := (placement (n := n) σ).symm
  let P := permU p
  have ht : P.valᵀ = P.valᴴ := by
    ext i j
    simp [P, permU, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.conjTranspose_apply]
  refine ⟨p, ?_⟩
  rw [sourceCat, sourceInput]
  change H (n / m) / H n ≤ ‖amp (ideal n (D σ)) (P.val * start n m * P.valᵀ)‖
  rw [ht]; change _ ≤ ‖amp (ideal n (D σ)) (rot P P (start n m))‖
  rw [compare, Complex.norm_real, Real.norm_eq_abs]; exact (gain σ hσ hn).trans (le_abs_self _)

/-- **Finite-size universal entanglement embezzlement.** Let $n,m\ge1$, and let $T$ be the
coefficient matrix of any normalized pure $m$-by-$m$ bipartite target. There are unitaries on
Alice's and Bob's respective $nm$-dimensional systems taking the blank input to a pure state
whose absolute inner product with $|\mu_n\rangle\otimes|T\rangle$ is at least
$H_{\lfloor n/m\rfloor}/H_n$. The catalyst is part of the overlap test. No optimality or exact
extraction is claimed, and squared fidelity would have the square of this lower bound.

Source: W. van Dam and P. Hayden, *Universal entanglement transformations without communication*,
Phys. Rev. A 67 (2003), no. 6, 060302(R), [DOI](https://doi.org/10.1103/PhysRevA.67.060302),
read in
[arXiv:quant-ph/0201041v1, (2)–(4), p. 2](https://arxiv.org/pdf/quant-ph/0201041v1#page=2).
Their (3) uses the absolute inner product; the middle sum in (4) is the harmonic ratio. -/
theorem universal_bound (n m : ℕ) [NeZero n] [NeZero m] (T : Matrix (Fin m) (Fin m) ℂ)
    (hn : innerAmplitude T T = 1) :
    ∃ U V : Matrix.unitaryGroup (Fin n × Fin m) ℂ,
      (harmonic (n / m) : ℝ) / (harmonic n : ℝ) ≤
        ‖innerAmplitude (harmonicCatalyst n ⊗ₖ T) (localAction U V (blankInput n m))‖ := by
  rw [sourceCat, sourceInput]
  exact extraction (n := n) T hn

/-- **Limit of the finite-catalyst bound.** For fixed target dimension $m\ge1$, the unsquared
overlap lower bound $H_{\lfloor n/m\rfloor}/H_n$ tends to one as the catalyst dimension grows.

Source: W. van Dam and P. Hayden, *Universal entanglement transformations without communication*,
Phys. Rev. A 67 (2003), no. 6, 060302(R), [DOI](https://doi.org/10.1103/PhysRevA.67.060302),
read in
[arXiv:quant-ph/0201041v1, (2)–(4), p. 2](https://arxiv.org/pdf/quant-ph/0201041v1#page=2).
Their (3) uses the absolute inner product; the middle sum in (4) is the harmonic ratio. -/
theorem harmonic_ratio_tendsto_one (m : ℕ) [NeZero m] :
    Tendsto (fun n ↦ (harmonic (n / m) : ℝ) / (harmonic n : ℝ)) atTop (𝓝 1) := limit m

/-- **One size threshold for all pure targets of a given dimension.** For each $m\ge1$ and
$\varepsilon>0$, every sufficiently large catalyst works for **every** normalized pure target
on $\mathbb C^m\otimes\mathbb C^m$. The two local unitaries may depend on the target; the
harmonic catalyst does not. The global overlap exceeds $1-\varepsilon$ without communication.

Source: W. van Dam and P. Hayden, *Universal entanglement transformations without communication*,
Phys. Rev. A 67 (2003), no. 6, 060302(R), [DOI](https://doi.org/10.1103/PhysRevA.67.060302),
read in
[arXiv:quant-ph/0201041v1, (1)–(4), pp. 1–2](https://arxiv.org/pdf/quant-ph/0201041v1#page=2). -/
theorem universal_accuracy (m : ℕ) [NeZero m] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ T : Matrix (Fin m) (Fin m) ℂ, innerAmplitude T T = 1 →
      ∃ U V : Matrix.unitaryGroup (Fin n × Fin m) ℂ,
        1 - ε < ‖innerAmplitude (harmonicCatalyst n ⊗ₖ T) (localAction U V (blankInput n m))‖ := by
  have ht := (harmonic_ratio_tendsto_one m).eventually (lt_mem_nhds (show 1-ε<1 by linarith))
  filter_upwards [eventually_ge_atTop 1, ht] with n hn hv
  intro T hT; have : NeZero n := ⟨by omega⟩
  obtain ⟨U, V, hu⟩ := universal_bound n m T hT
  exact ⟨U, V, hv.trans_le hu⟩

end HarmonicEmbezzlement
