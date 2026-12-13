/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic

/-!
# Quantum polynomial threshold sharing

One finite-field register can be shared among $2h+1$ parties so that any $h+1$ recover it
coherently and at most $h$ parties have no information about it.

## i. Overview

The secret $s$ occupies the coefficient of $t^h$, even when that coefficient is zero.
The $h$ lower coefficients are in uniform superposition. The shares are the evaluations of
the resulting polynomial at distinct field points. The encoding does not designate a particular
set of parties as authorized. Any choice of $h+1$ parties, and any ordering of them and their
complement, gives a decoding permutation on those $h+1$ registers alone. For $h>0$ the other
$h$ shares remain entangled with the decoder's workspace, not with the recovered secret or its
reference; for $h=0$ both registers are trivial.

## ii. Key results

* `PolynomialThreshold.encoding_isometry` proves that the normalized columns are orthonormal.
* `PolynomialThreshold.coherent_recovery` computes every joint amplitude after a local decoder.
* `PolynomialThreshold.coalition_secrecy` computes the marginal with a reference for a coalition
  of any size at most $h$.

## iii. Table of contents

* A. Polynomial evaluations and the encoding
* B. A decoder on any authorized registers
* C. Coherent recovery and normalization
* D. Marginals of unauthorized coalitions

## iv. References

R. Cleve, D. Gottesman and H.-K. Lo, *How to Share a Quantum Secret*, Phys. Rev. Lett. 83
(1999), 648–651, [DOI](https://doi.org/10.1103/PhysRevLett.83.648), read in
[arXiv:quant-ph/9901025v1](https://arxiv.org/pdf/quant-ph/9901025v1), Theorem 5, (5) and
(8)–(10), p. 3, and (11), p. 4. They choose a prime field and compare their polynomial codes
to those of Aharonov and Ben-Or [18]; [18] was not consulted here. The generality of an
arbitrary finite field with the required distinct points is proved here. No prime-selection
bound or mixed-state scheme obtained by discarding shares is asserted.
-/

@[expose] public section

noncomputable section

namespace PolynomialThreshold

open Matrix Finset Complex
open scoped Matrix ComplexConjugate

variable {F I R : Type*} [Field F] [Fintype F] [DecidableEq F] {h : ℕ}

/-! ## A. Polynomial evaluations and the encoding -/

/-- **Polynomial evaluated in a share.** For a secret field label $s$ and lower coefficients
$c_0,\ldots,c_{h-1}$, evaluate $s t^h+\sum_{j<h}c_jt^j$. The secret is the coefficient of $t^h$.
For $h>0$ this is distinct from the constant coefficient; for $h=0$ the polynomial is the
constant $s$. Degree strictly smaller than $h$ is allowed when $s=0$.

Source: R. Cleve, D. Gottesman and H.-K. Lo, *How to Share a Quantum Secret*, Phys. Rev. Lett.
83 (1999), 648–651, [DOI](https://doi.org/10.1103/PhysRevLett.83.648), read in
[arXiv:quant-ph/9901025v1, (5), p. 3](https://arxiv.org/pdf/quant-ph/9901025v1#page=3).
The arbitrary-field polynomial evaluation is defined here. -/
def value (s : F) (c : Fin h → F) (t : F) : F := (∑ j, t ^ j.val * c j) + t ^ h * s

/-- **Polynomial encoding matrix.** Rows are full physical share strings and columns
are secret labels. In column $s$ a string of polynomial evaluations has amplitude
$1/\sqrt{q^h}$, where $q$ is the field size, and every other string has amplitude zero.
Distinct evaluation points, together with at least $h+1$ shares, distinguish the coefficient
vectors in this superposition. In the threshold scheme there are $2h+1$ distinct evaluation
points, and $V^*V=I$.

Source: R. Cleve, D. Gottesman and H.-K. Lo, *How to Share a Quantum Secret*, Phys. Rev. Lett.
83 (1999), 648–651, [DOI](https://doi.org/10.1103/PhysRevLett.83.648), read in
[arXiv:quant-ph/9901025v1, Theorem 5, (5), p. 3](https://arxiv.org/pdf/quant-ph/9901025v1#page=3).
They choose prime $q$; the encoding matrix over an arbitrary finite field is defined here. -/
def encodingMatrix (h : ℕ) (a : I ↪ F) : Matrix (I → F) F ℂ := by
  classical
  exact .of fun w s ↦ if ∃ c : Fin h → F, ∀ i, w i = value s c (a i) then
    (((Real.sqrt (Fintype.card (Fin h → F)))⁻¹ : ℝ) : ℂ) else 0

/-- **Joint encoding of amplitudes.** Multiply the secret factor by the encoding matrix,
leaving the reference label unchanged. The input amplitudes may be complex and need not
factor into amplitudes of the two registers.

Source: R. Cleve, D. Gottesman and H.-K. Lo, *How to Share a Quantum Secret*, Phys. Rev. Lett.
83 (1999), 648–651, [DOI](https://doi.org/10.1103/PhysRevLett.83.648), read in
[arXiv:quant-ph/9901025v1, (5), p. 3](https://arxiv.org/pdf/quant-ph/9901025v1#page=3).
The encoded amplitudes with an explicit reference register are defined here. -/
def encode (h : ℕ) (a : I ↪ F) (ψ : R × F → ℂ) (r : R) (w : I → F) : ℂ :=
  ∑ s, encodingMatrix h a w s * ψ (r, s)

/-! ## B. A decoder on any authorized registers -/

/-- Evaluation at as many distinct points as there are coefficients. -/
private def vand {m : ℕ} (v : Fin m ↪ F) : (Fin m → F) ≃ (Fin m → F) := by
  let V := Matrix.vandermonde (v : Fin m → F)
  have hu : IsUnit V := (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 v.injective))
  exact Equiv.ofBijective V.mulVec
    ⟨Matrix.mulVec_injective_iff_isUnit.2 hu, Matrix.mulVec_surjective_iff_isUnit.2 hu⟩

/-- Append the top coefficient and evaluate on the authorized block. -/
private def allEval (a : Fin (h + 1) ↪ F) : F × (Fin h → F) ≃ (Fin (h + 1) → F) :=
  (Fin.snocEquiv (fun _ : Fin (h + 1) ↦ F)).trans (vand a)

omit [Fintype F] [DecidableEq F] in
private lemma allEval_apply (a : Fin (h + 1) ↪ F) (s : F) (c : Fin h → F) (i : Fin (h + 1)) :
    allEval a (s, c) i = value s c (a i) := by
  change (∑ j : Fin (h + 1), a i ^ j.val * Fin.snoc (α := fun _ : Fin (h + 1) ↦ F) c s j) = _
  rw [Fin.sum_univ_castSucc]; simp [value]

/-- For fixed top coefficient, evaluation on the complementary block is an affine bijection. -/
private def lowEval (b : Fin h ↪ F) (s : F) : (Fin h → F) ≃ (Fin h → F) where
  toFun c i := vand b c i + b i ^ h * s
  invFun y := (vand b).symm (fun i ↦ y i - b i ^ h * s)
  left_inv c := by simp
  right_inv y := by funext i; simp

omit [Fintype F] [DecidableEq F] in
private lemma lowEval_apply (b : Fin h ↪ F) (s : F) (c : Fin h → F) (i : Fin h) :
    lowEval b s c i = value s c (b i) := rfl

/-- Re-express the lower coefficients by complementary evaluations, keeping the top slot. -/
private def disentangle (b : Fin h ↪ F) : F × (Fin h → F) ≃ F × (Fin h → F) where
  toFun x := (x.1, lowEval b x.1 x.2)
  invFun x := (x.1, (lowEval b x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- Restriction of the evaluation points to the first group of a partition. -/
private def leftPoints (a : I ↪ F) (e : Fin (h + 1) ⊕ Fin h ≃ I) : Fin (h + 1) ↪ F :=
  ⟨fun i ↦ a (e (.inl i)), a.injective.comp (e.injective.comp Sum.inl_injective)⟩

/-- Restriction of the evaluation points to the complementary group. -/
private def rightPoints (a : I ↪ F) (e : Fin (h + 1) ⊕ Fin h ≃ I) : Fin h ↪ F :=
  ⟨fun i ↦ a (e (.inr i)), a.injective.comp (e.injective.comp Sum.inr_injective)⟩

/-- **Authorized decoding permutation.** The partition selects any $h+1$ authorized shares and
orders their $h$-share complement. Invert the authorized evaluations to recover the coefficient
vector. Retain its top coefficient $s$; replace the lower coefficients by the $h$ evaluations
of the same polynomial on the complement. The decoder changes only the authorized registers:
it uses the public points on the other side, not the values stored there.

Source: R. Cleve, D. Gottesman and H.-K. Lo, *How to Share a Quantum Secret*, Phys. Rev. Lett.
83 (1999), 648–651, [DOI](https://doi.org/10.1103/PhysRevLett.83.648), read in
[arXiv:quant-ph/9901025v1, (8)–(10), p. 3;
(11), p. 4](https://arxiv.org/pdf/quant-ph/9901025v1#page=3).
They describe the decoding for prime $q$; the permutation over an arbitrary finite field is
defined here. -/
@[no_expose] def decodeLabels (a : I ↪ F) (e : Fin (h + 1) ⊕ Fin h ≃ I) :
    (Fin (h + 1) → F) ≃ F × (Fin h → F) :=
  (allEval (leftPoints a e)).symm.trans (disentangle (rightPoints a e))

/-- **Joining authorized and complementary shares.** Combine two ordered strings into one
physical string using a partition of the share positions. This only relabels registers.

Source: R. Cleve, D. Gottesman and H.-K. Lo, *How to Share a Quantum Secret*, Phys. Rev. Lett.
83 (1999), 648–651, [DOI](https://doi.org/10.1103/PhysRevLett.83.648), read in
[arXiv:quant-ph/9901025v1, (10)–(11), pp. 3–4](https://arxiv.org/pdf/quant-ph/9901025v1#page=4).
The explicit register reindexing is defined here. -/
def assemble {A B X : Type*} (e : A ⊕ B ≃ I) (u : A → X) (z : B → X) (i : I) : X :=
  Sum.elim u z (e.symm i)

omit [Fintype F] [DecidableEq F] in
private lemma support (a : I ↪ F) (e : Fin (h + 1) ⊕ Fin h ≃ I) (u : Fin (h + 1) → F)
    (z : Fin h → F) (s : F) :
    (∃ c : Fin h → F, ∀ i, assemble e u z i = value s c (a i)) ↔ decodeLabels a e u = (s, z) := by
  let A := leftPoints a e
  let B := rightPoints a e
  constructor
  · rintro ⟨c, hc⟩
    have ha : allEval A (s, c) = u := by
      funext i; rw [allEval_apply]; simpa [assemble, A, leftPoints] using (hc (e (.inl i))).symm
    have hb : lowEval B s c = z := by
      funext i; rw [lowEval_apply]; simpa [assemble, B, rightPoints] using (hc (e (.inr i))).symm
    change disentangle B ((allEval A).symm u) = _
    rw [←ha, Equiv.symm_apply_apply]; exact Prod.ext rfl hb
  · intro he
    let t := (allEval A).symm u
    change disentangle B t = (s, z) at he
    have hs : t.1 = s := congrArg Prod.fst he
    have hz : lowEval B t.1 t.2 = z := congrArg Prod.snd he
    have hu : allEval A (t.1, t.2) = u := (allEval A).apply_symm_apply u
    refine ⟨t.2, fun i ↦ ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    cases i with
    | inl j =>
      have hj := (congrFun hu j).symm.trans (allEval_apply A t.1 t.2 j)
      simpa only [assemble, Equiv.symm_apply_apply, Sum.elim_inl, ← hs, A, leftPoints,
        Function.Embedding.coeFn_mk] using hj
    | inr j =>
      simpa [assemble, B, rightPoints, ←hs, lowEval_apply] using (congrFun hz j).symm

omit [Fintype F] [DecidableEq F] in
/-- **Where the decoder sends each polynomial basis string.** If its input consists of the
$h+1$ authorized evaluations of a polynomial, the permutation outputs the top coefficient and
the $h$ evaluations on the remaining points, in their specified order.

Source: R. Cleve, D. Gottesman and H.-K. Lo, *How to Share a Quantum Secret*, Phys. Rev. Lett.
83 (1999), 648–651, [DOI](https://doi.org/10.1103/PhysRevLett.83.648), read in
[arXiv:quant-ph/9901025v1, steps 1–4,
(10)–(11), pp. 3–4](https://arxiv.org/pdf/quant-ph/9901025v1#page=4).
The arbitrary-finite-field version is proved here. -/
theorem decode_evaluations (a : I ↪ F) (e : Fin (h + 1) ⊕ Fin h ≃ I) (s : F) (c : Fin h → F) :
    decodeLabels a e (fun i ↦ value s c (a (e (.inl i)))) =
      (s, fun j ↦ value s c (a (e (.inr j)))) := by
  apply (support a e _ _ s).mp
  refine ⟨c, fun i ↦ ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  cases i <;> simp [assemble]

/-! ## C. Coherent recovery and normalization -/

/-- The real coefficient of every basis ket occurring in one encoded column. -/
private def scale (F : Type*) [Fintype F] (h : ℕ) : ℂ :=
  (((Real.sqrt (Fintype.card (Fin h → F)))⁻¹ : ℝ) : ℂ)

omit [Field F] [DecidableEq F] in
private lemma scale_conj : conj (scale F h) = scale F h := by simp [scale]

omit [Field F] [DecidableEq F] in
private lemma scale_sq : scale F h * scale F h = (Fintype.card (Fin h → F) : ℂ)⁻¹ := by
  unfold scale; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  norm_num

private lemma normalizer {K : Type*} [Fintype K] [Nonempty K] :
    (Fintype.card (Fin h → K) : ℂ) * (scale K h * scale K h) = 1 := by
  rw [scale_sq]; exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

/-- Join a pair of word registers, or extract its two constituents. -/
private def joinEquiv {A B X : Type*} (e : A ⊕ B ≃ I) :
    ((A → X) × (B → X)) ≃ (I → X) where
  toFun u := assemble e u.1 u.2
  invFun w := (fun i ↦ w (e (.inl i)), fun j ↦ w (e (.inr j)))
  left_inv u := by cases u; apply Prod.ext <;> funext i <;> simp [assemble]
  right_inv w := by
    funext i; obtain ⟨i, rfl⟩ := e.surjective i; cases i <;> simp [assemble]

/-- Physical configurations indexed by the decoded output labels and untouched shares. -/
private def configurations (a : I ↪ F) (e : Fin (h + 1) ⊕ Fin h ≃ I) :
    ((F × (Fin h → F)) × (Fin h → F)) ≃ (I → F) :=
  ((decodeLabels a e).symm.prodCongr (Equiv.refl _)).trans (joinEquiv e)

private lemma entry (a : I ↪ F) (e : Fin (h + 1) ⊕ Fin h ≃ I) (s t : F) (y z : Fin h → F) :
    encodingMatrix h a (assemble e ((decodeLabels a e).symm (s, y)) z) t =
      if s = t ∧ y = z then scale F h else 0 := by
  classical
  simp only [encodingMatrix, Matrix.of_apply, support, Equiv.apply_symm_apply, Prod.mk.injEq, scale]

private lemma encoded_entry (a : I ↪ F) (e : Fin (h + 1) ⊕ Fin h ≃ I) (ψ : R × F → ℂ)
    (r : R) (s : F) (y z : Fin h → F) :
    encode h a ψ r (assemble e ((decodeLabels a e).symm (s, y)) z) =
      if y = z then scale F h * ψ (r, s) else 0 := by
  classical
  unfold encode; simp only [entry]; by_cases he : y = z <;> simp [he, ite_mul]

/-- **Isometry of the code.** For any partition into $h+1$ and $h$ positions, the normalized
polynomial encoding matrix $V$ satisfies $V^*V=I$. Inputs on a reference tensor the secret
can therefore be encoded without changing their inner products.

Source: R. Cleve, D. Gottesman and H.-K. Lo, *How to Share a Quantum Secret*, Phys. Rev. Lett.
83 (1999), 648–651, [DOI](https://doi.org/10.1103/PhysRevLett.83.648), read in
[arXiv:quant-ph/9901025v1, Theorem 5, (5), p. 3](https://arxiv.org/pdf/quant-ph/9901025v1#page=3).
This normalized matrix identity over arbitrary finite fields is proved here. -/
theorem encoding_isometry [Fintype I] [DecidableEq I] (a : I ↪ F) (e : Fin (h + 1) ⊕ Fin h ≃ I) :
    (encodingMatrix h a)ᴴ * encodingMatrix h a = 1 := by
  classical
  ext s t
  let f := fun w ↦ conj (encodingMatrix h a w s) * encodingMatrix h a w t
  change (∑ w, f w) = _
  rw [← Equiv.sum_comp (configurations a e) f]
  simp only [Fintype.sum_prod_type]
  change (∑ u : F, ∑ y : Fin h → F, ∑ z : Fin h → F,
    conj (encodingMatrix h a (assemble e ((decodeLabels a e).symm (u, y)) z) s) *
      encodingMatrix h a (assemble e ((decodeLabels a e).symm (u, y)) z) t) = _
  simp only [entry]
  have block (u : F) (y : Fin h → F) :
      (∑ z, conj (if u = s ∧ y = z then scale F h else 0) *
        (if u = t ∧ y = z then scale F h else 0)) =
        if u = s ∧ u = t then scale F h * scale F h else 0 := by
    rw [Finset.sum_eq_single y]
    · by_cases h₁ : u = s <;> by_cases h₂ : u = t <;> simp_all [scale_conj]
    · intro z _ hz; simp [Ne.symm hz]
    · simp
  simp_rw [block]
  by_cases hst : s = t
  · subst t; simp [Finset.sum_const, nsmul_eq_mul]
    simpa using (normalizer (K := F) (h := h))
  · have no (u : F) : ¬(u = s ∧ u = t) := fun h ↦ hst (h.1.symm.trans h.2)
    simp [no, hst]

/-- **The authorized unitary in coordinates.** This permutation matrix is indexed on its input
by the $h+1$ authorized share values, and on its output by one secret and $h$ workspace values.
It neither measures nor acts on the complement.

Source: R. Cleve, D. Gottesman and H.-K. Lo, *How to Share a Quantum Secret*, Phys. Rev. Lett.
83 (1999), 648–651, [DOI](https://doi.org/10.1103/PhysRevLett.83.648), read in
[arXiv:quant-ph/9901025v1, (8)–(11), pp. 3–4](https://arxiv.org/pdf/quant-ph/9901025v1#page=3).
The arbitrary-finite-field decoder matrix is defined here. -/
def decoderMatrix (a : I ↪ F) (e : Fin (h + 1) ⊕ Fin h ≃ I) :
    Matrix (F × (Fin h → F)) (Fin (h + 1) → F) ℂ :=
  .of fun y u ↦ if decodeLabels a e u = y then 1 else 0

/-- **Two-sided unitarity of the decoder.** The authorized-label permutation changes basis
between equally large input and output registers; its conjugate transpose is its inverse.

Source: R. Cleve, D. Gottesman and H.-K. Lo, *How to Share a Quantum Secret*, Phys. Rev. Lett.
83 (1999), 648–651, [DOI](https://doi.org/10.1103/PhysRevLett.83.648), read in
[arXiv:quant-ph/9901025v1, (8)–(11), pp. 3–4](https://arxiv.org/pdf/quant-ph/9901025v1#page=3).
The arbitrary-finite-field matrix identities are proved here. -/
theorem decoder_unitary (a : I ↪ F) (e : Fin (h + 1) ⊕ Fin h ≃ I) :
    (decoderMatrix a e)ᴴ * decoderMatrix a e = 1 ∧
      decoderMatrix a e * (decoderMatrix a e)ᴴ = 1 := by
  classical
  let D := decodeLabels a e
  constructor
  · ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (D i)]
    · simp [D, decoderMatrix, Matrix.one_apply, Matrix.conjTranspose_apply, eq_comm]
    · intro x _ hx
      have hn : decodeLabels a e i ≠ x := Ne.symm hx
      simp [decoderMatrix, Matrix.conjTranspose_apply, hn]
    · simp
  · ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (D.symm i)]
    · simp [D, decoderMatrix, Matrix.one_apply, Matrix.conjTranspose_apply, eq_comm]
    · intro x _ hx; have hn : D x ≠ i := fun h ↦ hx ((D.eq_symm_apply).mpr h)
      simp [decoderMatrix, hn, D] at *
    · simp

/-- **Coherent recovery from any authorized set.** For arbitrary reference–secret amplitudes
$\psi(r,s)$, act with the decoder on the authorized registers only. The result at $(r,s,y,z)$
is $\psi(r,s)\,\delta_{y,z}/\sqrt{q^h}$. Thus even an entangled input is returned intact;
for $h>0$ the workspace and untouched shares are in a fixed maximally entangled state independent
of it, and for $h=0$ both of these registers are trivial.

Source: R. Cleve, D. Gottesman and H.-K. Lo, *How to Share a Quantum Secret*, Phys. Rev. Lett.
83 (1999), 648–651, [DOI](https://doi.org/10.1103/PhysRevLett.83.648), read in
[arXiv:quant-ph/9901025v1, Theorem 5,
(10)–(11), pp. 3–4](https://arxiv.org/pdf/quant-ph/9901025v1#page=4).
The explicit reference-register identity for arbitrary finite fields is proved here. -/
theorem coherent_recovery (a : I ↪ F) (e : Fin (h + 1) ⊕ Fin h ≃ I) (ψ : R × F → ℂ)
    (r : R) (s : F) (y z : Fin h → F) :
    (∑ u, decoderMatrix a e (s, y) u * encode h a ψ r (assemble e u z)) =
      if y = z then (((Real.sqrt (Fintype.card (Fin h → F)))⁻¹ : ℝ) : ℂ) * ψ (r, s) else 0 := by
  classical
  let D := decodeLabels a e
  rw [Finset.sum_eq_single (D.symm (s, y))]
  · simp only [D, decoderMatrix, Matrix.of_apply, Equiv.apply_symm_apply, ite_true, one_mul]
    exact encoded_entry a e ψ r s y z
  · intro u _ hu; have hn : D u ≠ (s, y) := fun h ↦ hu ((D.eq_symm_apply).mpr h)
    change (if D u = (s, y) then (1 : ℂ) else 0) * _ = 0
    rw [ite_eq_right hn, zero_mul]
  · simp

/-! ## D. Marginals of unauthorized coalitions -/

/-- **Encoded joint density matrix.** Apply the polynomial encoding on the secret factor and
the identity on the reference. For physical words $x,y$ the $(r,x;r',y)$ entry is the sum of
$V_{x,s}\rho_{rs,r't}\overline{V_{y,t}}$ over $s,t$. The formula defines a linear map on arbitrary
input matrices, including matrix units. In the threshold setting with $2h+1$ distinct evaluation
points, $V$ is an isometry and this map sends density states to density states.

Source: R. Cleve, D. Gottesman and H.-K. Lo, *How to Share a Quantum Secret*, Phys. Rev. Lett.
83 (1999), 648–651, [DOI](https://doi.org/10.1103/PhysRevLett.83.648), read in
[arXiv:quant-ph/9901025v1, (5), p. 3](https://arxiv.org/pdf/quant-ph/9901025v1#page=3).
The explicit matrix map with a reference is defined here. -/
def encodedDensity (h : ℕ) (a : I ↪ F) (ρ : Matrix (R × F) (R × F) ℂ) :
    Matrix (R × (I → F)) (R × (I → F)) ℂ := .of fun i j ↦
  ∑ s, ∑ t, encodingMatrix h a i.2 s * ρ (i.1, s) (j.1, t) * conj (encodingMatrix h a j.2 t)

/-- **Retained-share marginal.** With the share positions partitioned into $A$ and $B$, trace
out the $A$ shares by summing all their common row and column labels. Keep the reference and
all $B$ labels, including their off-diagonal matrix entries.

Source: R. Cleve, D. Gottesman and H.-K. Lo, *How to Share a Quantum Secret*, Phys. Rev. Lett.
83 (1999), 648–651, [DOI](https://doi.org/10.1103/PhysRevLett.83.648), read in
[arXiv:quant-ph/9901025v1, Theorem 5, (11), p. 4](https://arxiv.org/pdf/quant-ph/9901025v1#page=4).
The explicit retained-share marginal is defined here. -/
def marginal {A B : Type*} [Fintype A] [DecidableEq A] (e : A ⊕ B ≃ I)
    (σ : Matrix (R × (I → F)) (R × (I → F)) ℂ) :
    Matrix (R × (B → F)) (R × (B → F)) ℂ :=
  .of fun i j ↦ ∑ u : A → F, σ (i.1, assemble e u i.2) (j.1, assemble e u j.2)

private lemma rhoEntry (a : I ↪ F) (e : Fin (h + 1) ⊕ Fin h ≃ I)
    (ρ : Matrix (R × F) (R × F) ℂ) (r r' : R) (s : F) (y z z' : Fin h → F) :
    let u := (decodeLabels a e).symm (s, y)
    encodedDensity h a ρ (r, assemble e u z) (r', assemble e u z') =
      if y = z ∧ y = z' then (scale F h * scale F h) * ρ (r, s) (r', s) else 0 := by
  classical
  dsimp only
  simp only [encodedDensity, Matrix.of_apply, entry]
  by_cases h₁ : y = z <;> by_cases h₂ : y = z' <;>
    simp only [h₁, h₂, and_true, and_false, and_self, true_and, ite_false,
      map_zero, mul_zero, zero_mul, Finset.sum_const_zero] <;>
    simp_all [apply_ite conj, ite_mul, mul_ite, scale_conj]; ring

private lemma maxMarginal (a : I ↪ F) (e : Fin (h + 1) ⊕ Fin h ≃ I)
    (ρ : Matrix (R × F) (R × F) ℂ) (r r' : R) (z z' : Fin h → F) :
    marginal e (encodedDensity h a ρ) (r, z) (r', z') =
      if z = z' then (∑ s, ρ (r, s) (r', s)) / Fintype.card (Fin h → F) else 0 := by
  classical
  let f := fun u ↦ encodedDensity h a ρ (r, assemble e u z) (r', assemble e u z')
  change (∑ u, f u) = _
  rw [← Equiv.sum_comp (decodeLabels a e).symm f]
  dsimp only [f]
  simp only [Fintype.sum_prod_type, rhoEntry]
  by_cases he : z = z'
  · subst z'; simp [← Finset.mul_sum, scale_sq, div_eq_mul_inv, mul_comm]
  · have no (u : Fin h → F) : ¬(u = z ∧ u = z') := fun h ↦ he (h.1.symm.trans h.2)
    simp [no, he]

/-- Refine a partition so that the traced positions consist of an authorized block and a
padding block. Reassociate the latter with the original retained positions. -/
private def regroup {A B C D Y : Type*} (e : D ⊕ B ≃ I) (l : A ⊕ C ≃ D) (b : B ⊕ C ≃ Y) :
    A ⊕ Y ≃ I :=
  (Equiv.sumCongr (Equiv.refl A) b.symm).trans <|
    (Equiv.sumCongr (Equiv.refl A) (Equiv.sumComm B C)).trans <|
    (Equiv.sumAssoc A C B).symm.trans <| (Equiv.sumCongr l (Equiv.refl B)).trans e

omit [Field F] [Fintype F] [DecidableEq F] in
private lemma regroup_word {A B C D Y : Type*} (e : D ⊕ B ≃ I) (l : A ⊕ C ≃ D)
    (b : B ⊕ C ≃ Y) (u : A → F) (w : C → F) (z : B → F) :
    assemble e (assemble l u w) z = assemble (regroup e l b) u (assemble b z w) := by
  funext i
  obtain ⟨i, rfl⟩ := e.surjective i
  cases i with
  | inl d =>
    obtain ⟨i, rfl⟩ := l.surjective d; cases i <;> simp [assemble, regroup]
  | inr b' => simp [assemble, regroup]

omit [Field F] [DecidableEq F] in
private lemma trace_stages {A B C D Y : Type*} [Fintype A] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq C] [DecidableEq D]
    (e : D ⊕ B ≃ I) (l : A ⊕ C ≃ D) (b : B ⊕ C ≃ Y)
    (σ : Matrix (R × (I → F)) (R × (I → F)) ℂ) (r r' : R) (z z' : B → F) :
    marginal e σ (r, z) (r', z') = ∑ w : C → F,
      marginal (regroup e l b) σ (r, assemble b z w) (r', assemble b z' w) := by
  classical
  unfold marginal; simp only [Matrix.of_apply]
  let f := fun u ↦ σ (r, assemble e u z) (r', assemble e u z')
  change (∑ u, f u) = _
  rw [← Equiv.sum_comp (joinEquiv (X := F) l) f, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ by
    change σ (r, assemble e (assemble l u w) z) (r', assemble e (assemble l u w) z') = _
    rw [regroup_word e l b u w z, regroup_word e l b u w z']

/-- **Secrecy for every smaller coalition, including an entangled reference.** Let $h=m+j$.
The $2h+1$ share positions may be ordered so that any chosen $m$ positions come last; trace
out all the others. The retained density matrix is exactly $\rho_R\otimes I/q^m$, where
$\rho_R$ is the secret input's reference marginal. Thus the shares have no correlations with
the reference and give no information about any input state. On an input matrix unit between
distinct secret labels even the diagonal entries of this output vanish. Setting $j=0$ gives
secrecy for exactly $h$ shares; $m=0$ retains only the reference.

Source: R. Cleve, D. Gottesman and H.-K. Lo, *How to Share a Quantum Secret*, Phys. Rev. Lett.
83 (1999), 648–651, [DOI](https://doi.org/10.1103/PhysRevLett.83.648), read in
[arXiv:quant-ph/9901025v1, Theorem 5 and
(11), pp. 3–4](https://arxiv.org/pdf/quant-ph/9901025v1#page=4).
They prove threshold secrecy; the explicit reference-marginal formula over any finite field is
proved here. -/
theorem coalition_secrecy {m j : ℕ} (a : I ↪ F)
    (e : Fin ((m + j + 1) + j) ⊕ Fin m ≃ I) (ρ : Matrix (R × F) (R × F) ℂ)
    (r r' : R) (z z' : Fin m → F) :
    marginal e (encodedDensity (m + j) a ρ) (r, z) (r', z') =
      if z = z' then (∑ s, ρ (r, s) (r', s)) / (Fintype.card F : ℂ)^m else 0 := by
  classical
  let l : Fin (m + j + 1) ⊕ Fin j ≃ Fin ((m + j + 1) + j) := finSumFinEquiv
  let b : Fin m ⊕ Fin j ≃ Fin (m + j) := finSumFinEquiv
  rw [trace_stages e l b]; simp_rw [maxMarginal]
  by_cases he : z = z'
  · subst z'; simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have hn : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [pow_add]; field_simp
  · have neq (w : Fin j → F) : assemble b z w ≠ assemble b z' w := by
      intro eq; apply he; funext i; simpa [assemble] using congrFun eq (b (.inl i))
    simp [neq, he]

end PolynomialThreshold
