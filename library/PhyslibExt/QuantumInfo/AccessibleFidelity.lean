/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Ensemble
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Accessible fidelity of pure signal ensembles

The mean fidelity of a measure-and-prepare strategy, its supremum over strategies, a universal
lower bound and its attainment for symmetric informationally complete ensembles.

## i. Overview

A pure signal drawn from a finite ensemble is measured by a finite POVM, and a replacement
density state is prepared from the outcome. The mean fidelity averages the overlap of the
signal with the replacement; the accessible fidelity is its supremum over strategies.

For the lower bound, average over the computational basis and flat vectors with independent
fourth-root phases. The coordinate fourth moments give the two pairings of the identity and the
swap. The basis contribution supplies the missing copy when all four coordinates agree.

For an equiprobable SIC the two-copy moment is supported on the symmetric subspace. Its squared
Hilbert–Schmidt norm, computed from the pairwise overlaps, forces it to be constant on that
subspace.

## ii. Key results

- `PhyslibExt.QuantumInfo.AccessibleFidelity.meanFidelity` : the mean reconstruction fidelity.
- `PhyslibExt.QuantumInfo.AccessibleFidelity.accessibleFidelity` : its supremum.
- `PhyslibExt.QuantumInfo.AccessibleFidelity.universal_lower_bound` : the floor $2/(d+1)$.
- `PhyslibExt.QuantumInfo.AccessibleFidelity.sic_equality` : equality and attainment for SIC
  ensembles.

## iii. Table of contents

- A. Phases and two-copy algebra
- B. A finite measurement in every dimension
- C. Mean and accessible fidelity
- D. Symmetric informationally complete ensembles

## iv. References

- C. A. Fuchs, *On the Quantumness of a Hilbert Space*, arXiv:quant-ph/0404122v1 (2004).
-/

noncomputable section
open Matrix Ensemble
open scoped Kronecker Matrix MatrixOrder ComplexOrder InnerProductSpace
namespace PhyslibExt.QuantumInfo.AccessibleFidelity

/-! ## A. Phases and two-copy algebra -/

private abbrev M (n : Type) := Matrix n n ℂ
private abbrev phases (n : Type) := n → Fin 4
/-- One fourth-root phase. -/
private def root : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
private lemma root_norm (j : Fin 4) : ‖root j‖ = 1 := by fin_cases j <;> simp [root]

variable {n : Type} [Fintype n] [DecidableEq n]
/-- The phase sum only detects the multiset of the two unbarred indices. -/
private lemma fourth (a b c e : n) :
    ∑ z : phases n, root (z a) * root (z b) * star (root (z c)) * star (root (z e)) =
      if (a = c ∧ b = e) ∨ (a = e ∧ b = c) then (Fintype.card (phases n) : ℂ) else 0 := by
  classical
  let g (i : n) (t : Fin 4) := (if i = a then root t else 1) * (if i = b then root t else 1) *
    (if i = c then star (root t) else 1) * (if i = e then star (root t) else 1)
  have factor (z : phases n) : ∏ i, g i (z i) =
      root (z a) * root (z b) * star (root (z c)) * star (root (z e)) := by
    simp only [g, Finset.prod_mul_distrib]; simp
  -- Count how many times each coordinate occurs on each side of the phase product.
  let count (x y i : n) : ℕ := (if i = x then 1 else 0) + (if i = y then 1 else 0)
  have table (p q r s : Bool) : (∑ t : Fin 4,
      (if p then root t else 1) * (if q then root t else 1) *
      (if r then star (root t) else 1) * (if s then star (root t) else 1)) =
      if (if p then 1 else 0 : ℕ) + (if q then 1 else 0) =
        (if r then 1 else 0) + (if s then 1 else 0) then 4 else 0 := by
    cases p <;> cases q <;> cases r <;> cases s <;>
      norm_num [Fin.sum_univ_four, root, RCLike.star_def, Complex.I_sq]
  have localSum (i : n) : ∑ t, g i t = if count a b i = count c e i then 4 else 0 := by
    simpa only [decide_eq_true_eq, g, count] using
      table (decide (i = a)) (decide (i = b)) (decide (i = c)) (decide (i = e))
  have balanced : (∀ i, count a b i = count c e i) ↔ (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
    constructor
    · intro h
      by_cases ac : a = c
      · left; refine ⟨ac, ?_⟩; subst c; have t := h b; by_contra be; simp [count, be] at t
      by_cases ae : a = e
      · right; refine ⟨ae, ?_⟩; subst e
        have t := h b; by_contra bc; simp [count, bc, add_comm] at t
      have t := h a; simp [count, ac, ae] at t
    · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩) i <;> simp [count, add_comm]
  simp_rw [← factor]; rw [← Fintype.prod_sum]; simp_rw [localSum]
  by_cases ok : (a = c ∧ b = e) ∨ (a = e ∧ b = c)
  · simp [ok, balanced.mpr ok, phases]
  · have h := mt balanced.mp ok; push Not at h; obtain ⟨i, ne⟩ := h
    simp only [ok, ↓reduceIte]; apply Finset.prod_eq_zero (Finset.mem_univ i); simp [ne]

/-- Projector of a normalized signal. -/
private abbrev P (v : Ket n) := (MState.pure v).m
/-- The permutation of the two tensor factors. -/
private def flip (n : Type) [DecidableEq n] : M (n × n) :=
  of fun a b ↦ if a.swap = b then 1 else 0
/-- Twice the symmetric-subspace projector. -/
private abbrev J (n : Type) [DecidableEq n] : M (n × n) := 1 + flip n
/-- Weighted, not necessarily normalized, two-copy moment. -/
private def moment {k : Type} [Fintype k] (w : k → ℝ) (v : k → Ket n) : M (n × n) :=
  ∑ i, (w i : ℂ) • (P (v i) ⊗ₖ P (v i))
private lemma flip_mul (A : M (n × n)) (x y : n × n) : (flip n * A) x y = A x.swap y := by
  simp [Matrix.mul_apply, flip, ite_mul]
omit [Fintype n] in
private lemma flip_H : (flip n).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, e⟩; simp [flip, conjTranspose_apply, Prod.ext_iff, and_comm, eq_comm]
omit [Fintype n] in
private lemma J_H : (J n).IsHermitian := Matrix.isHermitian_one.add flip_H
private lemma J_sq : J n * J n = (2 : ℂ) • J n := by
  have f : flip n * flip n = 1 := by ext x y; rw [flip_mul]; simp [flip, Matrix.one_apply]
  change (1 + flip n) * (1 + flip n) = _
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, f]
  ext i j; simp [J, Matrix.add_apply, Matrix.smul_apply]; ring
private lemma J_trace : (J n).trace = (Fintype.card n : ℂ) * ((Fintype.card n : ℂ) + 1) := by
  have tr : (flip n).trace = Fintype.card n := by
    change (∑ x : n × n, flip n x x) = _; rw [Fintype.sum_prod_type]
    simp only [flip, of_apply, Prod.swap_prod_mk, Prod.mk.injEq]; simp [eq_comm]
  rw [J, trace_add, trace_one, tr, Fintype.card_prod]; push_cast; ring
private lemma contract (A B : M n) :
    (J n * (A ⊗ₖ B)).trace = A.trace * B.trace + (A * B).trace := by
  rw [J, Matrix.add_mul, Matrix.one_mul, trace_add, trace_kronecker]
  congr 1; simp only [Matrix.trace, Matrix.diag_apply, flip_mul, Fintype.sum_prod_type,
    Prod.swap_prod_mk, kroneckerMap_apply]
  change (∑ i, ∑ j, A j i * B i j) = ∑ i, ∑ j, A i j * B j i
  exact Finset.sum_comm
private lemma fix_P (v : Ket n) : J n * (P v ⊗ₖ P v) = (2 : ℂ) • (P v ⊗ₖ P v) := by
  rw [J, Matrix.add_mul, Matrix.one_mul]; ext ⟨a, b⟩ ⟨c, e⟩
  simp [flip_mul, kroneckerMap_apply, P, MState.pure_apply]; ring
private lemma pure_sq (v : Ket n) : P v * P v = P v := by
  change vecMulVec v.vec (star v.vec) * vecMulVec v.vec (star v.vec) = _
  have tr := (MState.pure v).tr'; change (vecMulVec v.vec (star v.vec)).trace = 1 at tr
  rw [trace_vecMulVec, dotProduct_comm] at tr; rw [vecMulVec_mul_vecMulVec, tr, one_smul]; rfl

omit [DecidableEq n] in
/-- Probability and fidelity enter symmetrically through trace pairings against the signal. -/
private lemma pair_trace (A B : HermitianMat n ℂ) :
    ((inner ℝ A B : ℝ) : ℂ) = (A.mat * B.mat).trace :=
  HermitianMat.inner_eq_trace_rc A B
private lemma contraction {k : Type} [Fintype k] (w : k → ℝ) (v : k → Ket n)
    (A B : HermitianMat n ℂ) :
    ((∑ i, w i * inner ℝ A (MState.pure (v i)).M * inner ℝ B (MState.pure (v i)).M : ℝ) : ℂ)=
      (moment w v * (A.mat ⊗ₖ B.mat)).trace := by
  rw [moment, Matrix.sum_mul, trace_sum, Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro i _
  push_cast
  rw [pair_trace, pair_trace, Matrix.smul_mul, ← mul_kronecker_mul, trace_smul,
    trace_kronecker]
  simp only [smul_eq_mul]; rw [trace_mul_comm A.mat, trace_mul_comm B.mat]
  change _ = (w i : ℂ) * (((MState.pure (v i)).M.mat * A.mat).trace *
    ((MState.pure (v i)).M.mat * B.mat).trace); ring

/-! ## B. A finite measurement in every dimension -/

variable [Nonempty n]
/-- A flat, independently phased unit ket. -/
private def flat (z : phases n) : Ket n where
  vec i := root (z i) / (Real.sqrt (Fintype.card n) : ℂ)
  normalized' := by
    have hn : (Fintype.card n : ℝ) ≠ 0 := by positivity
    simp [root_norm, Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt, hn]
private lemma flat_entry (z : phases n) (a b : n) :
    P (flat z) a b = (Fintype.card n : ℂ)⁻¹ * (root (z a) * star (root (z b))) := by
  change (_ / _) * ((starRingEnd ℂ) (_ / _)) = _; rw [map_div₀, Complex.conj_ofReal]
  have h := congrArg Complex.ofReal
    (Real.mul_self_sqrt (show (0 : ℝ) ≤ Fintype.card n by positivity))
  push_cast at h
  rw [div_mul_div_comm, h]; simp only [RCLike.star_def, div_eq_mul_inv]; ring
/-- The coordinate and flat parts of the finite measurement. -/
private abbrev rays : n ⊕ phases n → Ket n := Sum.elim Ket.basis flat
/-- Multipliers of the normalized ray projectors as POVM effects. -/
private def gain : n ⊕ phases n → ℝ := Sum.elim (fun _ ↦ ((Fintype.card n : ℝ) + 1)⁻¹)
  (fun _ ↦ (Fintype.card n : ℝ) ^ 2 / (((Fintype.card n : ℝ) + 1) * Fintype.card (phases n)))
private lemma gain_nn (i : n ⊕ phases n) : 0 ≤ gain i := by cases i <;> dsimp [gain] <;> positivity
private lemma design_moment :
    moment (gain (n := n)) rays = (((Fintype.card n : ℂ) + 1)⁻¹) • J n := by
  classical
  let D : ℂ := Fintype.card n; let N : ℂ := Fintype.card (phases n)
  have dn : D ≠ 0 := by dsimp [D]; positivity
  have nn : N ≠ 0 := by dsimp [N]; positivity
  have dp : D + 1 ≠ 0 := by dsimp [D]; positivity
  ext ⟨a, b⟩ ⟨c, e⟩
  rw [moment, Fintype.sum_sum_type, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  let B (i : n) := P (Ket.basis i)
  have basis : (∑ i, B i a c * B i b e) = if a = c ∧ b = e ∧ a = b then (1 : ℂ) else 0 := by
    rw [Finset.sum_eq_single a _ (by simp)]; swap
    · intro i _ ne; simp [B, P, MState.pure_apply, Ket.basis, Ket.apply, ne]
    by_cases ab : a = b <;> by_cases ac : a = c <;> by_cases be : b = e <;>
      simp_all [B, P, MState.pure_apply, Ket.basis, Ket.apply]
  have beq :
      (∑ i : n, ((gain (Sum.inl i) : ℂ) • (P (rays (Sum.inl i)) ⊗ₖ P (rays (Sum.inl i))))
        (a, b) (c, e)) =
      (D + 1)⁻¹ * (if a = c ∧ b = e ∧ a = b then 1 else 0) := by
    rw [← basis, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    simp [gain, rays, B, D, kroneckerMap_apply]
  have phase :
      (∑ z : phases n, ((gain (Sum.inr z) : ℂ) • (P (rays (Sum.inr z)) ⊗ₖ
        P (rays (Sum.inr z)))) (a, b) (c, e)) =
      (D + 1)⁻¹ * (if (a = c ∧ b = e) ∨ (a = e ∧ b = c) then 1 else 0) := by
    calc _ = ((D + 1) * N)⁻¹ *
        ∑ z : phases n, root (z a) * root (z b) * star (root (z c)) * star (root (z e)) := by
             rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _
             simp only [rays, Sum.elim_inr, Matrix.smul_apply, smul_eq_mul,
               kroneckerMap_apply, flat_entry, gain]
             push_cast
             change D ^ 2 / ((D + 1) * N) *
               (D⁻¹ * (root (z a) * star (root (z c))) *
                (D⁻¹ * (root (z b) * star (root (z e))))) = _
             field_simp
         _ = _ := by
           rw [fourth]; change ((D + 1) * N)⁻¹ * (if _ then N else 0) = _
           split_ifs <;> field_simp [dp, nn]; simp
  rw [beq, phase]
  simp only [J, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, flip, of_apply,
    Prod.swap_prod_mk, Prod.mk.injEq, smul_eq_mul]
  change (D + 1)⁻¹ * _ + (D + 1)⁻¹ * _ = (D + 1)⁻¹ * _
  rw [← mul_add]; congr 1; split_ifs <;> grind

private lemma complete : ∑ i, gain i • (MState.pure (rays (n := n) i)).M = 1 := by
  apply HermitianMat.ext; rw [HermitianMat.mat_finset_sum]; ext a c
  have h := congrArg (fun T : M (n × n) ↦ ∑ b, T (a, b) (c, b)) (design_moment (n := n))
  have left : (∑ b, moment gain rays (a, b) (c, b)) =
      ∑ i, (gain i : ℂ) * P (rays i) a c := by
    simp only [moment, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    simp only [← mul_assoc, ← Finset.mul_sum]; change _ * (P (rays i)).trace = _
    rw [(MState.pure (rays i)).tr', mul_one]
  rw [left] at h
  have right : (∑ b : n, ((((Fintype.card n : ℂ) + 1)⁻¹) • J n) (a, b) (c, b)) = (1 : M n) a c := by
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, J, Matrix.add_apply,
      Finset.sum_add_distrib]
    have flip_sum : (∑ b : n, flip n (a, b) (c, b)) = (1 : M n) a c := by
      rw [Finset.sum_eq_single a _ (by simp)]
      · simp [flip, Matrix.one_apply]
      · intro b _ h; simp [flip, Prod.mk.injEq, Ne.symm h]
    rw [flip_sum]; by_cases ac : a = c
    · subst c; simp [show (Fintype.card n : ℂ) + 1 ≠ 0 by positivity]
    · simp [ac]
  rw [right] at h
  simp only [Matrix.sum_apply, HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]
  exact h

/-- Coordinate and phase effects, each proportional to its replacement projector. -/
private def design : POVM (n ⊕ phases n) n :=
  ⟨fun i ↦ gain i • (MState.pure (rays i)).M,
    fun i ↦ smul_nonneg (gain_nn i) (MState.pure (rays i)).nonneg, complete⟩

/-! ## C. Mean and accessible fidelity -/

variable {ι k : Type} [Fintype ι] [Fintype k]
/-- **Mean reconstruction fidelity.** For each pure signal, average its overlap with the
replacement density state over the probabilities of the measurement outcomes, then average
over the signal prior. Mixed replacements are allowed.

Source: C. A. Fuchs, *On the Quantumness of a Hilbert Space* (2004),
[arXiv:quant-ph/0404122v1, (1), p. 2](https://arxiv.org/pdf/quant-ph/0404122v1#page=2),
attributing the definition to C. A. Fuchs and M. Sasaki, Quant. Info. Comp. 3, 377
(2003) (not read; unverified). -/
@[expose] public def meanFidelity (e : PEnsemble n ι) (E : POVM k n) (σ : k → MState n) : ℝ :=
  ∑ i, (e.distr i : ℝ) * ∑ j, inner ℝ (E.mats j) (MState.pure (e.states i)).M *
    inner ℝ (σ j).M (MState.pure (e.states i)).M

/-- **Accessible fidelity.** The supremum of mean reconstruction fidelities over finite
measurements and outcome-dependent replacement states.

Source: C. A. Fuchs, *On the Quantumness of a Hilbert Space* (2004),
[arXiv:quant-ph/0404122v1, (1), p. 2](https://arxiv.org/pdf/quant-ph/0404122v1#page=2) and
[(5), p. 3](https://arxiv.org/pdf/quant-ph/0404122v1#page=3),
attributing the definition to C. A. Fuchs and M. Sasaki, Quant. Info. Comp. 3, 377
(2003) (not read; unverified). -/
@[expose] public def accessibleFidelity (e : PEnsemble n ι) : ℝ :=
  sSup {t | ∃ (k : Type) (_ : Fintype k) (E : POVM k n) (σ : k → MState n),
    t = meanFidelity e E σ}

omit [Nonempty n] in
private lemma score_le_one (e : PEnsemble n ι) (E : POVM k n) (σ : k → MState n) :
    meanFidelity e E σ ≤ 1 := by
  classical
  have cmp (i) : ∑ j, inner ℝ (E.mats j) (MState.pure (e.states i)).M *
      inner ℝ (σ j).M (MState.pure (e.states i)).M ≤ 1 := by
    let ρ := MState.pure (e.states i)
    have s (j) : inner ℝ (σ j).M ρ.M ≤ 1 := by
      simpa using HermitianMat.inner_mono' ρ.nonneg (σ j).le_one
    calc _ ≤ ∑ j, inner ℝ (E.mats j) ρ.M := Finset.sum_le_sum fun j _ ↦
           mul_le_of_le_one_right (HermitianMat.inner_ge_zero (E.nonneg j) ρ.nonneg) (s j)
         _ = 1 := (E.measure ρ).normalized
  calc _ ≤ ∑ i, (e.distr i : ℝ) := Finset.sum_le_sum fun i _ ↦
         mul_le_of_le_one_right (e.distr i).2.1 (cmp i)
       _ = 1 := e.distr.normalized
private lemma design_score (e : PEnsemble n ι) :
    meanFidelity e design (fun i ↦ MState.pure (rays i)) = 2 / ((Fintype.card n : ℝ) + 1) := by
  have solo (v : Ket n) : (∑ j, inner ℝ (design.mats j) (MState.pure v).M *
      inner ℝ (MState.pure (rays j)).M (MState.pure v).M) = 2 / ((Fintype.card n : ℝ) + 1) := by
    have h := contraction gain rays (MState.pure v).M (MState.pure v).M
    rw [design_moment, Matrix.smul_mul, Matrix.trace_smul, contract] at h
    change _ = ((Fintype.card n : ℂ) + 1)⁻¹ * ((P v).trace * (P v).trace + (P v * P v).trace) at h
    rw [pure_sq, (MState.pure v).tr'] at h
    simp only [design, HermitianMat.inner_smul_left]
    simp_rw [HermitianMat.inner_comm (MState.pure (rays _)).M (MState.pure v).M]
    apply Complex.ofReal_injective
    exact h.trans (by push_cast; ring)
  rw [meanFidelity]; simp_rw [solo]; rw [← Finset.sum_mul, e.distr.normalized, one_mul]

/-- **Universal accessible-fidelity bound.** For every finite ensemble of pure states in
positive dimension $d$, the accessible fidelity is at least $2/(d+1)$.

Source: C. A. Fuchs, *On the Quantumness of a Hilbert Space* (2004),
[arXiv:quant-ph/0404122v1, Thm. 1 (9), p. 3](https://arxiv.org/pdf/quant-ph/0404122v1#page=3). -/
public theorem universal_lower_bound (e : PEnsemble n ι) :
    2 / ((Fintype.card n : ℝ) + 1) ≤ accessibleFidelity e := by
  apply le_csSup
  · refine ⟨1, ?_⟩; rintro t ⟨k, _, E, σ, rfl⟩; exact score_le_one e E σ
  · exact ⟨_, inferInstance, design, fun i ↦ MState.pure (rays i), (design_score e).symm⟩

/-! ## D. Symmetric informationally complete ensembles -/

omit [Nonempty n] in
/-- Multiply two rank-one projectors and take the trace. -/
private lemma overlap_trace (u v : Ket n) :
    (P u * P v).trace = ((‖∑ a, star (u a) * v a‖ ^ 2 : ℝ) : ℂ) := by
  change (vecMulVec u.vec (star u.vec) * vecMulVec v.vec (star v.vec)).trace = _
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_smul, trace_vecMulVec]
  let z := ∑ a, star (u a) * v a
  have h : u.vec ⬝ᵥ star v.vec = star z := by
    simp only [z, dotProduct, star_sum, star_mul', star_star, Pi.star_apply, Ket.apply]
  change z * (u.vec ⬝ᵥ star v.vec) = _
  rw [h]; exact (Complex.mul_conj z).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq z))

private lemma sic_moment (e : PEnsemble n ι)
    (hw : ∀ i, (e.distr i : ℝ) = 1 / (Fintype.card n : ℝ) ^ 2)
    (hs : ∀ i j, i ≠ j → ‖∑ a, star (e.states i a) * e.states j a‖ ^ 2 =
      1 / ((Fintype.card n : ℝ) + 1)) :
    moment (fun i ↦ (e.distr i : ℝ)) e.states =
      ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) + 1))⁻¹ • J n := by
  classical
  let D : ℂ := Fintype.card n; let c := (D * (D + 1))⁻¹
  let p (i : ι) : ℂ := (e.distr i : ℝ); let A (i : ι) := P (e.states i)
  let T := moment (fun i ↦ (e.distr i : ℝ)) e.states
  have dn : D ≠ 0 := by dsimp [D]; positivity
  have dp : D + 1 ≠ 0 := by dsimp [D]; positivity
  have sm : ∑ i, p i = 1 := by dsimp only [p]; rw [← Complex.ofReal_sum, e.distr.normalized]; rfl
  have weight i : p i = 1 / D ^ 2 := by dsimp [p, D]; rw [hw]; push_cast; rfl
  have one i : (A i).trace = 1 := (MState.pure (e.states i)).tr'
  have wr (i) : star (p i) = p i := Complex.conj_ofReal _
  have ht : Tᴴ = T := by
    change (∑ i, p i • (A i ⊗ₖ A i))ᴴ = _
    simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_kronecker, wr,
      show ∀ i, (A i)ᴴ = A i from fun i ↦ (MState.pure (e.states i)).Hermitian.eq]; rfl
  have tr : T.trace = 1 := by
    change (∑ i, p i • (A i ⊗ₖ A i)).trace = _
    simp only [trace_sum, trace_smul, trace_kronecker, one, mul_one, smul_eq_mul, sm]
  have jt : J n * T = (2 : ℂ) • T := by
    change J n * (∑ i, p i • (A i ⊗ₖ A i)) = _
    rw [Matrix.mul_sum]; change _ = (2 : ℂ) • ∑ i, p i • (A i ⊗ₖ A i)
    rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro i _
    rw [Matrix.mul_smul, fix_P, smul_comm]
  let f := (D + 1)⁻¹ ^ 2
  have entry (i j) : ((A i * A j).trace) ^ 2 = f + (if j = i then 1 - f else 0) := by
    by_cases z : j = i
    · subst j; rw [show A i * A i = A i from pure_sq _, one]; simp
    · rw [overlap_trace, hs i j (Ne.symm z)]; simp [f, D, z, one_div]
  -- The diagonal term has overlap one; every other term has the same SIC overlap.
  have row (i) : ∑ j, p j * ((A i * A j).trace) ^ 2 = 2 * c := by
    simp_rw [entry, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sm, one_mul]
    rw [Finset.sum_eq_single i]; · simp [weight, f, c]; field_simp [dn, dp]; ring
    · intro j _ ne; simp [ne]
    · simp
  have tt : (T * T).trace = 2 * c := by
    have pair (i j : ι) : ((p i • (A i ⊗ₖ A i)) * (p j • (A j ⊗ₖ A j))).trace =
        p i * (p j * ((A i * A j).trace) ^ 2) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul, trace_smul, trace_smul,
        trace_kronecker]; simp only [smul_eq_mul, sq]
    change ((∑ i, p i • (A i ⊗ₖ A i)) * (∑ j, p j • (A j ⊗ₖ A j))).trace = _
    rw [Matrix.sum_mul, trace_sum]; simp only [Matrix.mul_sum, trace_sum, pair]
    simp_rw [← Finset.mul_sum, row]; rw [← Finset.sum_mul, sm, one_mul]
  have tjt : (J n * T).trace = 2 := by rw [jt, trace_smul, tr, smul_eq_mul, mul_one]
  have ttj : (T * J n).trace = 2 := (trace_mul_comm ..).trans tjt
  have jj : (J n * J n).trace = 2 * (D * (D + 1)) := by rw [J_sq, trace_smul, J_trace]; rfl
  have cr : star c = c := by simp [c, D]
  -- Vanishing squared Hilbert–Schmidt distance identifies the entire moment matrix.
  apply sub_eq_zero.mp; apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  change ((T - c • J n)ᴴ * (T - c • J n)).trace = 0
  rw [conjTranspose_sub, conjTranspose_smul, ht, cr, J_H.eq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, trace_sub,
    trace_smul, smul_eq_mul, tt, tjt, ttj, jj]; dsimp only [c]; field_simp [dn, dp]; ring

omit [Nonempty n] in
/-- Contract the SIC moment with each effect and its replacement state. -/
private lemma sic_score (e : PEnsemble n ι) (E : POVM k n) (σ : k → MState n)
    (h : moment (fun i ↦ (e.distr i : ℝ)) e.states =
      ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) + 1))⁻¹ • J n) :
    meanFidelity e E σ = (∑ j, ((E.mats j).trace + inner ℝ (E.mats j) (σ j).M)) /
      ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) + 1)) := by
  rw [meanFidelity]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl; intro j _
  simp_rw [← mul_assoc]; apply Complex.ofReal_injective
  rw [contraction, h, Matrix.smul_mul, trace_smul, contract]
  change _ • ((E.mats j).mat.trace * (σ j).m.trace + ((E.mats j).mat * (σ j).m).trace) = _
  rw [(σ j).tr', mul_one, smul_eq_mul]; push_cast; rw [pair_trace]
  have tr : ((E.mats j).trace : ℂ) = (E.mats j).mat.trace := (E.mats j).H.re_trace_eq_trace
  rw [tr, MState.mat_M]; ring
omit [Nonempty n] in
private lemma total_trace (E : POVM k n) : ∑ j, (E.mats j).trace = (Fintype.card n : ℝ) := by
  have h := congrArg HermitianMat.trace E.normalized
  simpa [HermitianMat.trace_eq_re_trace, HermitianMat.mat_finset_sum, trace_sum, Complex.re_sum]
    using h

/-- **Accessible fidelity of a SIC ensemble.** In dimension $d$, let $d^2$ unit rays have
pairwise squared overlaps $1/(d+1)$ and equal priors. The accessible fidelity is exactly
$2/(d+1)$. For any POVM whose effects are multiples of pure projectors, replacing the state
by the corresponding projector attains that value. This asserts no existence of a SIC.

Source: C. A. Fuchs, *On the Quantumness of a Hilbert Space* (2004),
[arXiv:quant-ph/0404122v1, Thm. 2 (20), p. 5](https://arxiv.org/pdf/quant-ph/0404122v1#page=5),
[Thm. 3 (33), p. 6](https://arxiv.org/pdf/quant-ph/0404122v1#page=6), and
[Thm. 4 and (38)–(41), p. 7](https://arxiv.org/pdf/quant-ph/0404122v1#page=7). -/
public theorem sic_equality (e : PEnsemble n (Fin (Fintype.card n ^ 2)))
    (hw : ∀ i, (e.distr i : ℝ) = 1 / (Fintype.card n : ℝ) ^ 2)
    (hs : ∀ i j, i ≠ j → ‖∑ a, star (e.states i a) * e.states j a‖ ^ 2 =
      1 / ((Fintype.card n : ℝ) + 1)) :
    accessibleFidelity e = 2 / ((Fintype.card n : ℝ) + 1) ∧
      ∀ (k : Type) [Fintype k] (E : POVM k n) (v : k → Ket n) (g : k → ℝ),
        (∀ j, E.mats j = g j • (MState.pure (v j)).M) →
          meanFidelity e E (fun j ↦ MState.pure (v j)) = 2 / ((Fintype.card n : ℝ) + 1) := by
  let D : ℝ := Fintype.card n; have dp : 0 < D := by dsimp [D]; positivity
  have mom := sic_moment e hw hs
  have norm : (D + D) / (D * (D + 1)) = 2 / (D + 1) := by field_simp [dp.ne']; ring
  constructor
  · refine le_antisymm ?_ (universal_lower_bound e); apply csSup_le
    · exact ⟨_, _, inferInstance, design, fun i ↦ MState.pure (rays i), rfl⟩
    · rintro _ ⟨k, _, E, σ, rfl⟩; rw [sic_score e E σ mom]
      change _ / (D * (D + 1)) ≤ 2 / (D + 1); rw [← norm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [Finset.sum_add_distrib, total_trace]; apply add_le_add le_rfl
      calc _ ≤ ∑ j, (E.mats j).trace := Finset.sum_le_sum fun j _ ↦ by
                 simpa using HermitianMat.inner_mono (E.nonneg j) (σ j).le_one
           _ = D := total_trace E
  · intro k _ E v g hE; rw [sic_score e E _ mom]
    have hit (j) : inner ℝ (E.mats j) (MState.pure (v j)).M = (E.mats j).trace := by
      rw [hE, HermitianMat.inner_smul_left, HermitianMat.trace_smul, (MState.pure (v j)).tr]
      have h := pair_trace (MState.pure (v j)).M (MState.pure (v j)).M
      change _ = (P (v j) * P (v j)).trace at h; rw [pure_sq, (MState.pure (v j)).tr'] at h
      rw [show inner ℝ (MState.pure (v j)).M (MState.pure (v j)).M = 1 by exact_mod_cast h]
    simp_rw [hit, Finset.sum_add_distrib, total_trace]; exact norm

end PhyslibExt.QuantumInfo.AccessibleFidelity
