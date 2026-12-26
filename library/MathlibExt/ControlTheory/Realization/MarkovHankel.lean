/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.DiscreteReachabilityMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Markov sequences and finite block Hankel matrices -/

open Matrix MathlibExt.Analysis.Control

@[expose] public section

namespace ControlTheory.MarkovRealization

/-- A finite-dimensional, strictly causal realization triple. A zero-dimensional
state space is allowed.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, §6.5, p. 284. -/
structure Triple (K : Type*) (n m p : ℕ) where
  A : Matrix (Fin n) (Fin n) K
  B : Matrix (Fin n) (Fin m) K
  C : Matrix (Fin p) (Fin n) K

variable {K : Type*} [Field K] {n k m p : ℕ}

/-- The Markov sequence `C A^j B`, indexed by `j = 0,1,…` (the book's parameter `j+1`).

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, §6.5, p. 284. -/
def Triple.markov (T : Triple K n m p) (j : ℕ) : Matrix (Fin p) (Fin m) K := T.C * T.A ^ j * T.B

/-- A zero-dimensional triple has zero Markov parameters at every index.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, §6.5, p. 284 (Markov factorization).

At state dimension zero the product is an empty sum. -/
theorem Triple.markov_zero_state (T : Triple K 0 m p) : T.markov = 0 := by
  funext j
  ext a b
  simp [Triple.markov, Matrix.mul_apply]

/-- A triple realizes a sequence if all Markov parameters agree, not just a finite prefix.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, §6.5, p. 284. -/
def Triple.Realizes (T : Triple K n m p) (S : ℕ → Matrix (Fin p) (Fin m) K) : Prop := T.markov = S

/-- The observation blocks `C, CA, …`, defined by transposing finite reachability of the dual.
The transpose suffices over both real and complex scalars.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, §6.2, Eq. (6.6) and duality remarks, pp. 271–272. -/
def Triple.observability (T : Triple K n m p) (s : ℕ) : Matrix (Fin s × Fin p) (Fin n) K :=
  (reachabilityMatrix T.Aᵀ T.Cᵀ s)ᵀ

/-- Row `(j,o)` of the observation matrix is row `o` of `C A^j`.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Eq. (6.6), p. 271. -/
theorem Triple.observability_apply (T : Triple K n m p) (s : ℕ) (j : Fin s × Fin p) (x : Fin n) :
    T.observability s j x = (T.C * T.A ^ (j.1 : ℕ)) j.2 x := by
  change ((T.Aᵀ ^ (j.1 : ℕ) * T.Cᵀ)ᵀ) j.2 x = _
  rw [transpose_mul, transpose_transpose, ← transpose_pow, transpose_transpose]

/-- A triple is canonical if the reachability and observation matrices at the state
dimension have full state rank.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Definition 6.5.3, p. 284. -/
def Triple.Canonical (T : Triple K n m p) : Prop :=
  (reachabilityMatrix T.A T.B n).rank = n ∧ (T.observability n).rank = n

/-- The block Hankel matrix has zero-based `(i,j)` block `S (i+j)`. At zero row or
column horizon the corresponding index type is empty.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Eq. (6.18), p. 285. -/
def hankel (S : ℕ → Matrix (Fin p) (Fin m) K) (s t : ℕ) :
    Matrix (Fin s × Fin p) (Fin t × Fin m) K := Matrix.of fun i j => S (i.1 + j.1) i.2 j.2

/-- A Hankel matrix with either horizon zero has rank zero.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Eq. (6.18), p. 285.

The empty horizons extend the block definition with no extra cases. -/
theorem hankel_rank_empty (S : ℕ → Matrix (Fin p) (Fin m) K) (s t : ℕ) :
    (hankel S 0 t).rank = 0 ∧ (hankel S s 0).rank = 0 := by
  constructor
  · simpa using Matrix.rank_le_card_height (hankel S 0 t)
  · have h := Matrix.rank_le_card_height (hankel S s 0)ᵀ
    rw [Matrix.rank_transpose] at h
    simpa using h

/-- Every triple factors its finite Markov Hankel matrices as observation times reachability.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Lemma 6.5.5, p. 285. -/
theorem Triple.hankel_factor (T : Triple K n m p) (s t : ℕ) :
    T.observability s * reachabilityMatrix T.A T.B t = hankel T.markov s t := by
  ext i j
  simp only [Matrix.mul_apply, T.observability_apply, reachabilityMatrix, Matrix.of_apply]
  change ((T.C * T.A ^ (i.1 : ℕ)) * (T.A ^ (j.1 : ℕ) * T.B)) i.2 j.2 =
    T.markov ((i.1 : ℕ) + (j.1 : ℕ)) i.2 j.2
  rw [← Matrix.mul_assoc, Matrix.mul_assoc T.C, ← pow_add, Triple.markov]

/-- A factorization at every finite horizon characterizes realization of the sequence.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Lemma 6.5.5, p. 285. -/
theorem Triple.realizes_iff_hankel (T : Triple K n m p) (S : ℕ → Matrix (Fin p) (Fin m) K) :
    T.Realizes S ↔ ∀ s t, T.observability s * reachabilityMatrix T.A T.B t = hankel S s t := by
  constructor
  · intro h s t
    unfold Triple.Realizes at h
    rw [T.hankel_factor, h]
  · intro h
    funext j
    ext a b
    have hh := (T.hankel_factor 1 (j + 1)).symm.trans (h 1 (j + 1))
    simpa [hankel] using congrFun (congrFun hh ((0 : Fin 1), a)) ((⟨j, by omega⟩ : Fin (j + 1)), b)

/-- Inserting `A` between observation and reachability shifts the Hankel blocks by one.
This is the `(s+1,t)` Hankel matrix with the first block row removed.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Eq. (6.20), p. 285. -/
theorem Triple.hankel_shift (T : Triple K n m p) (s t : ℕ) :
    T.observability s * T.A * reachabilityMatrix T.A T.B t =
      Matrix.of (fun i j => hankel T.markov (s + 1) t (i.1.succ, i.2) j) := by
  have hrow (i : Fin s × Fin p) (x : Fin n) :
      (T.observability s * T.A) i x = (T.C * T.A ^ ((i.1 : ℕ) + 1)) i.2 x := by
    rw [Matrix.mul_apply]
    simp_rw [T.observability_apply]
    change ((T.C * T.A ^ (i.1 : ℕ)) * T.A) i.2 x = _
    rw [pow_succ, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.mul_apply, hrow, reachabilityMatrix, Matrix.of_apply]
  change ((T.C * T.A ^ ((i.1 : ℕ) + 1)) * (T.A ^ (j.1 : ℕ) * T.B)) i.2 j.2 =
    T.markov (((i.1 : ℕ) + 1) + (j.1 : ℕ)) i.2 j.2
  rw [← Matrix.mul_assoc, Matrix.mul_assoc T.C, ← pow_add, Triple.markov]

/-- Realizations of the same dimension and sequence agree on `OR`, `OAR`, `OB`, and `CR`
at the state horizon.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Eqs. (6.19)–(6.20) and proof of Theorem 27, p. 287. -/
theorem Triple.equal_hankel_blocks {T U : Triple K n m p} (h : T.markov = U.markov) :
    T.observability n * reachabilityMatrix T.A T.B n =
      U.observability n * reachabilityMatrix U.A U.B n ∧
    T.observability n * T.A * reachabilityMatrix T.A T.B n =
      U.observability n * U.A * reachabilityMatrix U.A U.B n ∧
    T.observability n * T.B = U.observability n * U.B ∧
    T.C * reachabilityMatrix T.A T.B n = U.C * reachabilityMatrix U.A U.B n := by
  refine ⟨by rw [T.hankel_factor, U.hankel_factor, h],
    by rw [T.hankel_shift, U.hankel_shift, h], ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Triple.observability_apply]
    change T.markov (i.1 : ℕ) i.2 j = U.markov (i.1 : ℕ) i.2 j
    rw [h]
  · ext i j
    simp only [Matrix.mul_apply, reachabilityMatrix, Matrix.of_apply]
    change (T.C * (T.A ^ (j.1 : ℕ) * T.B)) i j.2 =
      (U.C * (U.A ^ (j.1 : ℕ) * U.B)) i j.2
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    change T.markov (j.1 : ℕ) i j.2 = U.markov (j.1 : ℕ) i j.2
    rw [h]

/-- The rank of any finite Hankel matrix of a realized sequence is at most the state dimension.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Corollary 6.5.6, p. 285. -/
theorem Triple.hankel_rank_le (T : Triple K n m p) (s t : ℕ) : (hankel T.markov s t).rank ≤ n := by
  rw [← T.hankel_factor]
  calc
    _ ≤ (reachabilityMatrix T.A T.B t).rank := Matrix.rank_mul_le_right _ _
    _ ≤ n := by
      simpa only [Fintype.card_fin] using Matrix.rank_le_card_height (reachabilityMatrix T.A T.B t)

/-- At a horizon at least the state dimension, the reachability column space is unchanged.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, §3.2, equation (3.2), p. 88. -/
theorem reachability_span_stable (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (s : ℕ) (hs : n ≤ s) :
    Submodule.span K (Set.range (reachabilityMatrix A B s).col) =
      Submodule.span K (Set.range (reachabilityMatrix A B n).col) := by
  obtain ⟨_, _, _, _, _, _, h, _, _⟩ := discrete_reachability_and_null_controllability_of_field A B
  exact h s hs

/-- Canonical triples attain Hankel rank equal to the state dimension, for both horizons
at least that dimension, including the zero-dimensional case.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Corollary 6.5.7, pp. 285–286. -/
theorem Triple.hankel_rank_of_canonical {T : Triple K n m p} (h : T.Canonical)
    (s t : ℕ) (hs : n ≤ s) (ht : n ≤ t) : (hankel T.markov s t).rank = n := by
  have stable {a : ℕ} (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin a) K)
      (j : ℕ) (hj : n ≤ j) : (reachabilityMatrix A B j).rank = (reachabilityMatrix A B n).rank := by
    rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col,
      reachability_span_stable A B j hj]
  have ho : (T.observability s).rank = n := by
    have hn := h.2
    unfold Triple.observability at hn ⊢
    rw [Matrix.rank_transpose, stable T.Aᵀ T.Cᵀ s hs, ← Matrix.rank_transpose]
    exact hn
  have hr : (reachabilityMatrix T.A T.B t).rank = n := (stable T.A T.B t ht).trans h.1
  have hR : LinearMap.range (reachabilityMatrix T.A T.B t).mulVecLin = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    exact Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hr)
  rw [← T.hankel_factor, ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_mul,
    LinearMap.range_comp_of_range_eq_top _ hR, Matrix.finrank_range_mulVecLin]
  exact ho

end ControlTheory.MarkovRealization
