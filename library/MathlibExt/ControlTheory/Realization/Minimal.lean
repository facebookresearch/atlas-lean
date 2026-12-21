/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.Realization.MarkovHankel
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Minimality and canonical realizations of a Markov sequence -/

open Matrix MathlibExt.Analysis.Control

@[expose] public section

namespace ControlTheory.MarkovRealization

variable {K : Type*} [Field K] {n m p : ℕ}

/-- The transpose dual switches input and output and uses the transpose transition matrix.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, §6.2, p. 272. -/
def Triple.dual (T : Triple K n m p) : Triple K n p m := ⟨T.Aᵀ, T.Cᵀ, T.Bᵀ⟩

/-- The dual triple's Markov sequence is the entrywise transpose of the original sequence.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, §6.2 and §6.5.

The identity follows by reversing the factors under ordinary transpose. -/
theorem Triple.dual_markov (T : Triple K n m p) (j : ℕ) :
    T.dual.markov j = (T.markov j)ᵀ := by
  simp only [Triple.markov, Triple.dual, transpose_mul, transpose_pow, Matrix.mul_assoc]

private theorem pow_col_mem (T : Triple K n m p) (j : ℕ) (a : Fin m) :
    (T.A ^ j * T.B).col a ∈
      Submodule.span K (Set.range (reachabilityMatrix T.A T.B n).col) := by
  rw [← reachability_span_stable T.A T.B (max n (j + 1)) (le_max_left _ _)]
  exact Submodule.subset_span
    ⟨(⟨j, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)⟩, a), rfl⟩

/-- If the reachability matrix lacks full state rank, restriction to its column space
produces a strictly smaller triple with all the same Markov parameters.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Lemmas 3.3.3, 6.5.1 and 6.5.2.

The proof uses the invariant subspace and expresses the restricted maps in a finite basis. -/
theorem Triple.exists_smaller_of_not_reachable (T : Triple K n m p)
    (h : (reachabilityMatrix T.A T.B n).rank ≠ n) :
    ∃ k < n, ∃ U : Triple K k m p, U.markov = T.markov := by
  let R := Submodule.span K (Set.range (reachabilityMatrix T.A T.B n).col)
  have hR : R ≠ ⊤ := by
    intro he
    apply h
    rw [Matrix.rank_eq_finrank_span_cols]
    change Module.finrank K R = n
    rw [he, finrank_top, Module.finrank_fin_fun]
  have hdim : Module.finrank K R < n := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_lt hR
  have hInv : ∀ x ∈ R, T.A.toLin' x ∈ R := by
    have hs : R ≤ R.comap T.A.toLin' := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨j, a⟩, rfl⟩
      change (T.A * (T.A ^ (j : ℕ) * T.B)).col a ∈ R
      rw [← Matrix.mul_assoc, ← pow_succ']
      exact pow_col_mem T ((j : ℕ) + 1) a
    exact fun _ hx => hs hx
  have hB (u : Fin m → K) : T.B.toLin' u ∈ R := by
    have hs : LinearMap.range T.B.toLin' ≤ R := by
      rw [Matrix.toLin'_apply', Matrix.range_mulVecLin]
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      have ha := pow_col_mem T 0 a
      rw [pow_zero, Matrix.one_mul] at ha
      exact ha
    exact hs ⟨u, rfl⟩
  let rA := T.A.toLin'.restrict hInv
  let rB := T.B.toLin'.codRestrict R hB
  let rC := T.C.toLin'.comp R.subtype
  let e : R ≃ₗ[K] (Fin (Module.finrank K R) → K) := (Module.finBasis K R).equivFun
  let U : Triple K (Module.finrank K R) m p :=
    ⟨LinearMap.toMatrix' (e.toLinearMap.comp (rA.comp e.symm.toLinearMap)),
      LinearMap.toMatrix' (e.toLinearMap.comp rB),
      LinearMap.toMatrix' (rC.comp e.symm.toLinearMap)⟩
  have hstep (x : Fin (Module.finrank K R) → K) :
      ((e.symm (U.A.toLin' x) : R) : Fin n → K) = T.A.toLin' (e.symm x : Fin n → K) := by
    simp [U, rA]
  have hstate (j : ℕ) (u : Fin m → K) :
      ((e.symm ((U.A.toLin' ^ j) (U.B.toLin' u)) : R) : Fin n → K) =
        (T.A.toLin' ^ j) (T.B.toLin' u) := by
    induction j with
    | zero => simp [U, rB, Module.End.one_eq_id]
    | succ j ih =>
        simp only [pow_succ', mul_apply_eq_comp]
        rw [hstep, ih]
  refine ⟨Module.finrank K R, hdim, U, ?_⟩
  funext j
  apply Matrix.toLin'.injective
  simp only [Triple.markov, Matrix.toLin'_mul, Matrix.toLin'_pow]
  apply LinearMap.ext
  intro u
  simp only [LinearMap.comp_apply]
  have hc (x : Fin (Module.finrank K R) → K) :
      U.C.toLin' x = T.C.toLin' (e.symm x : Fin n → K) := by simp [U, rC]
  rw [hc, hstate]

/-- If the observation matrix lacks full state rank, some strictly smaller triple
realizes the same sequence.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, §6.2, p. 272 and Lemmas 6.5.1–6.5.2.

The reduction is effected by restriction in the transpose dual and transposing back. -/
theorem Triple.exists_smaller_of_not_observable (T : Triple K n m p)
    (h : (T.observability n).rank ≠ n) :
    ∃ k < n, ∃ U : Triple K k m p, U.markov = T.markov := by
  have hdual : (reachabilityMatrix T.dual.A T.dual.B n).rank ≠ n := by
    simpa only [Triple.observability, Matrix.rank_transpose, Triple.dual] using h
  obtain ⟨k, hk, U, hU⟩ := T.dual.exists_smaller_of_not_reachable hdual
  refine ⟨k, hk, U.dual, ?_⟩
  funext i
  rw [U.dual_markov, congrFun hU i, T.dual_markov, transpose_transpose]

/-- Minimality compares the dimension against every finite triple with the same Markov sequence.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Definition 6.5.9, p. 286. -/
def Triple.Minimal (T : Triple K n m p) : Prop :=
  ∀ (k : ℕ) (U : Triple K k m p), U.markov = T.markov → n ≤ k

/-- Minimal triples are exactly the canonical triples. The two directions use strict
reduction and the rank of a finite Hankel matrix, respectively.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Theorem 27(2), pp. 286–287. -/
theorem Triple.minimal_iff_canonical (T : Triple K n m p) : T.Minimal ↔ T.Canonical := by
  constructor
  · intro h
    constructor
    · by_contra hn
      obtain ⟨k, hk, U, hU⟩ := T.exists_smaller_of_not_reachable hn
      exact (not_le_of_gt hk) (h k U hU)
    · by_contra hn
      obtain ⟨k, hk, U, hU⟩ := T.exists_smaller_of_not_observable hn
      exact (not_le_of_gt hk) (h k U hU)
  · intro h k U hU
    have hu := U.hankel_rank_le n n
    rw [hU, T.hankel_rank_of_canonical h n n le_rfl le_rfl] at hu
    exact hu

/-- Every realizable sequence has a canonical realization, with no positive lower bound
on the allowed state dimension.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Corollary 6.5.4 and Theorem 27(1).

Here one chooses a least feasible dimension; either strict reduction would contradict it. -/
theorem exists_canonical_realization (S : ℕ → Matrix (Fin p) (Fin m) K)
    (h : ∃ n, ∃ T : Triple K n m p, T.Realizes S) :
    ∃ n, ∃ T : Triple K n m p, T.Realizes S ∧ T.Canonical := by
  classical
  obtain ⟨T, hT⟩ := Nat.find_spec h
  refine ⟨Nat.find h, T, hT, T.minimal_iff_canonical.mp ?_⟩
  intro k U hU
  exact Nat.find_min' h ⟨U, hU.trans hT⟩

/-- **Minimal realizations are exactly the canonical ones.** A realizable Markov sequence has
an observable and reachable realization, and any of its realizations is minimal exactly when
it has both properties. This algebraic theorem works over any field, in particular ℝ and ℂ.

Source: E. D. Sontag, [*Mathematical Control Theory*](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf), 2nd ed., Springer, 1998, Theorem 27(1)–(2), pp. 286–287. -/
theorem minimal_realizations_are_canonical (S : ℕ → Matrix (Fin p) (Fin m) K) :
    ((∃ n, ∃ T : Triple K n m p, T.Realizes S) →
      ∃ n, ∃ T : Triple K n m p, T.Realizes S ∧ T.Canonical) ∧
    ∀ (n : ℕ) (T : Triple K n m p), T.Realizes S → (T.Minimal ↔ T.Canonical) :=
  ⟨exists_canonical_realization S, fun _ T _ => T.minimal_iff_canonical⟩

end ControlTheory.MarkovRealization
