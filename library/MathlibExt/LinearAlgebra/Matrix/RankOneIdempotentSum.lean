/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Sums of a prescribed number of rank-one idempotents

A rank-one idempotent has trace one. Conversely, let a matrix have rank at most $k$ and trace $k$.
Expand its columns in a basis of its image and pad the resulting outer-product sum with zeros to
exactly $k$ terms. Pairs of outer products can then exchange trace without changing their sum, until
each term has trace one.
-/

namespace Matrix
namespace IdempotentSum

open Module

private abbrev Term (n : Type*) := (n → ℂ) × (n → ℂ)
private abbrev outer {n : Type*} (p : Term n) := vecMulVec p.1 p.2
private abbrev weight {n : Type*} [Fintype n] (p : Term n) := p.2 ⬝ᵥ p.1

variable {n : Type*} [Fintype n]

private lemma trace_outer (a : Term n) : (outer a).trace = weight a := by
  rw [outer, trace_vecMulVec, dotProduct_comm]

private lemma trace_idem {P : Matrix n n ℂ} (h : P * P = P) :
    P.trace = (P.rank : ℂ) := by
  classical
  have e : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin' = P.toLin'; rw [← toLin'_mul, h]
  rw [← P.trace_toLin'_eq]; exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr e).trace

private lemma normalized (a : Term n) (h : weight a = 1) :
    outer a * outer a = outer a ∧ (outer a).rank = 1 := by
  have prod : outer a * outer a = outer a := by
    simp only [outer, vecMulVec_mul_vecMulVec, show a.2 ⬝ᵥ a.1 = 1 from h, one_smul]
  refine ⟨prod, ?_⟩
  exact_mod_cast ((trace_idem prod).symm.trans ((trace_outer a).trans h))

private lemma outer_sum (A : Matrix n n ℂ) {k : ℕ} (h : A.rank ≤ k) :
    ∃ f : Fin k → Term n, ∑ i, outer (f i) = A := by
  classical
  let W := LinearMap.range A.mulVecLin
  let b := finBasis ℂ W
  let c (j : n) : W := ⟨A.col j, Pi.single j 1, mulVec_single_one A j⟩
  let f (i : Fin A.rank) : Term n := ⟨(b i).val, fun j ↦ b.repr (c j) i⟩
  have decomp : ∑ i, outer (f i) = A := by
    ext u v
    have e := congrArg (fun x : W ↦ x.val u) (b.sum_repr (c v))
    calc (∑ i, outer (f i)) u v = ∑ i, outer (f i) u v := Matrix.sum_apply ..
         _ = ∑ i : Fin A.rank, b.repr (c v) i * (b i).val u :=
           Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
         _ = (c v).val u := by
           simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
             smul_eq_mul] using! e
         _ = A u v := rfl
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  let g : Fin (A.rank + l) → Term n := Fin.addCases f (fun _ ↦ (0, 0))
  refine ⟨g, ?_⟩; rw [Fin.sum_univ_add]; simp [g, decomp, outer]

private def shear {n : Type*} (a b : Term n) (t : ℂ) : Term n × Term n :=
  ((a.1 + t • b.1, a.2), (b.1, b.2 - t • a.2))

omit [Fintype n] in
private lemma shear_sum (a b : Term n) (t : ℂ) :
    outer (shear a b t).1 + outer (shear a b t).2 = outer a + outer b := by
  simp only [shear, outer, add_vecMulVec, smul_vecMulVec, vecMulVec_sub, vecMulVec_smul]; abel

private lemma fix_pair (a b : Term n) (h : weight a ≠ weight b) :
    ∃ u v : Term n, weight u = 1 ∧ outer u + outer v = outer a + outer b := by
  have step (p q : Term n) (nz : p.2 ⬝ᵥ q.1 ≠ 0) :
      ∃ u v : Term n, weight u = 1 ∧ outer u + outer v = outer p + outer q := by
    let t := (1 - weight p) / (p.2 ⬝ᵥ q.1)
    refine ⟨(shear p q t).1, (shear p q t).2, ?_, shear_sum ..⟩
    simp only [shear, weight, dotProduct_add, dotProduct_smul, smul_eq_mul, t]
    field_simp; ring
  by_cases ab : a.2 ⬝ᵥ b.1 = 0
  · by_cases ba : b.2 ⬝ᵥ a.1 = 0
    · let p := (shear a b 1).1
      let q := (shear a b 1).2
      have nz : q.2 ⬝ᵥ p.1 ≠ 0 := by
        simp only [q, p, shear, one_smul, sub_dotProduct, dotProduct_add, ab, ba, zero_sub,
          sub_zero]
        simpa only [weight, sub_eq_add_neg, add_comm] using sub_ne_zero.mpr (Ne.symm h)
      obtain ⟨u, v, hu, he⟩ := step q p nz
      exact ⟨u, v, hu, he.trans ((add_comm _ _).trans (shear_sum a b 1))⟩
    · simpa only [add_comm (outer b) (outer a)] using step b a ba
  · exact step a b ab

omit [Fintype n] in
private lemma update_sum {k : ℕ} (f : Fin k → Term n) (j : Fin k) (v : Term n) :
    ∑ i, outer (Function.update f j v i) =
      outer v - outer (f j) + ∑ i, outer (f i) := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ outer (Function.update f j v i))
    (Finset.mem_univ j), ← Finset.add_sum_erase Finset.univ (fun i ↦ outer (f i))
    (Finset.mem_univ j), Function.update_self]
  have e : ∑ i ∈ Finset.univ.erase j, outer (Function.update f j v i) =
      ∑ i ∈ Finset.univ.erase j, outer (f i) := Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [e]; abel

private lemma balance (k : ℕ) (f : Fin k → Term n) (h : ∑ i, weight (f i) = k) :
    ∃ g : Fin k → Term n, (∀ i, weight (g i) = 1) ∧ ∑ i, outer (g i) = ∑ i, outer (f i) := by
  classical
  induction k with
  | zero => exact ⟨f, fun i ↦ i.elim0, rfl⟩
  | succ k ih =>
    let a := f 0
    let t (j : Fin k) := f j.succ
    have step : ∃ (u : Term n) (s : Fin k → Term n), weight u = 1 ∧
        outer u + ∑ i, outer (s i) = ∑ i, outer (f i) := by
      rw [Fin.sum_univ_succ]
      by_cases ha : weight a = 1
      · exact ⟨a, t, ha, rfl⟩
      · have ex : ∃ j, weight a ≠ weight (t j) := by
          by_contra! eq
          rw [Fin.sum_univ_succ] at h
          change weight a + ∑ j, weight (t j) = _ at h
          simp only [fun j ↦ (eq j).symm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_succ] at h
          apply ha
          have e : ((k : ℂ) + 1) * (weight a - 1) = 0 := by linear_combination h
          have nz : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left nz)
        obtain ⟨j, hj⟩ := ex
        obtain ⟨u, v, hu, he⟩ := fix_pair a (t j) hj
        refine ⟨u, Function.update t j v, hu, ?_⟩
        rw [update_sum]; change outer u + _ = outer a + ∑ i, outer (t i)
        rw [show outer u = outer a + outer (t j) - outer v from eq_sub_of_add_eq he]; abel
    obtain ⟨u, s, hu, he⟩ := step
    have hs : ∑ i, weight (s i) = k := by
      have e := congrArg Matrix.trace he
      simp only [trace_add, trace_sum, trace_outer, hu, h, Nat.cast_succ] at e
      linear_combination e
    obtain ⟨g, hg, eg⟩ := ih s hs
    exact ⟨Fin.cons u g, fun i ↦ Fin.cases hu hg i, by simpa [Fin.sum_univ_succ, eg] using he⟩

end IdempotentSum

open IdempotentSum in
/-- **Sums of rank-one idempotents.** A complex square matrix $A$ is a sum of exactly $k$
rank-one idempotent matrices if and only if its rank is at most $k$ and its trace is $k$.
The summands need not be Hermitian or distinct. For $k=0$ the sum is empty and $A=0$.

Source: P.-Y. Wu, *Additive combinations of special operators*, Banach Center Publ. 30 (1994),
337–361, Theorem 5.5, p. 351 ([DOI](https://doi.org/10.4064/%2D30-1-337-361)).
Wu states the finite-dimensional criterion for a sum of idempotents of unspecified ranks: the
trace is an integer at least the rank. Wu cites Hartwig–Putcha [26] and Wu [51] (not read).
The rank-one formulation with a prescribed summand count is derived and proved here. -/
public theorem exists_sum_rankOne_idempotents_iff {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (k : ℕ) :
    (∃ P : Fin k → Matrix n n ℂ, (∀ i, P i * P i = P i ∧ (P i).rank = 1) ∧
      A = ∑ i, P i) ↔ A.rank ≤ k ∧ A.trace = (k : ℂ) := by
  constructor
  · rintro ⟨P, hp, rfl⟩
    refine ⟨by simpa using rank_sum_le_card Finset.univ P (fun i _ ↦ (hp i).2.le), ?_⟩
    rw [trace_sum]; simp only [fun i ↦ trace_idem (hp i).1, fun i ↦ (hp i).2]; simp
  · rintro ⟨hr, ht⟩
    obtain ⟨f, hf⟩ := outer_sum A hr
    have sum := congrArg Matrix.trace hf
    simp only [trace_sum, trace_outer, ht] at sum
    obtain ⟨g, hg, eq⟩ := balance k f sum
    exact ⟨fun i ↦ outer (g i), fun i ↦ normalized _ (hg i), (eq.trans hf).symm⟩

end Matrix
