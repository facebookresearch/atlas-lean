/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deng's extremal Estrada index theorem for trees

Among trees with $n$ vertices, the Estrada index $\sum_i e^{\lambda_i}$ of the adjacency
spectrum is minimized by the path and maximized by the star, and for $n \ge 4$ only by them.

## Main results

* `SimpleGraph.estradaIndex`: Estrada index $\sum_i e^{\lambda_i}$ of a finite simple graph.
* `SimpleGraph.estradaIndex_pathGraph`: closed-form Estrada index of the path graph $P_n$.
* `SimpleGraph.estradaIndex_starGraph`: closed-form Estrada index of a star graph $K_{1,n-1}$
  for $n \ge 2$.
* `SimpleGraph.extremal_estradaIndex_of_isTree`: for any $n$-vertex tree $T$,
  $\mathrm{EE}(P_n) \le \mathrm{EE}(T) \le \mathrm{EE}(K_{1,n-1})$, with strict inequalities
  outside isomorphism classes for $n \ge 4$.

## References

* [H. Deng, *A Proof of a Conjecture on the Estrada Index*][deng2009proof].
* [A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*][brouwerhaemers2011spectra].
-/

@[expose] public section

namespace SimpleGraph

/-- **Estrada index.** For a finite simple graph $G$ with adjacency eigenvalues $\lambda_i$,
the Estrada index

$$EE(G) = \sum_{i} e^{\lambda_i}.$$

Source: [H. Deng, *A Proof of a Conjecture on the Estrada Index* (p. 599)][deng2009proof]. -/
public noncomputable def estradaIndex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ i : V, Real.exp ((G.isHermitian_adjMatrix ℝ).eigenvalues i)

end SimpleGraph

open SimpleGraph (estradaIndex)

section SpectralTrace

open scoped BigOperators Matrix

private theorem summable_pow_div_factorial_real (x : ℝ) :
    Summable (fun k : ℕ => x ^ k / (k.factorial : ℝ)) := by
  simpa only [div_eq_mul_inv] using (Real.summable_pow_div_factorial x)

private theorem exp_eq_tsum_real (x : ℝ) :
    Real.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem trace_adjMatrix_pow_eq_sum_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ((G.adjMatrix ℝ) ^ k).trace =
      ∑ i : V, ((G.isHermitian_adjMatrix ℝ).eigenvalues i) ^ k := by
  let hG := G.isHermitian_adjMatrix ℝ
  let U : Matrix V V ℝ := (hG.eigenvectorUnitary : Matrix V V ℝ)
  have hU1 : U * star U = 1 := by
    simp [U, Matrix.mem_unitaryGroup_iff.mp hG.eigenvectorUnitary.prop]
  have hU2 : star U * U = 1 := by
    simp [U, Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.prop]
  have hspec : G.adjMatrix ℝ = U * Matrix.diagonal hG.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hG.spectral_theorem
  have hpow : ∀ m : ℕ,
      (G.adjMatrix ℝ) ^ m = U * Matrix.diagonal (fun i => (hG.eigenvalues i) ^ m) * star U := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hU1]
    | succ m ih =>
      rw [pow_succ, ih]
      nth_rw 2 [hspec]
      have hmul :
          U * Matrix.diagonal (fun i => (hG.eigenvalues i) ^ m) * star U *
              (U * Matrix.diagonal hG.eigenvalues * star U) =
            U * (Matrix.diagonal (fun i => (hG.eigenvalues i) ^ m) * (star U * U) *
              Matrix.diagonal hG.eigenvalues) * star U := by
        simp only [Matrix.mul_assoc]
      rw [hmul, hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      simp [pow_succ]
  rw [hpow k, Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal]

private theorem estradaIndex_eq_tsum_trace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    estradaIndex G =
      ∑' k : ℕ, ((G.adjMatrix ℝ) ^ k).trace / (k.factorial : ℝ) := by
  unfold estradaIndex
  have hsum : ∀ i ∈ (Finset.univ : Finset V),
      Summable (fun k : ℕ => ((G.isHermitian_adjMatrix ℝ).eigenvalues i) ^ k /
        (k.factorial : ℝ)) :=
    fun i _ => summable_pow_div_factorial_real _
  calc
    ∑ i : V, Real.exp ((G.isHermitian_adjMatrix ℝ).eigenvalues i)
      = ∑ i : V, ∑' k : ℕ, ((G.isHermitian_adjMatrix ℝ).eigenvalues i) ^ k /
          (k.factorial : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => exp_eq_tsum_real _
    _ = ∑' k : ℕ, ∑ i : V, ((G.isHermitian_adjMatrix ℝ).eigenvalues i) ^ k /
          (k.factorial : ℝ) := (Summable.tsum_finsetSum hsum).symm
    _ = ∑' k : ℕ, ((G.adjMatrix ℝ) ^ k).trace / (k.factorial : ℝ) := by
        refine tsum_congr fun k => ?_
        rw [← Finset.sum_div, trace_adjMatrix_pow_eq_sum_eigenvalues]

private theorem summable_trace_adjMatrix_pow_div_factorial {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Summable (fun k : ℕ => ((G.adjMatrix ℝ) ^ k).trace / (k.factorial : ℝ)) := by
  have hsum : ∀ i ∈ (Finset.univ : Finset V),
      Summable (fun k : ℕ => ((G.isHermitian_adjMatrix ℝ).eigenvalues i) ^ k /
        (k.factorial : ℝ)) :=
    fun i _ => summable_pow_div_factorial_real _
  have hs : Summable (fun k : ℕ =>
      ∑ i : V, ((G.isHermitian_adjMatrix ℝ).eigenvalues i) ^ k / (k.factorial : ℝ)) :=
    summable_sum hsum
  refine hs.congr fun k => ?_
  rw [← Finset.sum_div, trace_adjMatrix_pow_eq_sum_eigenvalues]

private theorem estradaIndex_eq_of_trace_pow_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (htrace : ∀ k : ℕ, ((G.adjMatrix ℝ) ^ k).trace = ∑ j : ι, (μ j) ^ k) :
    estradaIndex G = ∑ j : ι, Real.exp (μ j) := by
  rw [estradaIndex_eq_tsum_trace]
  have hsum : ∀ j ∈ (Finset.univ : Finset ι),
      Summable (fun k : ℕ => (μ j) ^ k / (k.factorial : ℝ)) :=
    fun j _ => summable_pow_div_factorial_real _
  calc
    ∑' k : ℕ, ((G.adjMatrix ℝ) ^ k).trace / (k.factorial : ℝ)
      = ∑' k : ℕ, ∑ j : ι, (μ j) ^ k / (k.factorial : ℝ) := by
        refine tsum_congr fun k => ?_
        rw [htrace k, Finset.sum_div]
    _ = ∑ j : ι, ∑' k : ℕ, (μ j) ^ k / (k.factorial : ℝ) := Summable.tsum_finsetSum hsum
    _ = ∑ j : ι, Real.exp (μ j) := Finset.sum_congr rfl fun j _ => (exp_eq_tsum_real _).symm

private def closedWalkCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  ∑ v : V, Fintype.card { p : G.Walk v v | p.length = k }

private theorem trace_adjMatrix_pow_eq_closedWalkCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    ((G.adjMatrix ℝ) ^ k).trace = (closedWalkCount G k : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, SimpleGraph.adjMatrix_pow_apply_eq_card_walk,
    closedWalkCount, Nat.cast_sum]

private theorem walk_eq_of_length_eq_of_getVert_eq {V : Type*} {G : SimpleGraph V}
    {u v : V} (p q : G.Walk u v) (hlen : p.length = q.length)
    (hvert : ∀ i ≤ p.length, p.getVert i = q.getVert i) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at hlen
  | @cons a b c hadj p ih =>
    cases q with
    | nil => simp at hlen
    | @cons _ b' _ hadj' q =>
      have hb : b = b' := by simpa using hvert 1 (by simp)
      subst hb
      congr 1
      refine ih q (by simpa using hlen) fun i hi => ?_
      simpa using hvert (i + 1) (by simp; omega)

private theorem closedWalkCount_congr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) :
    closedWalkCount G k = closedWalkCount H k := by
  unfold closedWalkCount
  refine Fintype.sum_equiv e.toEquiv _ _ fun v => Fintype.card_congr ?_
  exact
    { toFun := fun ⟨p, hp⟩ => ⟨p.map e.toHom, by
        simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.length_map]
        exact hp⟩
      invFun := fun ⟨q, hq⟩ => ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply v)
        (e.symm_apply_apply v), by
        simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
        exact hq⟩
      left_inv := fun ⟨p, _⟩ => by
        ext1
        dsimp only
        refine walk_eq_of_length_eq_of_getVert_eq _ _ ?_ fun i _ => ?_
        · simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
        · simp only [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map]
          exact e.symm_apply_apply _
      right_inv := fun ⟨q, _⟩ => by
        ext1
        dsimp only
        refine walk_eq_of_length_eq_of_getVert_eq _ _ ?_ fun i _ => ?_
        · simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
        · simp only [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map]
          exact e.apply_symm_apply _ }

private theorem estradaIndex_congr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    estradaIndex G = estradaIndex H := by
  rw [estradaIndex_eq_tsum_trace, estradaIndex_eq_tsum_trace]
  refine tsum_congr fun k => ?_
  rw [trace_adjMatrix_pow_eq_closedWalkCount, trace_adjMatrix_pow_eq_closedWalkCount,
    closedWalkCount_congr e k]

private theorem estradaIndex_le_of_closedWalkCount_le {V : Type*} [Fintype V]
    [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : ∀ k : ℕ, closedWalkCount G k ≤ closedWalkCount H k) :
    estradaIndex G ≤ estradaIndex H := by
  rw [estradaIndex_eq_tsum_trace, estradaIndex_eq_tsum_trace]
  refine Summable.tsum_le_tsum (fun k => ?_)
    (summable_trace_adjMatrix_pow_div_factorial G)
    (summable_trace_adjMatrix_pow_div_factorial H)
  rw [trace_adjMatrix_pow_eq_closedWalkCount, trace_adjMatrix_pow_eq_closedWalkCount]
  gcongr
  exact h k

private theorem estradaIndex_lt_of_closedWalkCount_le {V : Type*} [Fintype V]
    [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : ∀ k : ℕ, closedWalkCount G k ≤ closedWalkCount H k)
    {k₀ : ℕ} (hk₀ : closedWalkCount G k₀ < closedWalkCount H k₀) :
    estradaIndex G < estradaIndex H := by
  rw [estradaIndex_eq_tsum_trace, estradaIndex_eq_tsum_trace]
  refine Summable.tsum_lt_tsum (i := k₀) (fun k => ?_) ?_
    (summable_trace_adjMatrix_pow_div_factorial G)
    (summable_trace_adjMatrix_pow_div_factorial H)
  · rw [trace_adjMatrix_pow_eq_closedWalkCount, trace_adjMatrix_pow_eq_closedWalkCount]
    gcongr
    exact h k
  · rw [trace_adjMatrix_pow_eq_closedWalkCount, trace_adjMatrix_pow_eq_closedWalkCount]
    exact div_lt_div_of_pos_right
      (Nat.cast_lt.mpr hk₀) (Nat.cast_pos.mpr (Nat.factorial_pos k₀))

end SpectralTrace

section StarGraph

open scoped BigOperators Matrix

private theorem starGraph_adjMatrix_pow_trace (n : ℕ) (r : Fin n) (hn : 2 ≤ n) (k : ℕ) :
    ((SimpleGraph.starGraph r).adjMatrix ℝ ^ k).trace =
      if k = 0 then (n : ℝ)
      else if Even k then 2 * ((n : ℝ) - 1) ^ (k / 2)
      else 0 := by
  let A := (SimpleGraph.starGraph r).adjMatrix ℝ
  let c : ℝ := (n : ℝ) - 1
  let u : Fin n → ℝ := fun i => if i = r then 1 else 0
  let v : Fin n → ℝ := fun i => if i = r then 0 else 1
  have hsum_v : ∑ x : Fin n, (if x = r then (0 : ℝ) else 1) * (if x = r then 0 else 1) = c := by
    have hcard : (Finset.univ.filter (fun x : Fin n => x ≠ r)).card = n - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hsum : ∑ x : Fin n, (if x = r then (0 : ℝ) else 1) * (if x = r then 0 else 1) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n => x ≠ r), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = r <;> simp [hx]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_sub (by omega),
      Nat.cast_one]
  have hA : A = Matrix.of (fun i j => u i * v j + v i * u j) := by
    ext i j
    simp only [A, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, Matrix.of_apply, u, v]
    by_cases hi : i = r <;> by_cases hj : j = r
    · subst hi hj; simp
    · subst hi; simp [hj, Ne.symm hj]
    · subst hj; simp [hi]
    · simp [hi, hj]
  have hA2 : A ^ 2 = Matrix.of (fun i j => c * u i * u j + v i * v j) := by
    rw [sq, hA]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, u, v]
    by_cases hi : i = r <;> by_cases hj : j = r
    · subst hi hj
      simp only [ite_true, mul_one, zero_mul, add_zero, zero_add, one_mul, mul_zero]
      exact hsum_v
    · subst hi; simp [hj]
    · subst hj
      simp only [hi, mul_ite, mul_zero, mul_one, ↓reduceIte, zero_add, add_zero]
      refine Finset.sum_eq_zero fun x _ => by by_cases hx : x = j <;> simp [hx]
    · simp [hi, hj]
  have hpow_odd : ∀ m : ℕ, A ^ (2 * m + 1) = c ^ m • A := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hA3 : A ^ 2 * A = c • A := by
        rw [hA2, hA]
        ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, u, v]
        by_cases hi : i = r <;> by_cases hj : j = r
        · subst hi hj; simp only [↓reduceIte, mul_one, mul_ite, mul_zero, ite_self, add_zero,
            zero_add]
          refine Finset.sum_eq_zero fun x _ => by by_cases hx : x = j <;> simp [hx]
        · subst hi; simp [hj]
        · subst hj
          simp only [hi, ite_false, zero_mul, mul_zero, zero_add, ite_true, mul_one, one_mul]
          exact hsum_v
        · simp [hi, hj]
      calc
        A ^ (2 * (m + 1) + 1) = A ^ (2 * m + 1) * A ^ 2 := by
          rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
        _ = (c ^ m • A) * A ^ 2 := by rw [ih]
        _ = c ^ m • (A ^ 2 * A) := by
          rw [Matrix.smul_mul, ← pow_succ, ← pow_succ']
        _ = c ^ (m + 1) • A := by rw [hA3, smul_smul, pow_succ]
  have hpow_even : ∀ m : ℕ, A ^ (2 * (m + 1)) = c ^ m • A ^ 2 := by
    intro m
    calc
      A ^ (2 * (m + 1)) = A ^ (2 * m + 1) * A := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
      _ = (c ^ m • A) * A := by rw [hpow_odd m]
      _ = c ^ m • A ^ 2 := by rw [Matrix.smul_mul, sq]
  have htrA : A.trace = 0 := by
    simp [A, Matrix.trace]
  have htrA2 : (A ^ 2).trace = 2 * c := by
    rw [hA2, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.of_apply, u, v]
    have hsum1 :
        ∑ i : Fin n, c * (if i = r then (1 : ℝ) else 0) * (if i = r then 1 else 0) = c :=
      by simp
    rw [Finset.sum_add_distrib, hsum1, hsum_v, two_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rcases m with _ | m
      · omega
      · have hk0 : m + 1 + (m + 1) ≠ 0 := by omega
        have hke : Even (m + 1 + (m + 1)) := by
          rw [← two_mul]
          exact even_two_mul _
        simp only [hk0, ite_false, hke, ite_true]
        have hk2 : (m + 1 + (m + 1)) / 2 = m + 1 := by omega
        rw [hk2, ← two_mul, hpow_even m, Matrix.trace_smul, htrA2, smul_eq_mul]
        ring
    · have hk0 : 2 * m + 1 ≠ 0 := by omega
      have hko : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
      simp only [hk0, ite_false, hko]
      rw [hpow_odd m, Matrix.trace_smul, htrA, smul_zero]

private theorem estradaIndex_starGraph_fin (n : ℕ) (r : Fin n) (hn : 2 ≤ n) :
    estradaIndex (SimpleGraph.starGraph r) =
      (n : ℝ) - 2 + 2 * Real.cosh (Real.sqrt ((n : ℝ) - 1)) := by
  have : NeZero n := ⟨by omega⟩
  let μ : Fin n → ℝ := fun i =>
    if i = 0 then Real.sqrt ((n : ℝ) - 1)
    else if i = 1 then -Real.sqrt ((n : ℝ) - 1)
    else 0
  have h01 : (0 : Fin n) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    change (0 : ℕ) = 1 % n at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have htrace : ∀ k : ℕ, ((SimpleGraph.starGraph r).adjMatrix ℝ ^ k).trace =
      ∑ j : Fin n, (μ j) ^ k := by
    intro k
    rw [starGraph_adjMatrix_pow_trace n r hn k]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hsum : ∑ j : Fin n, (μ j) ^ k = (μ 0) ^ k + (μ 1) ^ k := by
        have h01_mem : (1 : Fin n) ∈ (Finset.univ.erase (0 : Fin n)) :=
          Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)),
          ← Finset.add_sum_erase _ _ h01_mem]
        have hrest : ∑ j ∈ (Finset.univ.erase (0 : Fin n)).erase 1, (μ j) ^ k = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
          simp [μ, hj0, hj1, zero_pow hk.ne']
        rw [hrest, add_zero]
      rw [hsum]
      simp only [hk.ne', ite_false, μ, ite_true, h01.symm]
      have hsq : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := by
        refine Real.sq_sqrt ?_
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hke : Even (m + m) := by
          rw [← two_mul]
          exact even_two_mul m
        simp only [hke, ite_true]
        have hk2 : (m + m) / 2 = m := by omega
        rw [hk2, ← two_mul, neg_pow, Even.neg_one_pow (even_two_mul m), one_mul, ← two_mul,
          pow_mul, hsq]
      · have hko : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
        simp only [hko, ite_false]
        rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul, add_neg_cancel]
  rw [estradaIndex_eq_of_trace_pow_eq _ μ htrace]
  have h01_mem : (1 : Fin n) ∈ (Finset.univ.erase (0 : Fin n)) :=
    Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)),
    ← Finset.add_sum_erase _ _ h01_mem]
  have hrest :
      ∑ j ∈ (Finset.univ.erase (0 : Fin n)).erase 1, Real.exp (μ j) = (n : ℝ) - 2 := by
    have hcard : ((Finset.univ.erase (0 : Fin n)).erase 1).card = n - 2 := by
      rw [Finset.card_erase_of_mem h01_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin]
      omega
    have hsum1 : ∑ j ∈ (Finset.univ.erase (0 : Fin n)).erase 1, Real.exp (μ j) =
        ∑ _j ∈ (Finset.univ.erase (0 : Fin n)).erase 1, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
      simp [μ, hj0, hj1]
    rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_sub hn, Nat.cast_ofNat]
  rw [hrest]
  simp only [μ, ite_true, h01.symm, ite_false, Real.cosh_eq]
  ring

/-- **Estrada index of the star.** For every finite vertex type $V$ with $|V| \ge 2$ and every
vertex $r : V$, the star $K_{1,|V|-1}$ with centre $r$ has

$$EE(K_{1,|V|-1}) = |V| - 2 + 2 \cosh \sqrt{|V| - 1}.$$

Sources: [H. Deng, *A Proof of a Conjecture on the Estrada Index* (p. 599)][deng2009proof], for
the definition of $EE$; [A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*
(Section 1.4.2, p. 8)][brouwerhaemers2011spectra], for the adjacency eigenvalues $\pm\sqrt{mn}$
and $0$, with multiplicity $m + n - 2$, of $K_{m,n}$. The formula is the definition evaluated at
these eigenvalues with $m = 1$. -/
public theorem SimpleGraph.estradaIndex_starGraph {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (hn : 2 ≤ Fintype.card V) :
    (SimpleGraph.starGraph r).estradaIndex =
      (Fintype.card V : ℝ) - 2 + 2 * Real.cosh (Real.sqrt ((Fintype.card V : ℝ) - 1)) := by
  let e0 : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let iso : SimpleGraph.starGraph r ≃g SimpleGraph.starGraph (e0 r) :=
    { toEquiv := e0
      map_rel_iff' := fun {a b} => by simp [SimpleGraph.starGraph_adj] }
  rw [estradaIndex_congr iso]
  exact estradaIndex_starGraph_fin (Fintype.card V) (e0 r) hn

private def starGraphIso {V : Type*} [DecidableEq V] (c r : V) :
    SimpleGraph.starGraph c ≃g SimpleGraph.starGraph r where
  toEquiv := Equiv.swap c r
  map_rel_iff' := by
    intro a b
    have hs : ∀ x : V, Equiv.swap c r x = r ↔ x = c := by
      intro x
      calc
        Equiv.swap c r x = r ↔ Equiv.swap c r x = Equiv.swap c r c := by
          rw [Equiv.swap_apply_left]
        _ ↔ x = c := (Equiv.swap c r).apply_eq_iff_eq
    simp [SimpleGraph.starGraph_adj, hs]

end StarGraph

section PathGraph

open scoped BigOperators Matrix

private theorem sum_cos_pi_mul_div (n k : ℕ) (hk0 : 0 < k) (hk : k < 2 * (n + 1)) :
    ∑ i ∈ Finset.range n,
        Real.cos (Real.pi * (k : ℝ) * ((i : ℝ) + 1) / ((n : ℝ) + 1)) =
      if Even k then -1 else 0 := by
  let N : ℕ := n + 1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.succ_pos n
  let θ : ℝ := Real.pi * (k : ℝ) / (N : ℝ)
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hθ0 : 0 < θ := div_pos (mul_pos Real.pi_pos (by exact_mod_cast hk0)) hNpos
  have hθ2pi : θ < 2 * Real.pi := by
    rw [div_lt_iff₀ hNpos]
    have hk' : (k : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have hζne1 : ζ ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hm_re : (θ : ℂ) = (2 * Real.pi * m : ℝ) := by
      have := congrArg (· / Complex.I) hm
      simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero] at this
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    have hm_real : θ = 2 * Real.pi * (m : ℝ) := by exact_mod_cast hm_re
    have hm0 : (0 : ℤ) < m := by
      by_contra hmle
      have : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hmle
      nlinarith [Real.pi_pos]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith [Real.pi_pos]
  have hζpow : ζ ^ N = (-1 : ℂ) ^ k := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * ((θ : ℂ) * Complex.I) = ((k : ℂ) * Real.pi) * Complex.I := by
      dsimp [θ]
      push_cast
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      field_simp [hNc]
    rw [harg, Complex.exp_mul_I]
    norm_cast
    rw [Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    simp
  have hgeom : ∑ i ∈ Finset.range N, ζ ^ i = (ζ ^ N - 1) / (ζ - 1) :=
    geom_sum_eq hζne1 N
  have hsplit : ∑ i ∈ Finset.range N, ζ ^ i = 1 + ∑ i ∈ Finset.range n, ζ ^ (i + 1) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hre_sum : (∑ i ∈ Finset.range n, ζ ^ (i + 1)).re =
      ∑ i ∈ Finset.range n, Real.cos (Real.pi * (k : ℝ) * ((i : ℝ) + 1) / (N : ℝ)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : ((i + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        (((Real.pi * (k : ℝ) * ((i : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by
      dsimp [θ]
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hcos_lt : Real.cos θ < 1 := by
    by_contra hge
    have hle := Real.cos_le_one θ
    have h1 : Real.cos θ = 1 := le_antisymm hle (not_lt.mp hge)
    have hsin : Real.sin θ = 0 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [h1] at this
      nlinarith [sq_nonneg (Real.sin θ)]
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      rw [Complex.exp_ofReal_mul_I, h1, hsin]
      simp
    exact hζne1 hζ1
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · simp only [hk_even, ite_true]
    have hζN1 : ζ ^ N = 1 := by rw [hζpow, hk_even.neg_one_pow]
    have h0 : ∑ i ∈ Finset.range N, ζ ^ i = 0 := by
      rw [hgeom, hζN1, sub_self, zero_div]
    have hre0 : (∑ i ∈ Finset.range N, ζ ^ i).re = 0 := by rw [h0, Complex.zero_re]
    rw [hsplit, Complex.add_re, Complex.one_re, hre_sum] at hre0
    dsimp [N] at hre0
    push_cast at hre0
    linarith
  · have hko : ¬ Even k := Nat.not_even_iff_odd.mpr hk_odd
    simp only [hko, ite_false]
    have hζN1 : ζ ^ N = -1 := by rw [hζpow, hk_odd.neg_one_pow]
    have hval : ∑ i ∈ Finset.range N, ζ ^ i = (2 : ℂ) / (1 - ζ) := by
      rw [hgeom, hζN1]
      have hnum : (-1 : ℂ) - 1 = -(2 : ℂ) := by ring
      rw [hnum, ← neg_sub (1 : ℂ) ζ, neg_div_neg_eq]
    have hζre : ζ.re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
    have hζim : ζ.im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
    have hnorm : Complex.normSq (1 - ζ) = 2 * (1 - Real.cos θ) := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, hζre,
        hζim]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hre1 : (∑ i ∈ Finset.range N, ζ ^ i).re = 1 := by
      rw [hval, Complex.div_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        Complex.sub_re, Complex.one_re, hζre, hnorm, zero_div, add_zero]
      have hden : 1 - Real.cos θ ≠ 0 := sub_ne_zero.mpr hcos_lt.ne'
      field_simp [hden]
    rw [hsplit, Complex.add_re, Complex.one_re, hre_sum] at hre1
    dsimp [N] at hre1
    push_cast at hre1
    linarith

private noncomputable def pathOrthog (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    Real.sqrt (2 / ((n : ℝ) + 1)) *
      Real.sin (Real.pi * ((j : ℝ) + 1) * ((i : ℝ) + 1) / ((n : ℝ) + 1))

private noncomputable def pathEig (n : ℕ) : Fin n → ℝ :=
  fun j => 2 * Real.cos (Real.pi * ((j : ℝ) + 1) / ((n : ℝ) + 1))

private theorem pathOrthog_transpose_mul (n : ℕ) (hn : 0 < n) :
    (pathOrthog n)ᵀ * pathOrthog n = 1 := by
  let N := n + 1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.succ_pos n
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, pathOrthog,
    Matrix.of_apply]
  have hterm : ∀ i : Fin n,
      (Real.sqrt (2 / (N : ℝ)) *
        Real.sin (Real.pi * ((j : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ))) *
      (Real.sqrt (2 / (N : ℝ)) *
        Real.sin (Real.pi * ((k : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ))) =
      (1 / (N : ℝ)) *
        (Real.cos (Real.pi * (((j : ℝ) - (k : ℝ)) * ((i : ℝ) + 1)) / (N : ℝ)) -
         Real.cos (Real.pi * ((((j : ℕ) + (k : ℕ) + 2 : ℕ) : ℝ) * ((i : ℝ) + 1)) /
           (N : ℝ))) := by
    intro i
    have hsq : Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ)) = 2 / (N : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hsin : 2 * Real.sin (Real.pi * ((j : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ)) *
        Real.sin (Real.pi * ((k : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ)) =
        Real.cos (Real.pi * ((j : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ) -
          Real.pi * ((k : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ)) -
        Real.cos (Real.pi * ((j : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ) +
          Real.pi * ((k : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ)) := by
      rw [Real.cos_sub, Real.cos_add]
      ring
    have ha : Real.pi * ((j : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ) -
        Real.pi * ((k : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ) =
        Real.pi * (((j : ℝ) - (k : ℝ)) * ((i : ℝ) + 1)) / (N : ℝ) := by ring
    have hb : Real.pi * ((j : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ) +
        Real.pi * ((k : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ) =
        Real.pi * ((((j : ℕ) + (k : ℕ) + 2 : ℕ) : ℝ) * ((i : ℝ) + 1)) / (N : ℝ) := by
      push_cast
      ring
    rw [ha, hb] at hsin
    calc
      (Real.sqrt (2 / (N : ℝ)) * _) * (Real.sqrt (2 / (N : ℝ)) * _)
        = (Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ))) *
            (Real.sin (Real.pi * ((j : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ)) *
              Real.sin (Real.pi * ((k : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ))) := by ring
      _ = (2 / (N : ℝ)) * (Real.sin (Real.pi * ((j : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ)) *
            Real.sin (Real.pi * ((k : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ))) := by rw [hsq]
      _ = (1 / (N : ℝ)) *
            (2 * Real.sin (Real.pi * ((j : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ)) *
            Real.sin (Real.pi * ((k : ℝ) + 1) * ((i : ℝ) + 1) / (N : ℝ))) := by ring
      _ = _ := by rw [hsin]
  have hN_cast : ((n : ℝ) + 1) = (N : ℝ) := by dsimp [N]; push_cast; ring
  simp_rw [hN_cast, hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsum_plus : ∑ i : Fin n,
      Real.cos
        (Real.pi * ((((j : ℕ) + (k : ℕ) + 2 : ℕ) : ℝ) * ((i : ℝ) + 1)) / (N : ℝ)) =
      if Even (j.val + k.val + 2) then -1 else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      Real.cos
        (Real.pi * ((((j : ℕ) + (k : ℕ) + 2 : ℕ) : ℝ) * ((i : ℝ) + 1)) / (N : ℝ)))]
    have h' : ∀ i ∈ Finset.range n,
        Real.cos
          (Real.pi * ((((j : ℕ) + (k : ℕ) + 2 : ℕ) : ℝ) * ((i : ℝ) + 1)) / (N : ℝ)) =
        Real.cos
          (Real.pi * ((j.val + k.val + 2 : ℕ) : ℝ) * ((i : ℝ) + 1) / ((n : ℝ) + 1)) := by
      intro i _
      dsimp [N]
      push_cast
      ring_nf
    rw [Finset.sum_congr rfl h']
    simpa using sum_cos_pi_mul_div n (j.val + k.val + 2) (by omega) (by omega)
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true, sub_self, zero_mul, mul_zero, zero_div, Real.cos_zero,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    have hev : Even (j.val + j.val + 2) := ⟨j.val + 1, by omega⟩
    rw [hsum_plus]
    simp only [hev, ite_true]
    have : ((n : ℝ) - (-1 : ℝ)) = (N : ℝ) := by dsimp [N]; push_cast; ring
    rw [this]
    field_simp [hNpos.ne']
  · simp only [hjk, ite_false]
    have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hdiff : ∑ i : Fin n,
          Real.cos (Real.pi * (((j : ℝ) - (k : ℝ)) * ((i : ℝ) + 1)) / (N : ℝ)) =
          if Even (k.val - j.val) then -1 else 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun i =>
          Real.cos (Real.pi * (((j : ℝ) - (k : ℝ)) * ((i : ℝ) + 1)) / (N : ℝ)))]
        have h' : ∀ i ∈ Finset.range n,
            Real.cos (Real.pi * (((j : ℝ) - (k : ℝ)) * ((i : ℝ) + 1)) / (N : ℝ)) =
            Real.cos (Real.pi * ((k.val - j.val : ℕ) : ℝ) * ((i : ℝ) + 1) /
              ((n : ℝ) + 1)) := by
          intro i _
          rw [← Real.cos_neg]
          congr 1
          dsimp [N]
          push_cast
          rw [Nat.cast_sub hlt.le]
          ring
        rw [Finset.sum_congr rfl h']
        simpa using sum_cos_pi_mul_div n (k.val - j.val) (by omega) (by omega)
      rw [hdiff, hsum_plus]
      have hpar : Even (k.val - j.val) ↔ Even (j.val + k.val + 2) := by
        rw [Nat.even_sub hlt.le, Nat.even_add, Nat.even_add]
        simp [iff_comm]
      by_cases hev : Even (j.val + k.val + 2)
      · simp only [hpar.mpr hev, hev, ite_true]
        ring
      · simp only [hpar.not.mpr hev, hev, ite_false]
        ring
    · have hdiff : ∑ i : Fin n,
          Real.cos (Real.pi * (((j : ℝ) - (k : ℝ)) * ((i : ℝ) + 1)) / (N : ℝ)) =
          if Even (j.val - k.val) then -1 else 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun i =>
          Real.cos (Real.pi * (((j : ℝ) - (k : ℝ)) * ((i : ℝ) + 1)) / (N : ℝ)))]
        have h' : ∀ i ∈ Finset.range n,
            Real.cos (Real.pi * (((j : ℝ) - (k : ℝ)) * ((i : ℝ) + 1)) / (N : ℝ)) =
            Real.cos (Real.pi * ((j.val - k.val : ℕ) : ℝ) * ((i : ℝ) + 1) /
              ((n : ℝ) + 1)) := by
          intro i _
          dsimp [N]
          push_cast
          rw [Nat.cast_sub hlt.le]
          congr 1
          ring
        rw [Finset.sum_congr rfl h']
        simpa using sum_cos_pi_mul_div n (j.val - k.val) (by omega) (by omega)
      rw [hdiff, hsum_plus]
      have hpar : Even (j.val - k.val) ↔ Even (j.val + k.val + 2) := by
        rw [Nat.even_sub hlt.le, Nat.even_add, Nat.even_add]
        simp
      by_cases hev : Even (j.val + k.val + 2)
      · simp only [hpar.mpr hev, hev, ite_true]
        ring
      · simp only [hpar.not.mpr hev, hev, ite_false]
        ring

private theorem adjMatrix_pathGraph_mul_pathOrthog (n : ℕ) :
    (SimpleGraph.pathGraph n).adjMatrix ℝ * pathOrthog n =
      pathOrthog n * Matrix.diagonal (pathEig n) := by
  let N := n + 1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.succ_pos n
  have hN_cast : ((n : ℝ) + 1) = (N : ℝ) := by dsimp [N]; push_cast; ring
  ext i j
  simp only [Matrix.mul_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj,
    Matrix.diagonal_apply, ite_mul, zero_mul, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, pathOrthog, pathEig, Matrix.of_apply, hN_cast]
  let α : ℝ := Real.pi * ((j : ℝ) + 1) / (N : ℝ)
  have hleft :
      (∑ x : Fin n, if (i.val + 1 = x.val ∨ x.val + 1 = i.val) then
        Real.sqrt (2 / (N : ℝ)) * Real.sin (α * ((x : ℝ) + 1)) else 0) =
      Real.sqrt (2 / (N : ℝ)) *
        ((if 0 < i.val then Real.sin (α * (i : ℝ)) else 0) +
         (if i.val + 1 < n then Real.sin (α * ((i : ℝ) + 2)) else 0)) := by
    have hsum_eq :
        (∑ x : Fin n, if (i.val + 1 = x.val ∨ x.val + 1 = i.val) then
          Real.sqrt (2 / (N : ℝ)) * Real.sin (α * ((x : ℝ) + 1)) else 0) =
        (∑ x : Fin n, if x.val + 1 = i.val then
          Real.sqrt (2 / (N : ℝ)) * Real.sin (α * ((x : ℝ) + 1)) else 0) +
        (∑ x : Fin n, if i.val + 1 = x.val then
          Real.sqrt (2 / (N : ℝ)) * Real.sin (α * ((x : ℝ) + 1)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : i.val + 1 = x.val <;> by_cases h2 : x.val + 1 = i.val
      · omega
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hsum_eq]
    have hp1 :
        (∑ x : Fin n, if x.val + 1 = i.val then
          Real.sqrt (2 / (N : ℝ)) * Real.sin (α * ((x : ℝ) + 1)) else 0) =
        Real.sqrt (2 / (N : ℝ)) * (if 0 < i.val then Real.sin (α * (i : ℝ)) else 0) := by
      by_cases hi : 0 < i.val
      · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · simp only [show (⟨i.val - 1, by omega⟩ : Fin n).val + 1 = i.val by dsimp; omega,
            hi, ite_true, Nat.cast_sub hi, Nat.cast_one]
          ring_nf
        · intro x _ hx
          rw [ite_eq_right]
          intro h; exact hx (Fin.ext (by dsimp; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hi0 : i.val = 0 := by omega
        simp [hi0]
    have hp2 :
        (∑ x : Fin n, if i.val + 1 = x.val then
          Real.sqrt (2 / (N : ℝ)) * Real.sin (α * ((x : ℝ) + 1)) else 0) =
        Real.sqrt (2 / (N : ℝ)) *
          (if i.val + 1 < n then Real.sin (α * ((i : ℝ) + 2)) else 0) := by
      by_cases hi : i.val + 1 < n
      · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
        · dsimp
          simp only [ite_true, hi, Nat.cast_add, Nat.cast_one]
          ring_nf
        · intro x _ hx
          rw [ite_eq_right]
          intro h; exact hx (Fin.ext (by dsimp; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi, ite_false, mul_zero]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [ite_eq_right]
        intro h; exact hi (h ▸ x.isLt)
    rw [hp1, hp2]
    ring_nf
  have harg_eq : ∀ x : Fin n,
      Real.pi * ((j : ℝ) + 1) * ((x : ℝ) + 1) / (N : ℝ) = α * ((x : ℝ) + 1) := by
    intro x; dsimp [α]; ring
  simp_rw [harg_eq]
  rw [hleft]
  have h0 : (if 0 < i.val then Real.sin (α * (i : ℝ)) else 0) = Real.sin (α * (i : ℝ)) := by
    by_cases hi : 0 < i.val
    · simp [hi]
    · have hi0 : i.val = 0 := by omega
      simp [hi0]
  have htop : (if i.val + 1 < n then Real.sin (α * ((i : ℝ) + 2)) else 0) =
      Real.sin (α * ((i : ℝ) + 2)) := by
    by_cases hi : i.val + 1 < n
    · simp [hi]
    · have hin : i.val + 1 = n := by have := i.isLt; omega
      have hargN : α * ((i : ℝ) + 2) = ((j.val + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [α, N]
        have hin' : (i : ℝ) + 2 = (n : ℝ) + 1 := by
          exact_mod_cast (by omega : i.val + 2 = n + 1)
        rw [hin']
        push_cast
        field_simp [hNpos.ne']
      rw [ite_eq_right (fun h => hi h), hargN, Real.sin_nat_mul_pi]
  rw [h0, htop]
  have htrig : Real.sin (α * (i : ℝ)) + Real.sin (α * ((i : ℝ) + 2)) =
      Real.sin (α * ((i : ℝ) + 1)) * (2 * Real.cos α) := by
    have ha : α * ((i : ℝ) + 2) = α * ((i : ℝ) + 1) + α := by ring
    have hb : α * (i : ℝ) = α * ((i : ℝ) + 1) - α := by ring
    rw [ha, hb, Real.sin_add, Real.sin_sub]
    ring
  rw [htrig, mul_assoc]

private theorem adjMatrix_pathGraph_pow_eq (n : ℕ) (hn : 0 < n) (k : ℕ) :
    (SimpleGraph.pathGraph n).adjMatrix ℝ ^ k =
      pathOrthog n * Matrix.diagonal (fun j => (pathEig n j) ^ k) * (pathOrthog n)ᵀ := by
  have hVtV := pathOrthog_transpose_mul n hn
  have hVVt : pathOrthog n * (pathOrthog n)ᵀ = 1 := mul_eq_one_comm.mp hVtV
  have hA : (SimpleGraph.pathGraph n).adjMatrix ℝ =
      pathOrthog n * Matrix.diagonal (pathEig n) * (pathOrthog n)ᵀ := by
    rw [← adjMatrix_pathGraph_mul_pathOrthog, Matrix.mul_assoc, hVVt, Matrix.mul_one]
  induction k with
  | zero => simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hVVt]
  | succ r ih =>
    rw [pow_succ, ih, hA]
    have hmul : pathOrthog n * Matrix.diagonal (fun j => (pathEig n j) ^ r) * (pathOrthog n)ᵀ *
          (pathOrthog n * Matrix.diagonal (pathEig n) * (pathOrthog n)ᵀ) =
        pathOrthog n * (Matrix.diagonal (fun j => (pathEig n j) ^ r) *
          ((pathOrthog n)ᵀ * pathOrthog n) * Matrix.diagonal (pathEig n)) *
            (pathOrthog n)ᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hmul, hVtV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    simp [pow_succ]

/-- **Estrada index of the path.** The path $P_n$ on the vertices $0, \dots, n - 1$, in which
$i$ is adjacent to $i + 1$, has

$$EE(P_n) = \sum_{j=1}^{n} \exp\left(2 \cos \frac{\pi j}{n + 1}\right);$$

for $n = 0$ both sides are $0$.

Sources: [H. Deng, *A Proof of a Conjecture on the Estrada Index* (p. 599)][deng2009proof], for
the definition of $EE$; [A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*
(Section 1.4.4, p. 9)][brouwerhaemers2011spectra], for the adjacency eigenvalues
$2 \cos(\pi j/(n + 1))$, $j = 1, \dots, n$, of $P_n$. The formula is the definition evaluated at
these eigenvalues. -/
public theorem SimpleGraph.estradaIndex_pathGraph (n : ℕ) :
    estradaIndex (SimpleGraph.pathGraph n) =
      ∑ j ∈ Finset.range n,
        Real.exp (2 * Real.cos (Real.pi * ((j : ℝ) + 1) / ((n : ℝ) + 1))) := by
  rcases n with _ | m
  · simp [estradaIndex]
  · have hn : 0 < m + 1 := Nat.succ_pos m
    have hVtV := pathOrthog_transpose_mul (m + 1) hn
    have htrace : ∀ k : ℕ, ((SimpleGraph.pathGraph (m + 1)).adjMatrix ℝ ^ k).trace =
        ∑ j : Fin (m + 1), (pathEig (m + 1) j) ^ k := by
      intro k
      rw [adjMatrix_pathGraph_pow_eq (m + 1) hn k, Matrix.trace_mul_cycle, hVtV,
        Matrix.one_mul, Matrix.trace_diagonal]
    rw [estradaIndex_eq_of_trace_pow_eq _ (pathEig (m + 1)) htrace]
    dsimp [pathEig]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      Real.exp (2 * Real.cos (Real.pi * ((j : ℝ) + 1) / (((m + 1 : ℕ) : ℝ) + 1))))]

private theorem adjMatrix_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (a b : V) :
    0 ≤ (G.adjMatrix ℝ ^ k) a b := by
  induction k generalizing a b with
  | zero =>
    by_cases h : a = b <;> simp [h]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ (ih x b)
    by_cases hadj : G.Adj a x <;> simp [hadj]

private def pathGraph_revIso (n : ℕ) :
    SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n where
  toEquiv :=
    { toFun := fun i => ⟨n - 1 - i.val, by omega⟩
      invFun := fun i => ⟨n - 1 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by have := i.isLt; dsimp; omega)
      right_inv := fun i => Fin.ext (by have := i.isLt; dsimp; omega) }
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.pathGraph_adj]
    have ha := a.isLt
    have hb := b.isLt
    dsimp
    omega

private theorem pathGraph_closedWalk_zero_le (N : ℕ) [NeZero N] (u : Fin N) (k : ℕ) :
    Fintype.card { p : (SimpleGraph.pathGraph N).Walk 0 0 | p.length = k } ≤
      Fintype.card { p : (SimpleGraph.pathGraph N).Walk u u | p.length = k } := by
  have hN : 0 < N := Fin.pos u
  have hstep : ∀ (t : ℕ) (ht : 2 * t + 2 < N),
      Fintype.card { p : (SimpleGraph.pathGraph N).Walk ⟨t, by omega⟩ ⟨t, by omega⟩ |
          p.length = k } ≤
        Fintype.card
          { p : (SimpleGraph.pathGraph N).Walk ⟨t + 1, by omega⟩ ⟨t + 1, by omega⟩ |
          p.length = k } := by
    intro t ht
    have hdiff :
        ((SimpleGraph.pathGraph N).adjMatrix ℝ ^ k) ⟨t + 1, by omega⟩ ⟨t + 1, by omega⟩ -
          ((SimpleGraph.pathGraph N).adjMatrix ℝ ^ k) ⟨t, by omega⟩ ⟨t, by omega⟩ =
        ((SimpleGraph.pathGraph N).adjMatrix ℝ ^ k) ⟨0, hN⟩ ⟨2 * t + 2, ht⟩ := by
      have hmul : ∀ a b : Fin N,
          ((pathOrthog N * Matrix.diagonal fun j => pathEig N j ^ k) * (pathOrthog N)ᵀ) a b =
          ∑ j : Fin N, pathOrthog N a j * pathEig N j ^ k * pathOrthog N b j := by
        intro a b
        rw [Matrix.mul_apply]
        simp [Matrix.mul_diagonal]
      rw [adjMatrix_pathGraph_pow_eq N hN k, hmul, hmul, hmul]
      simp only [pathOrthog, Matrix.of_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      let C : ℝ := Real.sqrt (2 / ((N : ℝ) + 1))
      let θ : ℝ := Real.pi * ((j : ℝ) + 1) / ((N : ℝ) + 1)
      have ha : Real.pi * ((j : ℝ) + 1) * (((t + 1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) =
          ((t : ℝ) + 2) * θ := by dsimp [θ]; push_cast; ring
      have hb : Real.pi * ((j : ℝ) + 1) * ((t : ℝ) + 1) / ((N : ℝ) + 1) =
          ((t : ℝ) + 1) * θ := by dsimp [θ]; ring
      have hc : Real.pi * ((j : ℝ) + 1) * (((0 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) = θ := by
        dsimp [θ]; ring
      have hd : Real.pi * ((j : ℝ) + 1) * (((2 * t + 2 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) =
          (2 * (t : ℝ) + 3) * θ := by dsimp [θ]; push_cast; ring
      change (C * Real.sin (Real.pi * ((j : ℝ) + 1) * (((t + 1 : ℕ) : ℝ) + 1) /
            ((N : ℝ) + 1)) * (pathEig N j) ^ k) *
            (C * Real.sin (Real.pi * ((j : ℝ) + 1) * (((t + 1 : ℕ) : ℝ) + 1) /
            ((N : ℝ) + 1))) -
          (C * Real.sin (Real.pi * ((j : ℝ) + 1) * ((t : ℝ) + 1) / ((N : ℝ) + 1)) *
            (pathEig N j) ^ k) *
            (C * Real.sin (Real.pi * ((j : ℝ) + 1) * ((t : ℝ) + 1) / ((N : ℝ) + 1))) =
        (C * Real.sin (Real.pi * ((j : ℝ) + 1) * (((0 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) *
            (pathEig N j) ^ k) *
          (C * Real.sin (Real.pi * ((j : ℝ) + 1) * (((2 * t + 2 : ℕ) : ℝ) + 1) /
            ((N : ℝ) + 1)))
      rw [ha, hb, hc, hd]
      have htrig : Real.sin (((t : ℝ) + 2) * θ) ^ 2 - Real.sin (((t : ℝ) + 1) * θ) ^ 2 =
          Real.sin θ * Real.sin ((2 * (t : ℝ) + 3) * θ) := by
        have h1 : Real.cos (2 * (((t : ℝ) + 1) * θ)) =
            1 - 2 * Real.sin (((t : ℝ) + 1) * θ) ^ 2 := by
          rw [Real.cos_two_mul']
          have hsq := Real.sin_sq_add_cos_sq (((t : ℝ) + 1) * θ)
          linarith
        have h2 : Real.cos (2 * (((t : ℝ) + 2) * θ)) =
            1 - 2 * Real.sin (((t : ℝ) + 2) * θ) ^ 2 := by
          rw [Real.cos_two_mul']
          have hsq := Real.sin_sq_add_cos_sq (((t : ℝ) + 2) * θ)
          linarith
        have h3 : Real.cos (2 * (((t : ℝ) + 1) * θ)) - Real.cos (2 * (((t : ℝ) + 2) * θ)) =
            Real.cos ((2 * (t : ℝ) + 3) * θ - θ) -
              Real.cos ((2 * (t : ℝ) + 3) * θ + θ) := by
          congr 2 <;> ring
        rw [Real.cos_sub, Real.cos_add] at h3
        linarith
      calc
        _ = C ^ 2 * (pathEig N j) ^ k *
              (Real.sin (((t : ℝ) + 2) * θ) ^ 2 - Real.sin (((t : ℝ) + 1) * θ) ^ 2) := by ring
        _ = C ^ 2 * (pathEig N j) ^ k * (Real.sin θ * Real.sin ((2 * (t : ℝ) + 3) * θ)) := by
              rw [htrig]
        _ = _ := by ring
    have hnonneg :
        0 ≤ ((SimpleGraph.pathGraph N).adjMatrix ℝ ^ k) ⟨0, hN⟩ ⟨2 * t + 2, ht⟩ :=
      adjMatrix_pow_nonneg _ k _ _
    have hle : ((SimpleGraph.pathGraph N).adjMatrix ℝ ^ k) ⟨t, by omega⟩ ⟨t, by omega⟩ ≤
        ((SimpleGraph.pathGraph N).adjMatrix ℝ ^ k)
          ⟨t + 1, by omega⟩ ⟨t + 1, by omega⟩ := by
      linarith
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk,
      SimpleGraph.adjMatrix_pow_apply_eq_card_walk] at hle
    exact_mod_cast hle
  have hmono : ∀ t : ℕ, (ht : 2 * t < N) →
      Fintype.card { p : (SimpleGraph.pathGraph N).Walk 0 0 | p.length = k } ≤
        Fintype.card { p : (SimpleGraph.pathGraph N).Walk ⟨t, by omega⟩ ⟨t, by omega⟩ |
          p.length = k } := by
    intro t ht
    induction t with
    | zero =>
      have h0 : (0 : Fin N) = ⟨0, hN⟩ := Fin.ext rfl
      rw [← h0]
    | succ t ih =>
      exact (ih (by omega)).trans (hstep t (by omega))
  by_cases hu : 2 * u.val < N
  · have hu0 : (⟨u.val, u.isLt⟩ : Fin N) = u := Fin.ext rfl
    simpa [hu0] using hmono u.val hu
  · let u' : Fin N := ⟨N - 1 - u.val, by omega⟩
    have hu' : 2 * u'.val < N := by dsimp [u']; omega
    have hiso : Fintype.card { p : (SimpleGraph.pathGraph N).Walk u u | p.length = k } =
        Fintype.card { p : (SimpleGraph.pathGraph N).Walk u' u' | p.length = k } := by
      let e := pathGraph_revIso N
      have heu : e u = u' := Fin.ext (by simp [e, u', pathGraph_revIso])
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨p, hp⟩ => ⟨(p.map e.toHom).copy heu heu, by
            simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.length_copy,
              SimpleGraph.Walk.length_map] at hp ⊢
            exact hp⟩
          invFun := fun ⟨q, hq⟩ => ⟨(q.map e.symm.toHom).copy
              (by rw [← heu]; exact e.symm_apply_apply u)
              (by rw [← heu]; exact e.symm_apply_apply u), by
            simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.length_copy,
              SimpleGraph.Walk.length_map] at hq ⊢
            exact hq⟩
          left_inv := fun ⟨p, _⟩ => by
            ext1
            dsimp only
            refine walk_eq_of_length_eq_of_getVert_eq _ _ ?_ fun i _ => ?_
            · simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
            · simp only [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map]
              exact e.symm_apply_apply _
          right_inv := fun ⟨q, _⟩ => by
            ext1
            dsimp only
            refine walk_eq_of_length_eq_of_getVert_eq _ _ ?_ fun i _ => ?_
            · simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
            · simp only [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map]
              exact e.apply_symm_apply _ }
    rw [hiso]
    exact hmono u'.val hu'

end PathGraph

section StarExtremality

private theorem walk_coloring_parity {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (p : G.Walk u v) : c v = c u ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    have hne : c u ≠ c w := c.valid hadj
    have hfin : ∀ a b x : Fin 2, a ≠ b → (x = b ↔ x ≠ a) := by decide
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    rw [← ih, hfin (c u) (c w) (c v) hne, not_ne_iff]

private theorem walk_getVert_coloring {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (p : G.Walk u v) {i : ℕ} (hi : i ≤ p.length) :
    c (p.getVert i) = c u ↔ Even i := by
  induction p generalizing i with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil, Nat.le_zero] at hi
    subst hi
    simp
  | @cons u w v hadj q ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hne : c u ≠ c w := c.valid hadj
      have hfin : ∀ a b x : Fin 2, a ≠ b → (x = b ↔ x ≠ a) := by decide
      simp only [SimpleGraph.Walk.getVert_cons_succ, Nat.even_add_one]
      have hq := ih (by simpa using hi)
      rw [← hq, hfin (c u) (c w) (c (q.getVert i)) hne, not_ne_iff]

private theorem closedWalkCount_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    closedWalkCount G 0 = n := by
  unfold closedWalkCount
  have h1 : ∀ v : Fin n, Fintype.card { p : G.Walk v v | p.length = 0 } = 1 := by
    intro v
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨SimpleGraph.Walk.nil, rfl⟩, fun ⟨p, hp⟩ => Subtype.ext ?_⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  simp [h1]

private theorem closedWalkCount_eq_zero_of_coloring_odd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring (Fin 2))
    {k : ℕ} (hk : Odd k) : closedWalkCount G k = 0 := by
  unfold closedWalkCount
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨p, hp⟩ => ?_⟩
  have hev : Even k := hp ▸ (walk_coloring_parity c p).mp rfl
  exact (Nat.not_even_iff_odd.mpr hk) hev

private theorem closedWalkCount_starGraph_even {n : ℕ} (r : Fin n) (hn : 2 ≤ n)
    {m : ℕ} (hm : 1 ≤ m) :
    closedWalkCount (SimpleGraph.starGraph r) (2 * m) = 2 * (n - 1) ^ m := by
  have htr := starGraph_adjMatrix_pow_trace n r hn (2 * m)
  have hk0 : 2 * m ≠ 0 := by omega
  have hke : Even (2 * m) := even_two_mul m
  have hk2 : (2 * m) / 2 = m := by omega
  simp only [hk0, ite_false, hke, ite_true, hk2] at htr
  rw [trace_adjMatrix_pow_eq_closedWalkCount] at htr
  have hcast : (2 * ((n : ℝ) - 1) ^ m) = ((2 * (n - 1) ^ m : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  exact Nat.cast_injective (htr.trans hcast)

private noncomputable def walkEvenEdges {n m : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (c : T.Coloring (Fin 2)) (γ : Fin 2)
    (w : Σ v : { v : Fin n // c v = γ }, { p : T.Walk v.1 v.1 | p.length = 2 * m }) :
    Fin m → T.edgeFinset :=
  fun j =>
    ⟨s(w.2.1.getVert (2 * j.val), w.2.1.getVert (2 * j.val + 1)),
      T.mem_edgeFinset.mpr
        (w.2.1.adj_getVert_succ (by
          have hp := w.2.2
          simp only [Set.mem_ofPred_eq] at hp
          have hj := j.isLt
          omega))⟩

private theorem walkEvenEdges_injective {n m : ℕ} (hm : 1 ≤ m) (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (c : T.Coloring (Fin 2)) (γ : Fin 2) :
    Function.Injective (walkEvenEdges T c γ (m := m)) := by
  rintro ⟨⟨v₁, hv₁⟩, ⟨p₁, hp₁⟩⟩ ⟨⟨v₂, hv₂⟩, ⟨p₂, hp₂⟩⟩ h
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂
  have hpair : ∀ j : Fin m,
      p₁.getVert (2 * j.val) = p₂.getVert (2 * j.val) ∧
        p₁.getVert (2 * j.val + 1) = p₂.getVert (2 * j.val + 1) := by
    intro j
    have hj : walkEvenEdges T c γ ⟨⟨v₁, hv₁⟩, ⟨p₁, hp₁⟩⟩ j =
        walkEvenEdges T c γ ⟨⟨v₂, hv₂⟩, ⟨p₂, hp₂⟩⟩ j := congrFun h j
    have heq : s(p₁.getVert (2 * j.val), p₁.getVert (2 * j.val + 1)) =
        s(p₂.getVert (2 * j.val), p₂.getVert (2 * j.val + 1)) :=
      congrArg Subtype.val hj
    have h1_ev : c (p₁.getVert (2 * j.val)) = γ :=
      ((walk_getVert_coloring c p₁ (by omega)).mpr (even_two_mul j.val)).trans hv₁
    have h1_odd : c (p₁.getVert (2 * j.val + 1)) ≠ γ := fun hc =>
      (mt (walk_getVert_coloring c p₁ (by omega)).mp
        (Nat.not_even_iff_odd.mpr ⟨j.val, rfl⟩)) (hc.trans hv₁.symm)
    have h2_ev : c (p₂.getVert (2 * j.val)) = γ :=
      ((walk_getVert_coloring c p₂ (by omega)).mpr (even_two_mul j.val)).trans hv₂
    have h2_odd : c (p₂.getVert (2 * j.val + 1)) ≠ γ := fun hc =>
      (mt (walk_getVert_coloring c p₂ (by omega)).mp
        (Nat.not_even_iff_odd.mpr ⟨j.val, rfl⟩)) (hc.trans hv₂.symm)
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha, hb⟩
    · exfalso
      exact h2_odd (ha ▸ h1_ev)
  have hv : v₁ = v₂ := by
    have h0 := (hpair ⟨0, hm⟩).1
    simpa using h0
  subst hv
  have hget : ∀ i ≤ p₁.length, p₁.getVert i = p₂.getVert i := by
    intro i hi
    by_cases hilt : i < 2 * m
    · have hj := hpair ⟨i / 2, Nat.div_lt_of_lt_mul hilt⟩
      rcases Nat.even_or_odd i with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hdiv : (t + t) / 2 = t := by omega
        have hmul : 2 * t = t + t := by omega
        simpa [hdiv, hmul] using hj.1
      · have hdiv : (2 * t + 1) / 2 = t := by omega
        simpa [hdiv] using hj.2
    · rw [show i = p₁.length by omega, SimpleGraph.Walk.getVert_length,
        show p₁.length = p₂.length from hp₁.trans hp₂.symm, SimpleGraph.Walk.getVert_length]
  have hp : p₁ = p₂ :=
    walk_eq_of_length_eq_of_getVert_eq p₁ p₂ (hp₁.trans hp₂.symm) hget
  subst hp
  rfl

private theorem closedWalkCount_color_split {n : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (c : T.Coloring (Fin 2)) (k : ℕ) :
    closedWalkCount T k =
      Fintype.card (Σ v : { v : Fin n // c v = 0 }, { p : T.Walk v.1 v.1 | p.length = k }) +
      Fintype.card (Σ v : { v : Fin n // c v = 1 }, { p : T.Walk v.1 v.1 | p.length = k }) := by
  unfold closedWalkCount
  simp only [Fintype.card_sigma]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin n => c v = 0)]
  congr 1
  · exact Finset.sum_subtype (Finset.univ.filter fun v : Fin n => c v = 0)
      (p := fun v : Fin n => c v = 0) (fun _ => by simp)
      (fun v => Fintype.card { p : T.Walk v v | p.length = k })
  · have hf : Finset.univ.filter (fun v : Fin n => ¬ c v = 0) =
        Finset.univ.filter (fun v : Fin n => c v = 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      have hlt := (c v).isLt
      omega
    rw [hf]
    exact Finset.sum_subtype (Finset.univ.filter fun v : Fin n => c v = 1)
      (p := fun v : Fin n => c v = 1) (fun _ => by simp)
      (fun v => Fintype.card { p : T.Walk v v | p.length = k })

private theorem closedWalkCount_color_split_any {n : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (c : T.Coloring (Fin 2)) (k : ℕ) (γ : Fin 2) :
    closedWalkCount T k =
      Fintype.card (Σ v : { v : Fin n // c v = γ }, { p : T.Walk v.1 v.1 | p.length = k }) +
      Fintype.card (Σ v : { v : Fin n // c v = γ + 1 },
        { p : T.Walk v.1 v.1 | p.length = k }) := by
  have hγ : γ = 0 ∨ γ = 1 := by
    simp only [Fin.ext_iff]
    have hlt := γ.isLt
    omega
  rcases hγ with rfl | rfl
  · exact closedWalkCount_color_split T c k
  · have h11 : (1 : Fin 2) + 1 = 0 := rfl
    rw [h11, add_comm]
    exact closedWalkCount_color_split T c k

private theorem closedWalkCount_isTree_le_starGraph {n : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (hT : T.IsTree) (r : Fin n) (k : ℕ) :
    closedWalkCount T k ≤ closedWalkCount (SimpleGraph.starGraph r) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [closedWalkCount_zero, closedWalkCount_zero]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hkodd
  · rw [← two_mul]
    have hm : 1 ≤ m := by omega
    by_cases hn : n ≤ 1
    · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
      have hnil : ∀ {G : SimpleGraph (Fin n)} {v : Fin n} (p : G.Walk v v),
          p.length = 2 * m → False := by
        intro G v p hp
        cases p with
        | nil => simp at hp; omega
        | cons hadj _ => exact G.ne_of_adj hadj (Subsingleton.elim _ _)
      have hT0 : closedWalkCount T (2 * m) = 0 := by
        unfold closedWalkCount
        refine Finset.sum_eq_zero fun v _ =>
          Fintype.card_eq_zero_iff.mpr ⟨fun ⟨p, hp⟩ => hnil p hp⟩
      rw [hT0]
      exact Nat.zero_le _
    · have hn2 : 2 ≤ n := by omega
      rw [closedWalkCount_starGraph_even r hn2 hm]
      let c := hT.coloringTwo
      rw [closedWalkCount_color_split T c (2 * m)]
      have hle : ∀ γ : Fin 2,
          Fintype.card (Σ v : { v : Fin n // c v = γ },
            { p : T.Walk v.1 v.1 | p.length = 2 * m }) ≤ (n - 1) ^ m := by
        intro γ
        have hinj := walkEvenEdges_injective (m := m) hm T c γ
        have hcard := Fintype.card_le_of_injective _ hinj
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hcard
        have hed : T.edgeFinset.card = n - 1 := by
          have := hT.card_edgeFinset
          rw [Fintype.card_fin] at this
          omega
        rwa [hed] at hcard
      have h0 := hle (0 : Fin 2)
      have h1 := hle (1 : Fin 2)
      omega
  · rw [closedWalkCount_eq_zero_of_coloring_odd hT.coloringTwo hkodd,
      closedWalkCount_eq_zero_of_coloring_odd (SimpleGraph.isTree_starGraph r).coloringTwo hkodd]

private theorem exists_path_three_of_isTree_not_star {n : ℕ} (hn : 4 ≤ n)
    (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (hnot : ¬ ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) :
    ∃ x₀ x₁ x₂ x₃ : Fin n,
      T.Adj x₀ x₁ ∧ T.Adj x₁ x₂ ∧ T.Adj x₂ x₃ ∧
        x₀ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₀ ≠ x₃ := by
  classical
  have hnot_univ : ∀ c : Fin n, ¬ T.IsUniversal c := by
    intro c hc
    have hEq := SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three hc
      hT.isAcyclic.cliqueFree_three
    exact hnot ⟨c, ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := by simp [hEq] }⟩⟩
  have hx : ∃ x : Fin n, 2 ≤ T.degree x := by
    by_contra! hlt
    have hsum : ∑ v : Fin n, T.degree v ≤ n := by
      calc
        ∑ v : Fin n, T.degree v ≤ ∑ _v : Fin n, 1 := Finset.sum_le_sum fun v _ => by
          have := hlt v; omega
        _ = n := by simp
    have hdeg := T.sum_degrees_eq_twice_card_edges
    have hed := hT.card_edgeFinset
    rw [Fintype.card_fin] at hed
    omega
  obtain ⟨x, hxdeg⟩ := hx
  have hnu : ∃ y : Fin n, x ≠ y ∧ ¬ T.Adj x y := by
    by_contra! h
    exact hnot_univ x fun y hy => h y hy
  obtain ⟨y, hxy, hnotadj⟩ := hnu
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath x y
  have hlen2 : 2 ≤ p.length := by
    by_contra! hlt
    rcases (by omega : p.length = 0 ∨ p.length = 1) with hp0 | hp1
    · exact hxy (p.eq_of_length_eq_zero hp0)
    · have hadj : T.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      rw [SimpleGraph.Walk.getVert_zero,
        show p.getVert 1 = y from by rw [← hp1, SimpleGraph.Walk.getVert_length]] at hadj
      exact hnotadj hadj
  by_cases hlen3 : 3 ≤ p.length
  · refine ⟨p.getVert 0, p.getVert 1, p.getVert 2, p.getVert 3,
      p.adj_getVert_succ (by omega), p.adj_getVert_succ (by omega), p.adj_getVert_succ (by omega),
      ?_, ?_, ?_⟩
    · intro h
      have hinj := hp.getVert_injOn (show (0 : ℕ) ≤ p.length by omega)
        (show 2 ≤ p.length by omega) h
      omega
    · intro h
      have hinj := hp.getVert_injOn (show (1 : ℕ) ≤ p.length by omega)
        (show 3 ≤ p.length by omega) h
      omega
    · intro h
      have hinj := hp.getVert_injOn (show (0 : ℕ) ≤ p.length by omega)
        (show 3 ≤ p.length by omega) h
      omega
  · have hlen_eq : p.length = 2 := by omega
    let z := p.getVert 1
    have hxz : T.Adj x z := by
      simpa [z] using p.adj_getVert_succ (by omega : 0 < p.length)
    have hzy : T.Adj z y := by
      have h := p.adj_getVert_succ (by omega : 1 < p.length)
      simpa [z, show p.getVert 2 = y from hlen_eq ▸ p.getVert_length] using h
    have hzmem : z ∈ T.neighborFinset x := (T.mem_neighborFinset x z).mpr hxz
    have hcard : 1 < (T.neighborFinset x).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨w, hwmem, hwne⟩ := Finset.exists_mem_ne hcard z
    have hwx : T.Adj w x := ((T.mem_neighborFinset x w).mp hwmem).symm
    have hwy : w ≠ y := fun h => hnotadj (h ▸ hwx.symm)
    exact ⟨w, x, z, y, hwx, hxz, hzy, hwne, hxy, hwy⟩

private theorem estradaIndex_le_starGraph {n : ℕ} (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (hT : T.IsTree) (r : Fin n) :
    estradaIndex T ≤ estradaIndex (SimpleGraph.starGraph r) :=
  estradaIndex_le_of_closedWalkCount_le (closedWalkCount_isTree_le_starGraph T hT r)

private theorem estradaIndex_lt_starGraph_of_not_iso {n : ℕ} (hn : 4 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) (r : Fin n)
    (hnot : ¬ ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) :
    estradaIndex T < estradaIndex (SimpleGraph.starGraph r) := by
  obtain ⟨x₀, x₁, x₂, x₃, h01, h12, h23, h02, h13, h03⟩ :=
    exists_path_three_of_isTree_not_star hn T hT hnot
  have hnot30 : ¬ T.Adj x₃ x₀ := by
    intro h30
    let p3 : T.Walk x₀ x₃ := .cons h01 (.cons h12 (.cons h23 .nil))
    have hp3 : p3.IsPath := by
      simp [p3, SimpleGraph.Walk.cons_isPath_iff, h01.ne, h02, h03, h12.ne, h13, h23.ne]
    let p1 : T.Walk x₀ x₃ := .cons h30.symm .nil
    have hp1 : p1.IsPath := SimpleGraph.Walk.IsPath.of_adj h30.symm
    have heq := congrArg (fun q : T.Path x₀ x₃ => q.val.length)
      ((hT.isAcyclic.subsingleton_path x₀ x₃).elim ⟨p3, hp3⟩ ⟨p1, hp1⟩)
    simp [p3, p1] at heq
  let c := hT.coloringTwo
  let γ := c x₀
  let bad : Fin 2 → T.edgeFinset :=
    ![⟨s(x₀, x₁), T.mem_edgeFinset.mpr h01⟩, ⟨s(x₂, x₃), T.mem_edgeFinset.mpr h23⟩]
  have hmiss : bad ∉ Set.range (walkEvenEdges T c γ (m := 2)) := by
    rintro ⟨⟨⟨v, hv⟩, ⟨p, hp⟩⟩, h⟩
    simp only [Set.mem_ofPred_eq] at hp
    have he0 : s(p.getVert 0, p.getVert 1) = s(x₀, x₁) :=
      congrArg Subtype.val (congrFun h 0)
    have he1 : s(p.getVert 2, p.getVert 3) = s(x₂, x₃) :=
      congrArg Subtype.val (congrFun h 1)
    have hc1 : c x₁ ≠ γ := (c.valid h01).symm
    have hc2 : c x₂ = γ := by
      have hne : c x₁ ≠ c x₂ := c.valid h12
      change c x₁ ≠ c x₀ at hc1
      simp only [Fin.ext_iff] at hc1 hne ⊢
      have h0 := (c x₀).isLt; have h1 := (c x₁).isLt; have h2 := (c x₂).isLt
      omega
    have hc3 : c x₃ ≠ γ := by
      rw [← hc2]
      exact (c.valid h23).symm
    have hp0 : p.getVert 0 = x₀ := by
      have h0 : c (p.getVert 0) = γ := by simpa using hv
      rcases Sym2.eq_iff.mp he0 with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact ha
      · exfalso; exact hc1 (ha ▸ h0)
    have hp3 : p.getVert 3 = x₃ := by
      have h2 : c (p.getVert 2) = γ :=
        ((walk_getVert_coloring c p (by omega)).mpr ⟨1, rfl⟩).trans hv
      rcases Sym2.eq_iff.mp he1 with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact hb
      · exfalso; exact hc3 (ha ▸ h2)
    have hadj34 : T.Adj (p.getVert 3) (p.getVert 4) := p.adj_getVert_succ (by omega)
    have hp4len : p.length = 4 := hp
    have hp4 : p.getVert 4 = x₀ := by
      rw [← hp4len, SimpleGraph.Walk.getVert_length, ← p.getVert_zero]
      exact hp0
    rw [hp3, hp4] at hadj34
    exact hnot30 hadj34
  have hinj0 := walkEvenEdges_injective (m := 2) (by omega) T c γ
  have hlt0 : Fintype.card (Σ v : { v : Fin n // c v = γ },
      { p : T.Walk v.1 v.1 | p.length = 4 }) < (n - 1) ^ 2 := by
    have hlt := Fintype.card_lt_of_injective_of_notMem _ hinj0 hmiss
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hlt
    have hed : T.edgeFinset.card = n - 1 := by
      have := hT.card_edgeFinset
      rw [Fintype.card_fin] at this
      omega
    rwa [hed] at hlt
  have hle1 : Fintype.card (Σ v : { v : Fin n // c v = γ + 1 },
      { p : T.Walk v.1 v.1 | p.length = 4 }) ≤ (n - 1) ^ 2 := by
    have hinj1 := walkEvenEdges_injective (m := 2) (by omega) T c (γ + 1)
    have hle := Fintype.card_le_of_injective _ hinj1
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hle
    have hed : T.edgeFinset.card = n - 1 := by
      have := hT.card_edgeFinset
      rw [Fintype.card_fin] at this
      omega
    rwa [hed] at hle
  have hsplit : closedWalkCount T 4 =
      Fintype.card (Σ v : { v : Fin n // c v = γ },
        { p : T.Walk v.1 v.1 | p.length = 4 }) +
      Fintype.card (Σ v : { v : Fin n // c v = γ + 1 },
        { p : T.Walk v.1 v.1 | p.length = 4 }) :=
    closedWalkCount_color_split_any T c 4 γ
  have hlt4 : closedWalkCount T 4 < closedWalkCount (SimpleGraph.starGraph r) 4 := by
    have hstar4 : closedWalkCount (SimpleGraph.starGraph r) 4 = 2 * (n - 1) ^ 2 := by
      simpa using closedWalkCount_starGraph_even r (by omega : 2 ≤ n) (by omega : 1 ≤ 2)
    rw [hsplit, hstar4]
    omega
  exact estradaIndex_lt_of_closedWalkCount_le
    (closedWalkCount_isTree_le_starGraph T hT r) hlt4

end StarExtremality

section PathExtremality

open scoped BigOperators

private def walkOfPathFn {V : Type*} {G : SimpleGraph V} :
    ∀ {b : ℕ} (p : Fin (b + 1) → V),
      (∀ i : Fin b, G.Adj (p i.castSucc) (p i.succ)) →
      G.Walk (p 0) (p ⟨b, Nat.lt_succ_self b⟩)
  | 0, _, _ => .nil
  | b + 1, p, hp =>
    have hcast : Fin.castSucc (0 : Fin (b + 1)) = (0 : Fin (b + 2)) := Fin.ext rfl
    have h0 : G.Adj (p 0) (p (Fin.succ 0)) := hcast ▸ hp 0
    .cons h0 (walkOfPathFn (fun i => p i.succ) fun i => hp i.succ)

private theorem walkOfPathFn_length {V : Type*} {G : SimpleGraph V} :
    ∀ {b : ℕ} (p : Fin (b + 1) → V) (hp : ∀ i : Fin b, G.Adj (p i.castSucc) (p i.succ)),
      (walkOfPathFn p hp).length = b
  | 0, _, _ => rfl
  | b + 1, p, hp => by
    rw [walkOfPathFn, SimpleGraph.Walk.length_cons,
      walkOfPathFn_length (fun i => p i.succ) fun i => hp i.succ]

private theorem walkOfPathFn_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {b : ℕ} (p : Fin (b + 1) → V) (hp : ∀ i : Fin b, G.Adj (p i.castSucc) (p i.succ))
      (j : ℕ) (hj : j ≤ b),
      (walkOfPathFn p hp).getVert j = p ⟨j, Nat.lt_succ_of_le hj⟩
  | 0, p, _, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  | b + 1, p, hp, j, hj => by
    cases j with
    | zero => rfl
    | succ j =>
      rw [walkOfPathFn, SimpleGraph.Walk.getVert_cons_succ,
        walkOfPathFn_getVert (fun i => p i.succ) (fun i => hp i.succ) j (by omega)]
      rfl

private abbrev ClosedLoop {V : Type*} (G : SimpleGraph V) (k : ℕ) [NeZero k] :=
  { f : Fin k → V // ∀ i : Fin k, G.Adj (f i) (f (i + 1)) }

private def closedLoopToWalk {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (f : ClosedLoop G k) :
    { p : G.Walk (f.1 ⟨0, NeZero.pos k⟩) (f.1 ⟨0, NeZero.pos k⟩) // p.length = k } :=
  have hk : 0 < k := NeZero.pos k
  let p : Fin (k + 1) → V := fun i =>
    if hi : i.val < k then f.1 ⟨i.val, hi⟩ else f.1 ⟨0, hk⟩
  have hp_adj : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ) := by
    intro i
    dsimp only [p]
    have hi1 : i.val < k := i.isLt
    by_cases hi2 : i.val + 1 < k
    · simp only [Fin.val_castSucc, hi1, ↓reduceDIte, Fin.val_succ, hi2]
      have hsucc : i + 1 = ⟨i.val + 1, hi2⟩ :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hi2])
      have h := f.2 i
      rwa [hsucc] at h
    · have hik : i.val + 1 = k := by omega
      simp only [Fin.val_castSucc, hi1, ↓reduceDIte, Fin.val_succ, hi2]
      have hsucc : i + 1 = ⟨0, hk⟩ := Fin.ext (by simp [Fin.val_add, hik])
      have h := f.2 i
      rwa [hsucc] at h
  have hp0 : p 0 = f.1 ⟨0, hk⟩ := by simp only [p, Fin.val_zero, hk, ↓reduceDIte]
  have hpk : p ⟨k, Nat.lt_succ_self k⟩ = f.1 ⟨0, hk⟩ := by
    simp only [p, lt_self_iff_false, ↓reduceDIte]
  ⟨(walkOfPathFn p hp_adj).copy hp0 hpk, by
    rw [SimpleGraph.Walk.length_copy, walkOfPathFn_length]⟩

private theorem closedLoopToWalk_getVert {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (f : ClosedLoop G k) (j : ℕ) (hj : j ≤ k) :
    (closedLoopToWalk f).1.getVert j =
      if h : j < k then f.1 ⟨j, h⟩ else f.1 ⟨0, NeZero.pos k⟩ := by
  dsimp only [closedLoopToWalk]
  rw [SimpleGraph.Walk.getVert_copy, walkOfPathFn_getVert _ _ j hj]

private def closedLoopEquivWalk {V : Type*} (G : SimpleGraph V) (k : ℕ) [NeZero k] :
    ClosedLoop G k ≃ Σ v : V, { p : G.Walk v v | p.length = k } where
  toFun f := ⟨f.1 ⟨0, NeZero.pos k⟩, ⟨(closedLoopToWalk f).1, (closedLoopToWalk f).2⟩⟩
  invFun := fun ⟨v, ⟨p, hp⟩⟩ =>
    have hplen : p.length = k := hp
    ⟨fun i => p.getVert i.val, fun i => by
      by_cases hi : i.val + 1 < k
      · have hsucc : i + 1 = ⟨i.val + 1, hi⟩ :=
          Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hi])
        rw [hsucc]
        exact p.adj_getVert_succ (by omega)
      · have hik : i.val + 1 = k := by have := i.isLt; omega
        have hsucc : i + 1 = ⟨0, NeZero.pos k⟩ := Fin.ext (by simp [Fin.val_add, hik])
        rw [hsucc]
        change G.Adj (p.getVert i.val) (p.getVert 0)
        have hadj := p.adj_getVert_succ (by omega : i.val < p.length)
        have h0 : p.getVert 0 = v := p.getVert_zero
        have hl : p.getVert (i.val + 1) = v := by
          rw [hik, ← hplen, SimpleGraph.Walk.getVert_length]
        have heq : p.getVert (i.val + 1) = p.getVert 0 := hl.trans h0.symm
        rw [← heq]
        exact hadj⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    dsimp only
    rw [closedLoopToWalk_getVert f i.val i.isLt.le]
    simp [i.isLt]
  right_inv := fun ⟨v, ⟨p, hp⟩⟩ => by
    have hplen : p.length = k := hp
    cases p with
    | nil => simp at hplen; exact absurd hplen.symm (NeZero.ne k)
    | @cons _ w _ hadj q =>
      dsimp only
      congr 1
      ext1
      refine walk_eq_of_length_eq_of_getVert_eq _ _ ?_ fun j hj => ?_
      · exact (closedLoopToWalk _).2.trans hplen.symm
      · have hj' : j ≤ k := by rw [(closedLoopToWalk _).2] at hj; exact hj
        rw [closedLoopToWalk_getVert _ j hj']
        by_cases hjk : j < k
        · simp only [hjk, ↓reduceDIte]
          rfl
        · have hj_eq : j = k := by omega
          subst hj_eq
          simp only [lt_self_iff_false, ↓reduceDIte]
          calc
            (SimpleGraph.Walk.cons hadj q).getVert 0 = v := SimpleGraph.Walk.getVert_zero _
            _ = (SimpleGraph.Walk.cons hadj q).getVert (SimpleGraph.Walk.cons hadj q).length :=
              (SimpleGraph.Walk.getVert_length _).symm
            _ = (SimpleGraph.Walk.cons hadj q).getVert j := by rw [hplen]

private theorem closedWalkCount_eq_card_closedLoop {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) [NeZero k]
    [Fintype (ClosedLoop G k)] :
    closedWalkCount G k = Fintype.card (ClosedLoop G k) := by
  unfold closedWalkCount
  rw [← Fintype.card_sigma]
  exact (Fintype.card_congr (closedLoopEquivWalk G k)).symm

private abbrev GlueVert {V : Type*} (x : V) (N : ℕ) := { v : V // v ≠ x } ⊕ Fin N

private def glueAdj {V : Type*} (H : SimpleGraph V) (x : V) (N : ℕ) (u : Fin N) :
    GlueVert x N → GlueVert x N → Prop
  | .inl a, .inl b => H.Adj a.1 b.1
  | .inr i, .inr j => (SimpleGraph.pathGraph N).Adj i j
  | .inl a, .inr i => H.Adj a.1 x ∧ i = u
  | .inr i, .inl b => i = u ∧ H.Adj x b.1

private def glueGraph {V : Type*} (H : SimpleGraph V) (x : V) (N : ℕ) (u : Fin N) :
    SimpleGraph (GlueVert x N) where
  Adj := glueAdj H x N u
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact h.symm
    · exact ⟨h.2, h.1.symm⟩
    · exact ⟨h.2.symm, h.1⟩
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | i) h
    · exact H.ne_of_adj h rfl
    · exact (SimpleGraph.pathGraph N).ne_of_adj h rfl⟩

private instance instDecidableRelGlueGraphAdj {V : Type*} (H : SimpleGraph V)
    [DecidableRel H.Adj] (x : V) (N : ℕ) (u : Fin N) :
    DecidableRel (glueGraph H x N u).Adj := by
  rintro (a | i) (b | j) <;> dsimp [glueGraph, glueAdj] <;> infer_instance

private def glueGetLeft {V : Type*} {x : V} {N : ℕ} :
    ∀ y : GlueVert x N, y.isLeft = true → { v : V // v ≠ x }
  | .inl a, _ => a
  | .inr _, h => False.elim (Bool.noConfusion h)

private def glueGetRight {V : Type*} {x : V} {N : ℕ} :
    ∀ y : GlueVert x N, y.isLeft = false → Fin N
  | .inr i, _ => i
  | .inl _, h => False.elim (Bool.noConfusion h)

private theorem glueGetLeft_eq {V : Type*} {x : V} {N : ℕ} {y : GlueVert x N}
    (hy : y.isLeft = true) : Sum.inl (glueGetLeft y hy) = y := by
  cases y with
  | inl a => rfl
  | inr _ => exact False.elim (Bool.noConfusion hy)

private theorem glueGetRight_eq {V : Type*} {x : V} {N : ℕ} {y : GlueVert x N}
    (hy : y.isLeft = false) : Sum.inr (glueGetRight y hy) = y := by
  cases y with
  | inl _ => exact False.elim (Bool.noConfusion hy)
  | inr i => rfl

private abbrev MixedLoop {V : Type*} (H : SimpleGraph V) (x : V) (N : ℕ) (u : Fin N)
    (k : ℕ) [NeZero k] :=
  { f : ClosedLoop (glueGraph H x N u) k //
    (∃ t : Fin k, (f.1 t).isLeft = true) ∧ (∃ t : Fin k, (f.1 t).isLeft = false) }

private def closedLoopGlueSplit {V : Type*} (H : SimpleGraph V) (x : V) (N : ℕ) (u : Fin N)
    (k : ℕ) [NeZero k] :
    ClosedLoop (glueGraph H x N u) k ≃
      ClosedLoop (H.induce { v : V | v ≠ x }) k ⊕
        ClosedLoop (SimpleGraph.pathGraph N) k ⊕
        MixedLoop H x N u k where
  toFun f :=
    if hl : ∀ t : Fin k, (f.1 t).isLeft = true then
      .inl ⟨fun t => glueGetLeft (f.1 t) (hl t), fun t => by
        have h := f.2 t
        rw [← glueGetLeft_eq (hl t), ← glueGetLeft_eq (hl (t + 1))] at h
        exact h⟩
    else if hr : ∀ t : Fin k, (f.1 t).isLeft = false then
      .inr (.inl ⟨fun t => glueGetRight (f.1 t) (hr t), fun t => by
        have h := f.2 t
        rw [← glueGetRight_eq (hr t), ← glueGetRight_eq (hr (t + 1))] at h
        exact h⟩)
    else
      .inr (.inr ⟨f, by
        constructor
        · by_contra! h
          exact hr fun t => by cases ht : (f.1 t).isLeft <;> simp_all
        · by_contra! h
          exact hl fun t => by cases ht : (f.1 t).isLeft <;> simp_all⟩)
  invFun
    | .inl f => ⟨fun t => .inl (f.1 t), fun t => f.2 t⟩
    | .inr (.inl f) => ⟨fun t => .inr (f.1 t), fun t => f.2 t⟩
    | .inr (.inr f) => f.1
  left_inv f := by
    dsimp only
    split_ifs with hl hr
    · apply Subtype.ext; funext t; exact glueGetLeft_eq (hl t)
    · apply Subtype.ext; funext t; exact glueGetRight_eq (hr t)
    · rfl
  right_inv
    | .inl f => by
      have hl : ∀ t : Fin k, (Sum.inl (f.1 t) : GlueVert x N).isLeft = true := fun _ => rfl
      dsimp only
      split_ifs
      rfl
    | .inr (.inl f) => by
      have hl : ¬ ∀ t : Fin k, (Sum.inr (f.1 t) : GlueVert x N).isLeft = true := by
        intro h; have := h 0; simp at this
      have hr : ∀ t : Fin k, (Sum.inr (f.1 t) : GlueVert x N).isLeft = false := fun _ => rfl
      dsimp only
      split_ifs
      rfl
    | .inr (.inr ⟨f, ⟨⟨tL, htL⟩, ⟨tR, htR⟩⟩⟩) => by
      have hl : ¬ ∀ t : Fin k, (f.1 t).isLeft = true := fun h => by
        have := h tR; simp_all
      have hr : ¬ ∀ t : Fin k, (f.1 t).isLeft = false := fun h => by
        have := h tL; simp_all
      dsimp only
      split_ifs
      rfl

private def transFinset {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ} {u : Fin N}
    {k : ℕ} [NeZero k] (f : ClosedLoop (glueGraph H x N u) k) : Finset (Fin k) :=
  Finset.univ.filter fun t : Fin k => (f.1 t).isLeft = true ∧ (f.1 (t - 1)).isLeft = false

private theorem transFinset_nonempty {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ}
    {u : Fin N} {k : ℕ} [NeZero k] (g : MixedLoop H x N u k) :
    (transFinset g.1).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hk : 0 < k := NeZero.pos k
  obtain ⟨⟨tL, htL⟩, ⟨tR, htR⟩⟩ := g.2
  have hfalse : ∀ m : ℕ,
      (g.1.1 (tR + ⟨m % k, Nat.mod_lt m hk⟩)).isLeft = false := by
    intro m
    induction m with
    | zero => simpa using htR
    | succ m ih =>
      by_contra hnot
      have htrue :
          (g.1.1 (tR + ⟨(m + 1) % k, Nat.mod_lt (m + 1) hk⟩)).isLeft = true := by
        cases h : (g.1.1 (tR + ⟨(m + 1) % k, Nat.mod_lt (m + 1) hk⟩)).isLeft <;> simp_all
      have hsucc : (⟨(m + 1) % k, Nat.mod_lt (m + 1) hk⟩ : Fin k) =
          ⟨m % k, Nat.mod_lt m hk⟩ + 1 :=
        Fin.ext (by simp [Fin.val_add, Nat.add_mod])
      have hmem : tR + ⟨(m + 1) % k, Nat.mod_lt (m + 1) hk⟩ ∈ transFinset g.1 := by
        rw [transFinset, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, htrue, ?_⟩
        have hsub : tR + (⟨m % k, Nat.mod_lt m hk⟩ + 1 : Fin k) - 1 =
            tR + ⟨m % k, Nat.mod_lt m hk⟩ := by abel
        rw [hsucc, hsub]
        exact ih
      rw [hne] at hmem
      exact Finset.notMem_empty _ hmem
  have hm := hfalse (tL - tR).val
  have hcast : (⟨(tL - tR).val % k, Nat.mod_lt _ hk⟩ : Fin k) = tL - tR :=
    Fin.ext (Nat.mod_eq_of_lt (tL - tR).isLt)
  have heq : tR + (⟨(tL - tR).val % k, Nat.mod_lt _ hk⟩ : Fin k) = tL := by
    rw [hcast]
    abel
  rw [heq, htL] at hm
  simp at hm

private def rotLoop {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k] (s : Fin k)
    (f : ClosedLoop G k) : ClosedLoop G k :=
  ⟨fun i => f.1 (i + s), fun i => by
    dsimp only
    have h := f.2 (i + s)
    have heq : i + s + 1 = i + 1 + s := by abel
    rwa [← heq]⟩

private theorem mem_transFinset_rotLoop {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ}
    {u : Fin N} {k : ℕ} [NeZero k] (s t : Fin k) (f : ClosedLoop (glueGraph H x N u) k) :
    t ∈ transFinset (rotLoop s f) ↔ t + s ∈ transFinset f := by
  rw [transFinset, Finset.mem_filter, transFinset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, rotLoop]
  have hsub : t - 1 + s = t + s - 1 := by abel
  rw [hsub]

private abbrev LaunchedLoop {V : Type*} (H : SimpleGraph V) (x : V) (N : ℕ) (u : Fin N)
    (k : ℕ) [NeZero k] :=
  { f : ClosedLoop (glueGraph H x N u) k //
    (f.1 0).isLeft = true ∧ (f.1 (-1)).isLeft = false }

private def firstBlockLen {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ} {u : Fin N}
    {k : ℕ} [NeZero k] (f' : LaunchedLoop H x N u k) : ℕ :=
  let other := (transFinset f'.1).erase 0
  if h : other.Nonempty then (other.min' h).val else k

private theorem firstBlockLen_bounds {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ}
    {u : Fin N} {k : ℕ} [NeZero k] (f' : LaunchedLoop H x N u k) :
    2 ≤ firstBlockLen f' ∧ firstBlockLen f' ≤ k := by
  obtain ⟨h0, hm1⟩ := f'.2
  dsimp only [firstBlockLen]
  split_ifs with hne
  · let m := ((transFinset f'.1).erase 0).min' hne
    have hm_mem : m ∈ (transFinset f'.1).erase 0 := Finset.min'_mem _ hne
    rw [Finset.mem_erase] at hm_mem
    have hm_trans := hm_mem.2
    rw [transFinset, Finset.mem_filter] at hm_trans
    have hm_ne0 : m ≠ 0 := hm_mem.1
    have hm_pos : 1 ≤ m.val := by
      rcases Nat.eq_zero_or_pos m.val with hm0 | hpos
      · exfalso; exact hm_ne0 (Fin.ext hm0)
      · exact hpos
    have hm_ne1 : m.val ≠ 1 := by
      intro hm1_eq
      have hm_lt : m.val < k := m.isLt
      have h1_lt : 1 < k := by omega
      have hm1_fin : m = 1 := Fin.ext (by simp [hm1_eq, Nat.mod_eq_of_lt h1_lt])
      rw [hm1_fin, sub_self, h0] at hm_trans
      simp at hm_trans
    have hm_lt : m.val < k := m.isLt
    change 2 ≤ m.val ∧ m.val ≤ k
    omega
  · have hk : 0 < k := NeZero.pos k
    have hk_ne1 : k ≠ 1 := by
      intro hk1
      subst hk1
      have h0eq : (0 : Fin 1) = (-1 : Fin 1) := Subsingleton.elim _ _
      have htrue : (f'.1.1 (-1)).isLeft = true :=
        (congrArg (fun j : Fin 1 => (f'.1.1 j).isLeft) h0eq).symm.trans h0
      rw [htrue] at hm1
      exact Bool.noConfusion hm1
    omega

private theorem mem_transFinset_of_firstBlockLen_lt {V : Type*} {H : SimpleGraph V} {x : V}
    {N : ℕ} {u : Fin N} {k : ℕ} [NeZero k] (f' : LaunchedLoop H x N u k)
    (hr : firstBlockLen f' < k) :
    (⟨firstBlockLen f', hr⟩ : Fin k) ∈ transFinset f'.1 := by
  dsimp only [firstBlockLen] at hr ⊢
  by_cases hne : ((transFinset f'.1).erase 0).Nonempty
  · have hmem := Finset.min'_mem _ hne
    rw [Finset.mem_erase] at hmem
    have hfin : (⟨if h : ((transFinset f'.1).erase 0).Nonempty then
        (((transFinset f'.1).erase 0).min' h).val else k, hr⟩ : Fin k) =
        ((transFinset f'.1).erase 0).min' hne := by
      ext; simp [hne]
    rw [hfin]
    exact hmem.2
  · exfalso; simp [hne] at hr

private theorem firstBlockLen_min {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ} {u : Fin N}
    {k : ℕ} [NeZero k] (f' : LaunchedLoop H x N u k) {j : Fin k} (hj0 : j ≠ 0)
    (hjt : j ∈ transFinset f'.1) :
    firstBlockLen f' ≤ j.val := by
  dsimp only [firstBlockLen]
  split_ifs with hne
  · have hj_er : j ∈ (transFinset f'.1).erase 0 := Finset.mem_erase.mpr ⟨hj0, hjt⟩
    exact Fin.val_le_of_le (Finset.min'_le _ j hj_er)
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hj_er : j ∈ (transFinset f'.1).erase 0 := Finset.mem_erase.mpr ⟨hj0, hjt⟩
    rw [hne] at hj_er
    exact Finset.notMem_empty _ hj_er

private def launchedMaxShift {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ}
    {u : Fin N} {k : ℕ} [NeZero k] (g : MixedLoop H x N u k) : Fin k :=
  (transFinset g.1).max' (transFinset_nonempty g)

private def toLaunched {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ}
    {u : Fin N} {k : ℕ} [NeZero k] (g : MixedLoop H x N u k) : LaunchedLoop H x N u k :=
  have hs_mem : launchedMaxShift g ∈ transFinset g.1 := Finset.max'_mem _ (transFinset_nonempty g)
  have hs_t := (Finset.mem_filter.mp hs_mem).2
  ⟨rotLoop (launchedMaxShift g) g.1,
    by simpa [rotLoop] using hs_t.1,
    by
      have hsub : (-1 : Fin k) + launchedMaxShift g = launchedMaxShift g - 1 := by abel
      simpa [rotLoop, hsub] using hs_t.2⟩

private theorem toLaunched_k_sub_le {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ}
    {u : Fin N} {k : ℕ} [NeZero k] (g : MixedLoop H x N u k) :
    k - firstBlockLen (toLaunched g) ≤ (launchedMaxShift g).val := by
  by_cases hrk : firstBlockLen (toLaunched g) < k
  · have hrt :
        (⟨firstBlockLen (toLaunched g), hrk⟩ : Fin k) ∈ transFinset (toLaunched g).1 :=
      mem_transFinset_of_firstBlockLen_lt (toLaunched g) hrk
    change (⟨firstBlockLen (toLaunched g), hrk⟩ : Fin k) ∈
        transFinset (rotLoop (launchedMaxShift g) g.1) at hrt
    rw [mem_transFinset_rotLoop] at hrt
    have hle := Finset.le_max' _ _ hrt
    have hr_ge : 2 ≤ firstBlockLen (toLaunched g) := (firstBlockLen_bounds (toLaunched g)).1
    have hne_s : (⟨firstBlockLen (toLaunched g), hrk⟩ : Fin k) + launchedMaxShift g ≠
        launchedMaxShift g := by
      intro heq
      have h0 : (⟨firstBlockLen (toLaunched g), hrk⟩ : Fin k) = 0 := by simpa using heq
      have hv : firstBlockLen (toLaunched g) = 0 := congrArg Fin.val h0
      omega
    have hlt : ((⟨firstBlockLen (toLaunched g), hrk⟩ : Fin k) + launchedMaxShift g).val <
        (launchedMaxShift g).val :=
      lt_of_le_of_ne hle (Fin.val_ne_of_ne hne_s)
    have hval : ((⟨firstBlockLen (toLaunched g), hrk⟩ : Fin k) + launchedMaxShift g).val =
        (firstBlockLen (toLaunched g) + (launchedMaxShift g).val) % k := by
      simp [Fin.val_add]
    rw [hval] at hlt
    by_contra hlt_kr
    have hsum_lt : firstBlockLen (toLaunched g) + (launchedMaxShift g).val < k := by omega
    rw [Nat.mod_eq_of_lt hsum_lt] at hlt
    omega
  · have hr_le := (firstBlockLen_bounds (toLaunched g)).2
    omega

private theorem sigma_launched_ext {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ}
    {u : Fin N} {k : ℕ} [NeZero k] {f₁ f₂ : LaunchedLoop H x N u k} (hf : f₁ = f₂)
    {d₁ : Fin (firstBlockLen f₁)} {d₂ : Fin (firstBlockLen f₂)} (hd : d₁.val = d₂.val) :
    (⟨f₁, d₁⟩ : Σ f', Fin (firstBlockLen f')) = ⟨f₂, d₂⟩ := by
  subst hf
  congr 1
  exact Fin.ext hd

private def mixedLoopEquivLaunched {V : Type*} (H : SimpleGraph V) (x : V) (N : ℕ)
    (u : Fin N) (k : ℕ) [NeZero k] :
    MixedLoop H x N u k ≃ Σ f' : LaunchedLoop H x N u k, Fin (firstBlockLen f') where
  toFun g :=
    have hkr := toLaunched_k_sub_le g
    have hr_le := (firstBlockLen_bounds (toLaunched g)).2
    have hs_lt := (launchedMaxShift g).isLt
    ⟨toLaunched g,
      ⟨(launchedMaxShift g).val - (k - firstBlockLen (toLaunched g)), by omega⟩⟩
  invFun := fun ⟨f', d⟩ =>
    have hr_le := (firstBlockLen_bounds f').2
    let s : Fin k := ⟨k - firstBlockLen f' + d.val, by have := d.isLt; omega⟩
    let g := rotLoop (-s) f'.1
    have hg0 : (g.1 s).isLeft = true := by simpa [g, rotLoop] using f'.2.1
    have hgm1 : (g.1 (s - 1)).isLeft = false := by
      have hsub : s - 1 + (-s) = -1 := by abel
      simpa [g, rotLoop, hsub] using f'.2.2
    ⟨g, ⟨⟨s, hg0⟩, ⟨s - 1, hgm1⟩⟩⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    funext t
    dsimp only
    have hkr := toLaunched_k_sub_le g
    have hr_le := (firstBlockLen_bounds (toLaunched g)).2
    have hs_lt := (launchedMaxShift g).isLt
    have hs_eq : (⟨k - firstBlockLen (toLaunched g) +
        ((launchedMaxShift g).val - (k - firstBlockLen (toLaunched g))), by omega⟩ : Fin k) =
        launchedMaxShift g := Fin.ext (by dsimp only; omega)
    change (rotLoop (-⟨k - firstBlockLen (toLaunched g) +
        ((launchedMaxShift g).val - (k - firstBlockLen (toLaunched g))), by omega⟩)
        (rotLoop (launchedMaxShift g) g.1)).1 t = g.1.1 t
    rw [hs_eq]
    dsimp only [rotLoop]
    have hts : t + (-launchedMaxShift g) + launchedMaxShift g = t := by abel
    rw [hts]
  right_inv := fun ⟨f', d⟩ => by
    have hr_le := (firstBlockLen_bounds f').2
    let s : Fin k := ⟨k - firstBlockLen f' + d.val, by have := d.isLt; omega⟩
    let g : MixedLoop H x N u k :=
      ⟨rotLoop (-s) f'.1, ⟨⟨s, by simpa [rotLoop] using f'.2.1⟩,
        ⟨s - 1, by
          have hsub : s - 1 + (-s) = -1 := by abel
          simpa [rotLoop, hsub] using f'.2.2⟩⟩⟩
    have hmax : launchedMaxShift g = s := by
      refine le_antisymm ?_ ?_
      · refine Finset.max'_le _ _ s fun t ht => ?_
        change t ∈ transFinset (rotLoop (-s) f'.1) at ht
        rw [mem_transFinset_rotLoop] at ht
        by_cases h0 : t + (-s) = 0
        · have hts : t = s := by
            calc
              t = t + (-s) + s := by abel
              _ = 0 + s := by rw [h0]
              _ = s := zero_add s
          exact le_of_eq hts
        · have hmin := firstBlockLen_min f' h0 ht
          have hj_lt : (t + (-s)).val < k := (t + (-s)).isLt
          have hs_val : s.val = k - firstBlockLen f' + d.val := rfl
          have hsum_ge : k ≤ (t + (-s)).val + s.val := by
            have hd := d.isLt
            omega
          have ht_eq : t = (t + (-s)) + s := by abel
          have ht_lt : t.val < s.val := by
            rw [ht_eq, Fin.val_add]
            have hlt_2k : (t + (-s)).val + s.val - k < s.val := by omega
            have hmod : ((t + (-s)).val + s.val) % k = (t + (-s)).val + s.val - k := by
              have h1 : k ≤ (t + (-s)).val + s.val := hsum_ge
              have h2 : (t + (-s)).val + s.val < k + k := by have := s.isLt; omega
              rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            exact hlt_2k
          exact le_of_lt ht_lt
      · refine Finset.le_max' _ _ ?_
        change s ∈ transFinset (rotLoop (-s) f'.1)
        rw [mem_transFinset_rotLoop]
        have hs0 : s + (-s) = 0 := add_neg_cancel s
        rw [hs0, transFinset, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, f'.2.1, f'.2.2⟩
    have hf'_eq : toLaunched g = f' := by
      apply Subtype.ext
      apply Subtype.ext
      funext t
      dsimp only [toLaunched, g]
      rw [hmax]
      dsimp only [rotLoop]
      have hts : t + s + (-s) = t := by abel
      rw [hts]
    refine sigma_launched_ext hf'_eq ?_
    dsimp only
    rw [hmax, hf'_eq]
    dsimp only [s]
    have hd := d.isLt
    omega

private abbrev LeftBlock {V : Type*} (H : SimpleGraph V) (x : V) (m : ℕ) :=
  { l : Fin (m + 1) → { v : V // v ≠ x } //
    H.Adj x (l 0).1 ∧ H.Adj (l ⟨m, Nat.lt_succ_self m⟩).1 x ∧
      ∀ i : Fin m, H.Adj (l i.castSucc).1 (l i.succ).1 }

private theorem leftBlock_zero_card {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) :
    Fintype.card (LeftBlock H x 0) = H.degree x := by
  rw [← H.card_neighborFinset_eq_degree, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨l, hl⟩ => ⟨(l 0).1, (H.mem_neighborFinset x (l 0).1).mpr hl.1⟩
      invFun := fun ⟨y, hy⟩ =>
        have hadj := (H.mem_neighborFinset x y).mp hy
        ⟨fun _ => ⟨y, (H.ne_of_adj hadj).symm⟩, hadj, hadj.symm, fun i => Fin.elim0 i⟩
      left_inv := fun ⟨l, hl⟩ => by
        apply Subtype.ext
        funext i
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        rfl
      right_inv := fun ⟨y, hy⟩ => by
        ext
        rfl }

private theorem pathGraph_length_two_card (N : ℕ) (u : Fin N) :
    Fintype.card { q : (SimpleGraph.pathGraph N).Walk u u | q.length = 2 } =
      (SimpleGraph.pathGraph N).degree u := by
  rw [← (SimpleGraph.pathGraph N).card_neighborFinset_eq_degree, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨q, hq⟩ =>
        have hq2 : q.length = 2 := hq
        ⟨q.getVert 1, ((SimpleGraph.pathGraph N).mem_neighborFinset u (q.getVert 1)).mpr
          (by simpa [SimpleGraph.Walk.getVert_zero] using
            q.adj_getVert_succ (i := 0) (by rw [hq2]; omega))⟩
      invFun := fun ⟨v, hv⟩ =>
        have hadj := ((SimpleGraph.pathGraph N).mem_neighborFinset u v).mp hv
        ⟨.cons hadj (.cons hadj.symm .nil), rfl⟩
      left_inv := fun ⟨q, hq⟩ => by
        have hq2 : q.length = 2 := hq
        apply Subtype.ext
        refine walk_eq_of_length_eq_of_getVert_eq _ _ (by simp [hq2]) fun i hi => ?_
        have hi2 : i ≤ 2 := by simpa using hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · simp [SimpleGraph.Walk.getVert_zero]
        · rfl
        · simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_nil]
          rw [← hq2, SimpleGraph.Walk.getVert_length]
      right_inv := fun ⟨v, hv⟩ => by
        ext
        rfl }

private theorem pathGraph_degree_zero {N : ℕ} (hN : 2 ≤ N) :
    (SimpleGraph.pathGraph N).degree ⟨0, by omega⟩ = 1 := by
  rw [← (SimpleGraph.pathGraph N).card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph N).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
      Finset.mem_singleton, Fin.ext_iff]
    have hv := v.isLt
    omega
  rw [hset, Finset.card_singleton]

private theorem pathGraph_degree_mid {N : ℕ} (u : Fin N) (hu0 : 0 < u.val)
    (huN : u.val + 1 < N) : (SimpleGraph.pathGraph N).degree u = 2 := by
  rw [← (SimpleGraph.pathGraph N).card_neighborFinset_eq_degree]
  have hne : (⟨u.val - 1, by omega⟩ : Fin N) ≠ ⟨u.val + 1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  have hset : (SimpleGraph.pathGraph N).neighborFinset u =
      {⟨u.val - 1, by omega⟩, ⟨u.val + 1, by omega⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    have hv := v.isLt
    omega
  rw [hset, Finset.card_pair hne]

private abbrev BlockSeq {V : Type*} (H : SimpleGraph V) (x : V) (N : ℕ) (u : Fin N)
    (r : ℕ) :=
  { g : Fin r → GlueVert x N //
    ∃ hr : 2 ≤ r,
      (g ⟨0, by omega⟩).isLeft = true ∧
      (glueGraph H x N u).Adj (.inr u) (g ⟨0, by omega⟩) ∧
      g ⟨r - 1, by omega⟩ = .inr u ∧
      (∀ i : Fin r, ∀ hi : i.val + 1 < r,
        (glueGraph H x N u).Adj (g i) (g ⟨i.val + 1, hi⟩) ∧
        ((g i).isLeft = false → (g ⟨i.val + 1, hi⟩).isLeft = false)) }

private theorem sigma_blockSeq_ext {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ}
    {u : Fin N} {r : ℕ} {m₁ m₂ : Fin (r - 1)} (hm : m₁ = m₂)
    {p₁ : LeftBlock H x m₁.val ×
      { q : (SimpleGraph.pathGraph N).Walk u u | q.length = r - 2 - m₁.val }}
    {p₂ : LeftBlock H x m₂.val ×
      { q : (SimpleGraph.pathGraph N).Walk u u | q.length = r - 2 - m₂.val }}
    (hl : ∀ i : ℕ, (hi1 : i ≤ m₁.val) → (hi2 : i ≤ m₂.val) →
      p₁.1.1 ⟨i, by omega⟩ = p₂.1.1 ⟨i, by omega⟩)
    (hq : p₁.2.1.length = p₂.2.1.length →
      ∀ j ≤ p₁.2.1.length, p₁.2.1.getVert j = p₂.2.1.getVert j) :
    (⟨m₁, p₁⟩ : Σ m : Fin (r - 1), LeftBlock H x m.val ×
      { q : (SimpleGraph.pathGraph N).Walk u u | q.length = r - 2 - m.val }) =
      ⟨m₂, p₂⟩ := by
  subst hm
  congr 1
  refine Prod.ext ?_ ?_
  · apply Subtype.ext; funext i; exact hl i.val (by omega) (by omega)
  · apply Subtype.ext
    have hlen : p₁.2.1.length = p₂.2.1.length := by
      have h1 : p₁.2.1.length = r - 2 - m₁.val := p₁.2.2
      have h2 : p₂.2.1.length = r - 2 - m₁.val := p₂.2.2
      exact h1.trans h2.symm
    exact walk_eq_of_length_eq_of_getVert_eq _ _ hlen (hq hlen)

private def blockSeqSplitIdx {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ} {u : Fin N}
    {r : ℕ} (g : BlockSeq H x N u r) : Fin r :=
  let S := Finset.univ.filter fun i : Fin r => (g.1 i).isLeft = false
  have hS : S.Nonempty := ⟨⟨r - 1, by have := g.2.1; omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [g.2.2.2.2.1]; rfl⟩⟩
  S.min' hS

private theorem blockSeqSplitIdx_spec {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ}
    {u : Fin N} {r : ℕ} (g : BlockSeq H x N u r) :
    1 ≤ (blockSeqSplitIdx g).val ∧
      (g.1 (blockSeqSplitIdx g)).isLeft = false ∧
      (∀ i : Fin r, i < blockSeqSplitIdx g → (g.1 i).isLeft = true) ∧
      (∀ j : Fin r, blockSeqSplitIdx g ≤ j → (g.1 j).isLeft = false) := by
  have hr := g.2.1
  let S := Finset.univ.filter fun i : Fin r => (g.1 i).isLeft = false
  have hS : S.Nonempty := ⟨⟨r - 1, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [g.2.2.2.2.1]; rfl⟩⟩
  have ha_mem : blockSeqSplitIdx g ∈ S := Finset.min'_mem S hS
  have ha_false : (g.1 (blockSeqSplitIdx g)).isLeft = false := (Finset.mem_filter.mp ha_mem).2
  have ha_pos : 1 ≤ (blockSeqSplitIdx g).val := by
    rcases Nat.eq_zero_or_pos (blockSeqSplitIdx g).val with h0 | hpos
    · exfalso
      have h0eq : blockSeqSplitIdx g = ⟨0, by omega⟩ := Fin.ext h0
      rw [h0eq, g.2.2.1] at ha_false
      exact Bool.noConfusion ha_false
    · exact hpos
  have hlt : ∀ i : Fin r, i < blockSeqSplitIdx g → (g.1 i).isLeft = true := by
    intro i hi
    by_contra hnot
    have hfalse : (g.1 i).isLeft = false := by
      cases ht : (g.1 i).isLeft <;> simp_all
    have hle : blockSeqSplitIdx g ≤ i := Finset.min'_le S i (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hfalse⟩)
    exact absurd (lt_of_lt_of_le hi hle) (lt_irrefl _)
  have hge : ∀ j : Fin r, blockSeqSplitIdx g ≤ j → (g.1 j).isLeft = false := by
    intro j hj
    obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val = (blockSeqSplitIdx g).val + d :=
      ⟨j.val - (blockSeqSplitIdx g).val, by omega⟩
    have hrec : ∀ d : ℕ, ∀ (hd_lt : (blockSeqSplitIdx g).val + d < r),
        (g.1 ⟨(blockSeqSplitIdx g).val + d, hd_lt⟩).isLeft = false := by
      intro d
      induction d with
      | zero =>
        intro hd_lt
        have heq : (⟨(blockSeqSplitIdx g).val + 0, hd_lt⟩ : Fin r) = blockSeqSplitIdx g :=
          Fin.ext rfl
        rw [heq]
        exact ha_false
      | succ d ih =>
        intro hd_lt
        have hprev := ih (by omega)
        have hstep := (g.2.2.2.2.2 ⟨(blockSeqSplitIdx g).val + d, by omega⟩ hd_lt).2 hprev
        simpa [Nat.add_assoc] using hstep
    have hfin : (⟨(blockSeqSplitIdx g).val + d, by omega⟩ : Fin r) = j := Fin.ext hd.symm
    simpa [hfin] using hrec d (by omega)
  exact ⟨ha_pos, ha_false, hlt, hge⟩

private def blockSeqOfData {V : Type*} (H : SimpleGraph V) (x : V) (N : ℕ) (u : Fin N)
    {r : ℕ} (hr : 2 ≤ r)
    (d : Σ m : Fin (r - 1), LeftBlock H x m.val ×
      { q : (SimpleGraph.pathGraph N).Walk u u | q.length = r - 2 - m.val }) :
    BlockSeq H x N u r :=
  let m := d.1
  let l := d.2.1
  let q := d.2.2.1
  have hq_len : q.length = r - 2 - m.val := d.2.2.2
  let f : Fin r → GlueVert x N := fun i =>
    if hi : i.val ≤ m.val then .inl (l.1 ⟨i.val, by omega⟩)
    else .inr (q.getVert (i.val - (m.val + 1)))
  have hf0 : (f ⟨0, by omega⟩).isLeft = true := by simp [f]
  have hfad0 : (glueGraph H x N u).Adj (.inr u) (f ⟨0, by omega⟩) := by
    simp only [f, Nat.zero_le, ↓reduceDIte]
    exact ⟨rfl, l.2.1⟩
  have hfr : f ⟨r - 1, by omega⟩ = .inr u := by
    have hm_lt : m.val < r - 1 := m.isLt
    have hnot : ¬ (r - 1 ≤ m.val) := by omega
    simp only [f, hnot, ↓reduceDIte]
    congr 1
    have hsub : r - 1 - (m.val + 1) = q.length := by omega
    rw [hsub, SimpleGraph.Walk.getVert_length]
  have hf_step : ∀ i : Fin r, ∀ hi : i.val + 1 < r,
      (glueGraph H x N u).Adj (f i) (f ⟨i.val + 1, hi⟩) ∧
      ((f i).isLeft = false → (f ⟨i.val + 1, hi⟩).isLeft = false) := by
    intro i hi
    by_cases hi1 : i.val + 1 ≤ m.val
    · have hi0 : i.val ≤ m.val := by omega
      simp only [f, hi0, hi1, ↓reduceDIte]
      refine ⟨?_, fun h => False.elim (Bool.noConfusion h)⟩
      exact l.2.2.2 ⟨i.val, by omega⟩
    · by_cases hi0 : i.val ≤ m.val
      · have him : i.val = m.val := by omega
        simp only [f, hi0, hi1, ↓reduceDIte]
        refine ⟨?_, fun h => False.elim (Bool.noConfusion h)⟩
        have hsub : i.val + 1 - (m.val + 1) = 0 := by omega
        rw [hsub, SimpleGraph.Walk.getVert_zero]
        have heq_m :
            (⟨i.val, by omega⟩ : Fin (m.val + 1)) = ⟨m.val, Nat.lt_succ_self m.val⟩ :=
          Fin.ext him
        change H.Adj (l.1 ⟨i.val, _⟩).1 x ∧ u = u
        rw [heq_m]
        exact ⟨l.2.2.1, rfl⟩
      · simp only [f, hi0, hi1, ↓reduceDIte]
        refine ⟨?_, fun _ => rfl⟩
        have hsub : i.val + 1 - (m.val + 1) = (i.val - (m.val + 1)) + 1 := by omega
        rw [hsub]
        exact q.adj_getVert_succ (by omega)
  ⟨f, hr, hf0, hfad0, hfr, hf_step⟩

private theorem glueGetRight_congr {V : Type*} {x : V} {N : ℕ} {a b : GlueVert x N}
    (h : a = b) (ha : a.isLeft = false) (hb : b.isLeft = false) :
    glueGetRight a ha = glueGetRight b hb := by
  subst h
  rfl

private theorem glueGetRight_inr {V : Type*} {x : V} {N : ℕ} (u : Fin N) :
    glueGetRight (.inr u : GlueVert x N) rfl = u := rfl

private def blockSeqWalk {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ} {u : Fin N}
    {r : ℕ} (g : BlockSeq H x N u r) (b : ℕ)
    (hb : b = r - 2 - ((blockSeqSplitIdx g).val - 1)) :
    { q : (SimpleGraph.pathGraph N).Walk u u | q.length = b } :=
  let a := blockSeqSplitIdx g
  have hspec := blockSeqSplitIdx_spec g
  have ha_ge := hspec.1
  have ha_lt := a.isLt
  have hr := g.2.1
  have hlast_u : glueGetRight (g.1 a) hspec.2.1 = u := by
    have hadj := (g.2.2.2.2.2 ⟨a.val - 1, by omega⟩ (by dsimp only; omega)).1
    have hleft : (g.1 ⟨a.val - 1, by omega⟩).isLeft = true :=
      hspec.2.2.1 ⟨a.val - 1, by omega⟩
        (by change (⟨a.val - 1, by omega⟩ : Fin r).val < a.val; simp; omega)
    have ha_eq : (⟨a.val - 1 + 1, by omega⟩ : Fin r) = a := Fin.ext (by simp; omega)
    change (glueGraph H x N u).Adj
      (g.1 ⟨a.val - 1, by omega⟩) (g.1 ⟨a.val - 1 + 1, by omega⟩) at hadj
    rw [ha_eq, ← glueGetLeft_eq hleft, ← glueGetRight_eq hspec.2.1] at hadj
    exact hadj.2
  let p : Fin (b + 1) → Fin N := fun j =>
    glueGetRight (g.1 ⟨a.val + j.val, by omega⟩) (hspec.2.2.2 ⟨a.val + j.val, by omega⟩
      (by change a.val ≤ (⟨a.val + j.val, by omega⟩ : Fin r).val; simp))
  have hp_adj : ∀ j : Fin b, (SimpleGraph.pathGraph N).Adj (p j.castSucc) (p j.succ) := by
    intro j
    have hj_lt := j.isLt
    have hadj := (g.2.2.2.2.2 ⟨a.val + j.val, by omega⟩ (by dsimp only; omega)).1
    change (glueGraph H x N u).Adj (g.1 ⟨a.val + j.val, by omega⟩)
      (g.1 ⟨a.val + j.val + 1, by omega⟩) at hadj
    have hr1 := hspec.2.2.2 ⟨a.val + j.val, by omega⟩
      (by change a.val ≤ (⟨a.val + j.val, by omega⟩ : Fin r).val; simp)
    have hr2 := hspec.2.2.2 ⟨a.val + j.val + 1, by omega⟩
      (by change a.val ≤ (⟨a.val + j.val + 1, by omega⟩ : Fin r).val; dsimp only; omega)
    rw [← glueGetRight_eq hr1, ← glueGetRight_eq hr2] at hadj
    exact hadj
  have hp0 : p 0 = u :=
    (glueGetRight_congr (congrArg g.1 (Fin.ext (by dsimp only [a]; simp))) _ hspec.2.1).trans
      hlast_u
  have hpb : p ⟨b, Nat.lt_succ_self b⟩ = u :=
    (glueGetRight_congr ((congrArg g.1 (Fin.ext (by dsimp only [a]; omega) :
        (⟨a.val + b, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩)).trans g.2.2.2.2.1)
      _ rfl).trans (glueGetRight_inr u)
  ⟨(walkOfPathFn p hp_adj).copy hp0 hpb, by
    rw [Set.mem_ofPred_eq, SimpleGraph.Walk.length_copy, walkOfPathFn_length]⟩

private theorem blockSeqWalk_getVert {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ}
    {u : Fin N} {r : ℕ} (g : BlockSeq H x N u r) (b : ℕ)
    (hb : b = r - 2 - ((blockSeqSplitIdx g).val - 1)) (j : ℕ) (hj : j ≤ b) :
    (blockSeqWalk g b hb).1.getVert j =
      glueGetRight (g.1 ⟨(blockSeqSplitIdx g).val + j, by
        have := (blockSeqSplitIdx_spec g).1; have := g.2.1; omega⟩)
        ((blockSeqSplitIdx_spec g).2.2.2 _ (by
          change (blockSeqSplitIdx g).val ≤ (⟨(blockSeqSplitIdx g).val + j, _⟩ : Fin r).val
          simp)) := by
  dsimp only [blockSeqWalk]
  rw [SimpleGraph.Walk.getVert_copy, walkOfPathFn_getVert _ _ j hj]

private def blockSeqEquiv {V : Type*} (H : SimpleGraph V) (x : V) (N : ℕ) (u : Fin N)
    {r : ℕ} (hr : 2 ≤ r) :
    BlockSeq H x N u r ≃
      Σ m : Fin (r - 1),
        LeftBlock H x m.val ×
          { q : (SimpleGraph.pathGraph N).Walk u u | q.length = r - 2 - m.val } where
  toFun g :=
    let a := blockSeqSplitIdx g
    have hspec := blockSeqSplitIdx_spec g
    have ha_ge := hspec.1
    have ha_lt := a.isLt
    let m : Fin (r - 1) := ⟨a.val - 1, by omega⟩
    have hm_val : m.val = a.val - 1 := rfl
    have ha_def : a.val = (blockSeqSplitIdx g).val := rfl
    let l : Fin (m.val + 1) → { v : V // v ≠ x } := fun i =>
      glueGetLeft (g.1 ⟨i.val, by omega⟩) (hspec.2.2.1 ⟨i.val, by omega⟩ (by
        change (⟨i.val, by omega⟩ : Fin r).val < (blockSeqSplitIdx g).val
        dsimp only [m] at ha_def ⊢
        omega))
    have hl0 : H.Adj x (l 0).1 := by
      have hadj := g.2.2.2.1
      have h0l : (g.1 ⟨0, by omega⟩).isLeft = true :=
        hspec.2.2.1 ⟨0, by omega⟩
          (by change (⟨0, by omega⟩ : Fin r).val < (blockSeqSplitIdx g).val; simp; omega)
      rw [← glueGetLeft_eq h0l] at hadj
      exact hadj.2
    have hlm : H.Adj (l ⟨m.val, Nat.lt_succ_self m.val⟩).1 x := by
      have hadj := (g.2.2.2.2.2 ⟨m.val, by omega⟩ (by dsimp only [m]; omega)).1
      have hleft : (g.1 ⟨m.val, by omega⟩).isLeft = true :=
        hspec.2.2.1 ⟨m.val, by omega⟩ (by
          change (⟨m.val, by omega⟩ : Fin r).val < (blockSeqSplitIdx g).val
          dsimp only [m]
          omega)
      have ha_eq : (⟨m.val + 1, by dsimp only [m]; omega⟩ : Fin r) = a :=
        Fin.ext (by dsimp only [m]; omega)
      rw [ha_eq, ← glueGetLeft_eq hleft, ← glueGetRight_eq hspec.2.1] at hadj
      exact hadj.1
    have hl_adj : ∀ i : Fin m.val, H.Adj (l i.castSucc).1 (l i.succ).1 := by
      intro i
      have hm_lt : m.val < r - 1 := m.isLt
      have hi_lt : i.val < m.val := i.isLt
      have hadj := (g.2.2.2.2.2 ⟨i.val, by omega⟩ (by dsimp only; omega)).1
      change (glueGraph H x N u).Adj
        (g.1 ⟨i.val, by omega⟩) (g.1 ⟨i.val + 1, by omega⟩) at hadj
      have hl1 := hspec.2.2.1 ⟨i.val, by omega⟩ (by
        change (⟨i.val, by omega⟩ : Fin r).val < (blockSeqSplitIdx g).val
        dsimp only [m]
        omega)
      have hl2 := hspec.2.2.1 ⟨i.val + 1, by omega⟩ (by
        change (⟨i.val + 1, by omega⟩ : Fin r).val < (blockSeqSplitIdx g).val
        dsimp only [m]
        omega)
      rw [← glueGetLeft_eq hl1, ← glueGetLeft_eq hl2] at hadj
      exact hadj
    ⟨m, ⟨l, hl0, hlm, hl_adj⟩, blockSeqWalk g (r - 2 - m.val) (by dsimp only [m])⟩
  invFun := blockSeqOfData H x N u hr
  left_inv g := by
    apply Subtype.ext
    funext i
    dsimp only [blockSeqOfData]
    have hspec := blockSeqSplitIdx_spec g
    split_ifs with hi
    · have hi_lt : i < blockSeqSplitIdx g := by
        change i.val < (blockSeqSplitIdx g).val
        have := hspec.1
        omega
      exact glueGetLeft_eq (hspec.2.2.1 i hi_lt)
    · have hi_ge : blockSeqSplitIdx g ≤ i := by
        change (blockSeqSplitIdx g).val ≤ i.val
        have := hspec.1
        omega
      have hij :
          i.val - ((blockSeqSplitIdx g).val - 1 + 1) ≤
            r - 2 - ((blockSeqSplitIdx g).val - 1) := by
        have := i.isLt; have := hspec.1; omega
      rw [blockSeqWalk_getVert g _ _ _ hij]
      have hidx : (⟨(blockSeqSplitIdx g).val +
          (i.val - ((blockSeqSplitIdx g).val - 1 + 1)),
          by have := i.isLt; have := hspec.1; omega⟩ : Fin r) = i := by
        ext; dsimp; have := hspec.1; omega
      have hright := glueGetRight_eq (hspec.2.2.2 i hi_ge)
      calc
        Sum.inr (glueGetRight (g.1 _) _) =
            Sum.inr (glueGetRight (g.1 i) (hspec.2.2.2 i hi_ge)) :=
          congrArg Sum.inr (glueGetRight_congr (congrArg g.1 hidx) _ (hspec.2.2.2 i hi_ge))
        _ = g.1 i := hright
  right_inv := fun ⟨m, ⟨l, hl0, hlm, hl_adj⟩, ⟨q, hq⟩⟩ => by
    have hq_len : q.length = r - 2 - m.val := hq
    let g := blockSeqOfData H x N u hr ⟨m, ⟨l, hl0, hlm, hl_adj⟩, ⟨q, hq⟩⟩
    have ha_eq : blockSeqSplitIdx g = ⟨m.val + 1, by have := m.isLt; omega⟩ := by
      have hspec := blockSeqSplitIdx_spec g
      refine le_antisymm ?_ ?_
      · refine Finset.min'_le _ (⟨m.val + 1, by have := m.isLt; omega⟩ : Fin r) ?_
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp [g, blockSeqOfData]
      · by_contra hlt
        have hlt' : (blockSeqSplitIdx g).val ≤ m.val := by
          change ¬ (m.val + 1 ≤ (blockSeqSplitIdx g).val) at hlt
          omega
        have htrue : (g.1 (blockSeqSplitIdx g)).isLeft = true := by
          change (if hi : (blockSeqSplitIdx g).val ≤ m.val then Sum.inl _ else Sum.inr _).isLeft =
            true
          simp [hlt']
        rw [htrue] at hspec
        exact Bool.noConfusion hspec.2.1
    have hm_eq : (⟨(blockSeqSplitIdx g).val - 1, by
        have := (blockSeqSplitIdx g).isLt; omega⟩ : Fin (r - 1)) = m := by
      rw [Fin.ext_iff]
      dsimp only
      rw [congrArg Fin.val ha_eq]
      simp
    refine sigma_blockSeq_ext hm_eq (fun i hi1 hi2 => ?_) (fun _ j hj => ?_)
    · apply Sum.inl.inj
      rw [glueGetLeft_eq]
      change (if hi : i ≤ m.val then Sum.inl (l ⟨i, by omega⟩) else
          Sum.inr (q.getVert (i - (m.val + 1)))) = Sum.inl (l ⟨i, by omega⟩)
      split_ifs
      rfl
    · change (blockSeqWalk g (r - 2 - (⟨(blockSeqSplitIdx g).val - 1,
          by have := (blockSeqSplitIdx g).isLt; omega⟩ : Fin (r - 1)).val)
          (by dsimp)).1.getVert j = q.getVert j
      have ha_val : (blockSeqSplitIdx g).val = m.val + 1 := congrArg Fin.val ha_eq
      have hj' : j ≤ r - 2 - (⟨(blockSeqSplitIdx g).val - 1,
          by have := (blockSeqSplitIdx g).isLt; omega⟩ : Fin (r - 1)).val := by
        have hlen := (blockSeqWalk g (r - 2 - (⟨(blockSeqSplitIdx g).val - 1,
          by have := (blockSeqSplitIdx g).isLt; omega⟩ : Fin (r - 1)).val) (by dsimp)).2
        have hle := hj
        change j ≤ (blockSeqWalk g (r - 2 - (⟨(blockSeqSplitIdx g).val - 1,
          by have := (blockSeqSplitIdx g).isLt; omega⟩ : Fin (r - 1)).val) (by dsimp)).1.length
          at hle
        rw [hlen] at hle
        exact hle
      rw [blockSeqWalk_getVert g _ _ _ hj']
      apply Sum.inr.inj
      rw [glueGetRight_eq]
      change (if hi : (⟨(blockSeqSplitIdx g).val + j, by omega⟩ : Fin r).val ≤ m.val then
          Sum.inl (l ⟨_, by omega⟩) else
          Sum.inr (q.getVert ((⟨(blockSeqSplitIdx g).val + j, by omega⟩ : Fin r).val -
            (m.val + 1)))) = Sum.inr (q.getVert j)
      split_ifs with hcond
      · dsimp only at hcond; rw [ha_val] at hcond; omega
      · congr 2; dsimp only; rw [ha_val]; omega

private instance instNeZeroSubOfMemIco (k : ℕ) (r : Finset.Ico 2 k) : NeZero (k - r.1) :=
  ⟨by have h := Finset.mem_Ico.mp r.2; omega⟩

private theorem glue_adj_inr_iff {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ} {u : Fin N}
    {a : GlueVert x N} {b : GlueVert x N} (ha : a.isLeft = false) (hb : b.isLeft = true)
    (hadj : (glueGraph H x N u).Adj a b) : a = .inr u := by
  rw [← glueGetRight_eq ha, ← glueGetLeft_eq hb] at hadj
  exact (glueGetRight_eq ha).symm.trans (congrArg Sum.inr hadj.1)

private theorem fin_sub_one_eq {k : ℕ} [NeZero k] (j : Fin k) (hj : 0 < j.val) :
    j - 1 = ⟨j.val - 1, by omega⟩ := by
  have hj_lt := j.isLt
  have h1v : ((1 : Fin k) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < k)]
  have h1 : (⟨j.val - 1, by omega⟩ : Fin k) + 1 = j := by
    ext
    simp only [Fin.val_add, h1v]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  calc
    j - 1 = ⟨j.val - 1, by omega⟩ + 1 - 1 := by rw [h1]
    _ = ⟨j.val - 1, by omega⟩ := add_sub_cancel_right _ _

private theorem fin_neg_one_val {k : ℕ} [NeZero k] : (-1 : Fin k).val = k - 1 := by
  have hk : 0 < k := NeZero.pos k
  rcases Nat.eq_or_lt_of_le hk with hk1 | hk1
  · subst hk1
    rw [Fin.val_eq_zero (-1)]
  · have h1v : ((1 : Fin k) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt hk1]
    have hsum : (⟨k - 1, by omega⟩ : Fin k) + 1 = 0 := by
      ext
      simp only [Fin.val_add, h1v, Fin.val_zero]
      rw [show k - 1 + 1 = k by omega, Nat.mod_self]
    have hneg : (-1 : Fin k) = ⟨k - 1, by omega⟩ := (eq_neg_of_add_eq_zero_left hsum).symm
    rw [hneg]

private def launchedToBlock {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ} {u : Fin N}
    {k : ℕ} [NeZero k] (f' : LaunchedLoop H x N u k) {r : ℕ} (hr_eq : r = firstBlockLen f') :
    BlockSeq H x N u r :=
  have hbounds := firstBlockLen_bounds f'
  let g : Fin r → GlueVert x N := fun i => f'.1.1 ⟨i.val, by omega⟩
  have hg0 : (g ⟨0, by omega⟩).isLeft = true := by simpa [g] using f'.2.1
  have had0 : (glueGraph H x N u).Adj (.inr u) (g ⟨0, by omega⟩) := by
    have hm1 := f'.1.2 (-1)
    have h0' : (-1 : Fin k) + 1 = 0 := by abel
    rw [h0'] at hm1
    have hu_eq := glue_adj_inr_iff f'.2.2 f'.2.1 hm1
    simpa [g, hu_eq] using hm1
  have hg_last : g ⟨r - 1, by omega⟩ = .inr u := by
    by_cases hrk : r < k
    · have hrt := mem_transFinset_of_firstBlockLen_lt f' (hr_eq ▸ hrk)
      rw [transFinset, Finset.mem_filter] at hrt
      have hleft_next := hrt.2.1
      have hright_prev := hrt.2.2
      have hadj := f'.1.2 (⟨firstBlockLen f', hr_eq ▸ hrk⟩ - 1)
      have hsub : (⟨firstBlockLen f', hr_eq ▸ hrk⟩ - 1 : Fin k) + 1 =
          ⟨firstBlockLen f', hr_eq ▸ hrk⟩ := by abel
      rw [hsub] at hadj
      have hu_eq := glue_adj_inr_iff hright_prev hleft_next hadj
      have hidx : (⟨r - 1, by omega⟩ : Fin k) = ⟨firstBlockLen f', hr_eq ▸ hrk⟩ - 1 := by
        rw [fin_sub_one_eq _ (by dsimp only; omega)]
        ext
        dsimp only
        rw [hr_eq]
      change f'.1.1 ⟨r - 1, by omega⟩ = .inr u
      rw [hidx]
      exact hu_eq
    · have hr_eq_k : r = k := by omega
      have hidx : (⟨r - 1, by omega⟩ : Fin k) = -1 := by
        ext
        rw [fin_neg_one_val]
        dsimp only
        rw [hr_eq_k]
      have hm1 := f'.1.2 (-1)
      have h0' : (-1 : Fin k) + 1 = 0 := by abel
      rw [h0'] at hm1
      change f'.1.1 ⟨r - 1, by omega⟩ = .inr u
      rw [hidx]
      exact glue_adj_inr_iff f'.2.2 f'.2.1 hm1
  have hg_step : ∀ i : Fin r, ∀ hi : i.val + 1 < r,
      (glueGraph H x N u).Adj (g i) (g ⟨i.val + 1, hi⟩) ∧
      ((g i).isLeft = false → (g ⟨i.val + 1, hi⟩).isLeft = false) := by
    intro i hi
    refine ⟨?_, ?_⟩
    · have hsucc : (⟨i.val, by omega⟩ : Fin k) + 1 = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.val + 1 < k)])
      have hadj := f'.1.2 ⟨i.val, by omega⟩
      rwa [hsucc] at hadj
    · intro hfalse
      by_contra hnot
      have hnot' : ¬ ((f'.1.1 ⟨i.val + 1, by omega⟩).isLeft = false) := hnot
      have htrue : (f'.1.1 ⟨i.val + 1, by omega⟩).isLeft = true := by
        cases h : (f'.1.1 ⟨i.val + 1, by omega⟩).isLeft <;> simp_all
      have hj_ne0 : (⟨i.val + 1, by omega⟩ : Fin k) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      have hmem : (⟨i.val + 1, by omega⟩ : Fin k) ∈ transFinset f'.1 := by
        rw [transFinset, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, htrue, ?_⟩
        rw [fin_sub_one_eq _ (by dsimp only; omega)]
        exact hfalse
      have hmin := firstBlockLen_min f' hj_ne0 hmem
      dsimp at hmin
      omega
  ⟨g, by omega, hg0, had0, hg_last, hg_step⟩

private def launchedTail {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ} {u : Fin N}
    {k : ℕ} [NeZero k] (f' : LaunchedLoop H x N u k) (r : Finset.Ico 2 k)
    (hr_eq : r.1 = firstBlockLen f') : LaunchedLoop H x N u (k - r.1) :=
  have hr_mem := Finset.mem_Ico.mp r.2
  have hr_lt : firstBlockLen f' < k := hr_eq ▸ hr_mem.2
  let t : Fin (k - r.1) → GlueVert x N := fun i => f'.1.1 ⟨r.1 + i.val, by omega⟩
  have ht_adj : ∀ i : Fin (k - r.1), (glueGraph H x N u).Adj (t i) (t (i + 1)) := by
    intro i
    by_cases hi : i.val + 1 < k - r.1
    · have hsucc_t : i + 1 = ⟨i.val + 1, hi⟩ :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hi])
      have hsucc_f : (⟨r.1 + i.val, by omega⟩ : Fin k) + 1 = ⟨r.1 + i.val + 1, by omega⟩ :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : r.1 + i.val + 1 < k)])
      rw [hsucc_t]
      have hadj := f'.1.2 ⟨r.1 + i.val, by omega⟩
      rwa [hsucc_f] at hadj
    · have hik : i.val + 1 = k - r.1 := by have := i.isLt; omega
      have hsucc_t : i + 1 = 0 := Fin.ext (by simp [Fin.val_add, hik])
      rw [hsucc_t]
      have hlast : (⟨r.1 + i.val, by omega⟩ : Fin k) = -1 := by
        ext; rw [fin_neg_one_val]; dsimp only; omega
      have hr_trans := mem_transFinset_of_firstBlockLen_lt f' hr_lt
      rw [transFinset, Finset.mem_filter] at hr_trans
      have hadj := f'.1.2 (⟨firstBlockLen f', hr_lt⟩ - 1)
      have hsub :
          (⟨firstBlockLen f', hr_lt⟩ - 1 : Fin k) + 1 = ⟨firstBlockLen f', hr_lt⟩ := by
        abel
      rw [hsub] at hadj
      have hu_prev := glue_adj_inr_iff hr_trans.2.2 hr_trans.2.1 hadj
      have hm1 := f'.1.2 (-1)
      have h0' : (-1 : Fin k) + 1 = 0 := by abel
      rw [h0'] at hm1
      have hu_end := glue_adj_inr_iff f'.2.2 f'.2.1 hm1
      change (glueGraph H x N u).Adj (f'.1.1 ⟨r.1 + i.val, by omega⟩)
        (f'.1.1 ⟨r.1 + (0 : Fin (k - r.1)).val, by omega⟩)
      have heq_r : (⟨r.1 + (0 : Fin (k - r.1)).val, by omega⟩ : Fin k) =
          ⟨firstBlockLen f', hr_lt⟩ := by
        ext; dsimp only; rw [Fin.val_zero, add_zero, hr_eq]
      rw [hlast, hu_end, heq_r, ← hu_prev]
      exact hadj
  have ht0 : (t 0).isLeft = true := by
    have hr_trans := mem_transFinset_of_firstBlockLen_lt f' hr_lt
    rw [transFinset, Finset.mem_filter] at hr_trans
    have heq_r : (⟨r.1 + (0 : Fin (k - r.1)).val, by omega⟩ : Fin k) =
        ⟨firstBlockLen f', hr_lt⟩ := by
      ext; dsimp only; rw [Fin.val_zero, add_zero, hr_eq]
    dsimp only [t]
    rw [heq_r]
    exact hr_trans.2.1
  have htm1 : (t (-1)).isLeft = false := by
    have hidx : (⟨r.1 + (-1 : Fin (k - r.1)).val, by omega⟩ : Fin k) = -1 := by
      ext
      dsimp only
      rw [fin_neg_one_val, fin_neg_one_val]
      omega
    dsimp only [t]
    rw [hidx]
    exact f'.2.2
  ⟨⟨t, ht_adj⟩, ht0, htm1⟩

private def launchedOfBlock {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ} {u : Fin N}
    {k : ℕ} [NeZero k] (g : BlockSeq H x N u k) : LaunchedLoop H x N u k :=
  have hk := g.2.1
  have hadj : ∀ i : Fin k, (glueGraph H x N u).Adj (g.1 i) (g.1 (i + 1)) := by
    intro i
    by_cases hi : i.val + 1 < k
    · have hsucc : i + 1 = ⟨i.val + 1, hi⟩ :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hi])
      rw [hsucc]
      exact (g.2.2.2.2.2 i hi).1
    · have hik : i.val + 1 = k := by have := i.isLt; omega
      have hsucc : i + 1 = 0 := Fin.ext (by simp [Fin.val_add, hik])
      have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h0_eq : (0 : Fin k) = ⟨0, by omega⟩ := Fin.ext (by simp)
      rw [hsucc, hi_eq, g.2.2.2.2.1, h0_eq]
      exact g.2.2.2.1
  have h0 : (g.1 0).isLeft = true := by
    have h0_eq : (0 : Fin k) = ⟨0, by omega⟩ := Fin.ext (by simp)
    rw [h0_eq]
    exact g.2.2.1
  have hm1 : (g.1 (-1)).isLeft = false := by
    have hm1_eq : (-1 : Fin k) = ⟨k - 1, by omega⟩ := by
      ext; rw [fin_neg_one_val]
    rw [hm1_eq, g.2.2.2.2.1]
    rfl
  ⟨⟨g.1, hadj⟩, h0, hm1⟩

private theorem firstBlockLen_launchedOfBlock {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ}
    {u : Fin N} {k : ℕ} [NeZero k] (g : BlockSeq H x N u k) :
    firstBlockLen (launchedOfBlock g) = k := by
  dsimp only [firstBlockLen]
  have hempty : (transFinset (launchedOfBlock g).1).erase 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [Finset.mem_erase, transFinset, Finset.mem_filter] at hj
    have hj0 : 0 < j.val := by
      rcases Nat.eq_zero_or_pos j.val with h | h
      · exact absurd (Fin.ext h) hj.1
      · exact h
    have hk := g.2.1
    have hprev_eq := fin_sub_one_eq j hj0
    have hj_eq : j = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hfalse := (g.2.2.2.2.2 ⟨j.val - 1, by omega⟩ (by dsimp only; omega)).2
    have hp : ((launchedOfBlock g).1.1 (j - 1)).isLeft = false := hj.2.2.2
    rw [hprev_eq] at hp
    have hnext := hfalse hp
    rw [← hj_eq] at hnext
    have htrue : (g.1 j).isLeft = true := hj.2.2.1
    rw [hnext] at htrue
    exact Bool.noConfusion htrue
  simp [hempty]

private def launchedOfPair {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ} {u : Fin N}
    {k : ℕ} [NeZero k] (r : Finset.Ico 2 k) (g : BlockSeq H x N u r.1)
    (f'' : LaunchedLoop H x N u (k - r.1)) : LaunchedLoop H x N u k :=
  have hr_mem := Finset.mem_Ico.mp r.2
  let f : Fin k → GlueVert x N := fun i =>
    if hi : i.val < r.1 then g.1 ⟨i.val, hi⟩ else f''.1.1 ⟨i.val - r.1, by omega⟩
  have hf_adj : ∀ i : Fin k, (glueGraph H x N u).Adj (f i) (f (i + 1)) := by
    intro i
    by_cases hi : i.val + 1 < k
    · have hsucc : i + 1 = ⟨i.val + 1, hi⟩ :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hi])
      rw [hsucc]
      by_cases hi1 : i.val + 1 < r.1
      · have hi0 : i.val < r.1 := by omega
        simp only [f, hi0, hi1, ↓reduceDIte]
        exact (g.2.2.2.2.2 ⟨i.val, hi0⟩ hi1).1
      · by_cases hi0 : i.val < r.1
        · have hir : i.val = r.1 - 1 := by omega
          simp only [f, hi0, hi1, ↓reduceDIte]
          have hg_last : (⟨i.val, hi0⟩ : Fin r.1) = ⟨r.1 - 1, by have := g.2.1; omega⟩ :=
            Fin.ext hir
          have hz : (⟨i.val + 1 - r.1, by omega⟩ : Fin (k - r.1)) = 0 := by
            ext; rw [Fin.val_zero]; dsimp only; omega
          rw [hg_last, g.2.2.2.2.1, hz]
          have hm1 := f''.1.2 (-1)
          have h0' : (-1 : Fin (k - r.1)) + 1 = 0 := by abel
          rw [h0'] at hm1
          have hu_eq := glue_adj_inr_iff f''.2.2 f''.2.1 hm1
          simpa [hu_eq] using hm1
        · simp only [f, hi0, hi1, ↓reduceDIte]
          have h1v : ((1 : Fin (k - r.1)) : ℕ) = 1 := by
            simp [Nat.mod_eq_of_lt (by omega : 1 < k - r.1)]
          have hsucc_f : (⟨i.val - r.1, by omega⟩ : Fin (k - r.1)) + 1 =
              ⟨i.val + 1 - r.1, by omega⟩ := by
            ext
            simp only [Fin.val_add, h1v]
            rw [Nat.mod_eq_of_lt (by omega : i.val - r.1 + 1 < k - r.1)]
            omega
          have hadj := f''.1.2 ⟨i.val - r.1, by omega⟩
          rwa [hsucc_f] at hadj
    · have hik : i.val + 1 = k := by have := i.isLt; omega
      have hsucc : i + 1 = 0 := Fin.ext (by simp [Fin.val_add, hik])
      rw [hsucc]
      have hnot : ¬ (i.val < r.1) := by omega
      have h0r : (0 : Fin k).val < r.1 := by simp; omega
      simp only [f, hnot, h0r, ↓reduceDIte]
      have hm1_eq : (⟨i.val - r.1, by omega⟩ : Fin (k - r.1)) = -1 := by
        ext; dsimp only; rw [fin_neg_one_val]; omega
      have h0g : (⟨(0 : Fin k).val, h0r⟩ : Fin r.1) = ⟨0, by have := g.2.1; omega⟩ := by
        ext; simp
      have hm1 := f''.1.2 (-1)
      have h0' : (-1 : Fin (k - r.1)) + 1 = 0 := by abel
      rw [h0'] at hm1
      have hu_eq := glue_adj_inr_iff f''.2.2 f''.2.1 hm1
      rw [hm1_eq, hu_eq, h0g]
      exact g.2.2.2.1
  have h0 : (f 0).isLeft = true := by
    have h0r : (0 : Fin k).val < r.1 := by simp; omega
    have h0g : (⟨(0 : Fin k).val, h0r⟩ : Fin r.1) = ⟨0, by have := g.2.1; omega⟩ := by
      ext; simp
    simp only [f, h0r, ↓reduceDIte, h0g]
    exact g.2.2.1
  have hm1 : (f (-1)).isLeft = false := by
    have hnot : ¬ ((-1 : Fin k).val < r.1) := by rw [fin_neg_one_val]; omega
    have hm1_eq : (⟨(-1 : Fin k).val - r.1, by omega⟩ : Fin (k - r.1)) = -1 := by
      ext
      dsimp only
      rw [fin_neg_one_val, fin_neg_one_val]
      omega
    simp only [f, hnot, ↓reduceDIte, hm1_eq]
    exact f''.2.2
  ⟨⟨f, hf_adj⟩, h0, hm1⟩

private theorem firstBlockLen_launchedOfPair {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ}
    {u : Fin N} {k : ℕ} [NeZero k] (r : Finset.Ico 2 k) (g : BlockSeq H x N u r.1)
    (f'' : LaunchedLoop H x N u (k - r.1)) :
    firstBlockLen (launchedOfPair r g f'') = r.1 := by
  have hr_mem := Finset.mem_Ico.mp r.2
  let f' := launchedOfPair r g f''
  have hrt : (⟨r.1, hr_mem.2⟩ : Fin k) ∈ transFinset f'.1 := by
    rw [transFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hnot : ¬ (r.1 < r.1) := lt_irrefl _
      have hz : (⟨r.1 - r.1, by omega⟩ : Fin (k - r.1)) = 0 := by ext; simp
      change
        (if hi : r.1 < r.1 then g.1 ⟨r.1, hi⟩ else f''.1.1 ⟨r.1 - r.1, by omega⟩).isLeft =
        true
      simp only [hnot, ↓reduceDIte, hz]
      exact f''.2.1
    · rw [fin_sub_one_eq ⟨r.1, hr_mem.2⟩ (by dsimp only; omega)]
      have hlt : (⟨r.1, hr_mem.2⟩ : Fin k).val - 1 < r.1 := by dsimp only; omega
      have hlast : (⟨(⟨r.1, hr_mem.2⟩ : Fin k).val - 1, hlt⟩ : Fin r.1) =
          ⟨r.1 - 1, by have := g.2.1; omega⟩ := by
        ext; rfl
      change (if hi : (⟨r.1, hr_mem.2⟩ : Fin k).val - 1 < r.1 then
          g.1 ⟨_, hi⟩ else _).isLeft = false
      simp only [hlt, ↓reduceDIte, hlast, g.2.2.2.2.1]
      rfl
  have hr_ne0 : (⟨r.1, hr_mem.2⟩ : Fin k) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hle := firstBlockLen_min f' hr_ne0 hrt
  have hge : r.1 ≤ firstBlockLen f' := by
    by_contra hlt
    have hlt' : firstBlockLen f' < k := by omega
    have hmin_mem := mem_transFinset_of_firstBlockLen_lt f' hlt'
    rw [transFinset, Finset.mem_filter] at hmin_mem
    have hbounds := firstBlockLen_bounds f'
    have hlt_r : firstBlockLen f' < r.1 := by omega
    rw [fin_sub_one_eq ⟨firstBlockLen f', hlt'⟩ (by dsimp only; omega)] at hmin_mem
    have hlt_prev : firstBlockLen f' - 1 < r.1 := by omega
    have hfalse : (g.1 ⟨firstBlockLen f' - 1, hlt_prev⟩).isLeft = false := by
      have hp : (f'.1.1 ⟨firstBlockLen f' - 1, by omega⟩).isLeft = false := hmin_mem.2.2
      change (if hi : (firstBlockLen f' - 1) < r.1 then g.1 ⟨_, hi⟩ else _).isLeft = false at hp
      simp only [hlt_prev, ↓reduceDIte] at hp
      exact hp
    have hstep := (g.2.2.2.2.2 ⟨firstBlockLen f' - 1, hlt_prev⟩ (by dsimp only; omega)).2 hfalse
    have htrue : (g.1 ⟨firstBlockLen f', hlt_r⟩).isLeft = true := by
      have ht : (f'.1.1 ⟨firstBlockLen f', hlt'⟩).isLeft = true := hmin_mem.2.1
      change (if hi : firstBlockLen f' < r.1 then g.1 ⟨_, hi⟩ else _).isLeft = true at ht
      simp only [hlt_r, ↓reduceDIte] at ht
      exact ht
    have heq_next : (⟨(⟨firstBlockLen f' - 1, hlt_prev⟩ : Fin r.1).val + 1,
        by dsimp only; omega⟩ : Fin r.1) = ⟨firstBlockLen f', hlt_r⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [heq_next] at hstep
    rw [hstep] at htrue
    exact Bool.noConfusion htrue
  exact le_antisymm hle hge

private theorem sigma_launchedPair_ext {V : Type*} {H : SimpleGraph V} {x : V} {N : ℕ}
    {u : Fin N} {k : ℕ} {r₁ r₂ : Finset.Ico 2 k} (hr : r₁ = r₂)
    {p₁ : BlockSeq H x N u r₁.1 × LaunchedLoop H x N u (k - r₁.1)}
    {p₂ : BlockSeq H x N u r₂.1 × LaunchedLoop H x N u (k - r₂.1)}
    (hg : ∀ i : ℕ, (hi1 : i < r₁.1) → (hi2 : i < r₂.1) →
      p₁.1.1 ⟨i, hi1⟩ = p₂.1.1 ⟨i, hi2⟩)
    (hf : ∀ j : ℕ, (hj1 : j < k - r₁.1) → (hj2 : j < k - r₂.1) →
      p₁.2.1.1 ⟨j, hj1⟩ = p₂.2.1.1 ⟨j, hj2⟩) :
    (⟨r₁, p₁⟩ :
      Σ r : Finset.Ico 2 k, BlockSeq H x N u r.1 × LaunchedLoop H x N u (k - r.1)) =
      ⟨r₂, p₂⟩ := by
  subst hr
  congr 1
  refine Prod.ext ?_ ?_
  · apply Subtype.ext; funext i; exact hg i.val i.isLt i.isLt
  · apply Subtype.ext; apply Subtype.ext; funext j; exact hf j.val j.isLt j.isLt

private def launchedLoopEquiv {V : Type*} (H : SimpleGraph V) (x : V) (N : ℕ)
    (u : Fin N) (k : ℕ) [NeZero k] :
    LaunchedLoop H x N u k ≃
      BlockSeq H x N u k ⊕
        Σ r : Finset.Ico 2 k,
          BlockSeq H x N u r.1 × LaunchedLoop H x N u (k - r.1) where
  toFun f' :=
    if hlt : firstBlockLen f' < k then
      have hge := (firstBlockLen_bounds f').1
      let r : Finset.Ico 2 k := ⟨firstBlockLen f', Finset.mem_Ico.mpr ⟨hge, hlt⟩⟩
      .inr ⟨r, launchedToBlock f' rfl, launchedTail f' r rfl⟩
    else
      have hle := (firstBlockLen_bounds f').2
      .inl (launchedToBlock f' (by omega))
  invFun
    | .inl g => launchedOfBlock g
    | .inr ⟨r, g, f''⟩ => launchedOfPair r g f''
  left_inv f' := by
    dsimp only
    split_ifs with hlt
    · apply Subtype.ext; apply Subtype.ext; funext i
      dsimp only [launchedOfPair, launchedToBlock, launchedTail]
      split_ifs with hi
      · rfl
      · exact congrArg f'.1.1 (Fin.ext (by dsimp only; omega))
    · apply Subtype.ext; apply Subtype.ext; funext i
      rfl
  right_inv
    | .inl g => by
      have hnot : ¬ (firstBlockLen (launchedOfBlock g) < k) := by
        rw [firstBlockLen_launchedOfBlock]
        exact lt_irrefl _
      dsimp only
      split_ifs
      congr 1
    | .inr ⟨r, g, f''⟩ => by
      have hr_mem := Finset.mem_Ico.mp r.2
      have hlen : firstBlockLen (launchedOfPair r g f'') = r.1 :=
        firstBlockLen_launchedOfPair r g f''
      have hlt : firstBlockLen (launchedOfPair r g f'') < k := by rw [hlen]; exact hr_mem.2
      dsimp only
      split_ifs
      congr 1
      have hr_eq : (⟨firstBlockLen (launchedOfPair r g f''),
          Finset.mem_Ico.mpr ⟨(firstBlockLen_bounds _).1, hlt⟩⟩ : Finset.Ico 2 k) = r :=
        Subtype.ext hlen
      refine sigma_launchedPair_ext hr_eq (fun i hi1 hi2 => ?_) (fun j hj1 hj2 => ?_)
      · change (launchedOfPair r g f'').1.1 ⟨i, by omega⟩ = g.1 ⟨i, hi2⟩
        dsimp only [launchedOfPair]
        have hir : i < r.1 := hi2
        split_ifs
        exact congrArg g.1 (Fin.ext rfl)
      · have hidx_eq : (⟨firstBlockLen (launchedOfPair r g f'') + j, by
            have := hj1; dsimp only at this; rw [hlen] at this; omega⟩ : Fin k) =
            ⟨r.1 + j, by omega⟩ :=
          Fin.ext (by dsimp only; exact hlen ▸ rfl)
        change (launchedOfPair r g f'').1.1
            ⟨firstBlockLen (launchedOfPair r g f'') + j, _⟩ = f''.1.1 ⟨j, hj2⟩
        rw [hidx_eq]
        dsimp only [launchedOfPair]
        have hnot : ¬ (r.1 + j < r.1) := by omega
        split_ifs
        exact congrArg f''.1.1 (Fin.ext (by dsimp only; omega))

private theorem card_blockSeq_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (N : ℕ) [NeZero N] (u : Fin N)
    {r : ℕ} (hr : 2 ≤ r) :
    Fintype.card (BlockSeq H x N 0 r) ≤ Fintype.card (BlockSeq H x N u r) := by
  classical
  rw [Fintype.card_congr (blockSeqEquiv H x N 0 hr),
    Fintype.card_congr (blockSeqEquiv H x N u hr), Fintype.card_sigma, Fintype.card_sigma]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Fintype.card_prod, Fintype.card_prod]
  exact Nat.mul_le_mul_left _ (pathGraph_closedWalk_zero_le N u (r - 2 - m.val))

private theorem card_blockSeq_four_lt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (hdeg : 1 ≤ H.degree x)
    (N : ℕ) [NeZero N] (u : Fin N) (hu0 : 0 < u.val) (huN : u.val + 1 < N) :
    Fintype.card (BlockSeq H x N 0 4) < Fintype.card (BlockSeq H x N u 4) := by
  classical
  rw [Fintype.card_congr (blockSeqEquiv H x N 0 (by omega)),
    Fintype.card_congr (blockSeqEquiv H x N u (by omega)), Fintype.card_sigma, Fintype.card_sigma]
  refine Finset.sum_lt_sum (fun m _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_le_mul_left _ (pathGraph_closedWalk_zero_le N u _)
  · rw [Fintype.card_prod, Fintype.card_prod]
    change Fintype.card (LeftBlock H x 0) *
        Fintype.card { q : (SimpleGraph.pathGraph N).Walk 0 0 | q.length = 2 } <
      Fintype.card (LeftBlock H x 0) *
        Fintype.card { q : (SimpleGraph.pathGraph N).Walk u u | q.length = 2 }
    rw [leftBlock_zero_card, pathGraph_length_two_card, pathGraph_length_two_card,
      show (0 : Fin N) = ⟨0, by omega⟩ from rfl,
      pathGraph_degree_zero (by omega : 2 ≤ N), pathGraph_degree_mid u hu0 huN]
    omega

private theorem launchedLoop_one_isEmpty {V : Type*} (H : SimpleGraph V) (x : V) (N : ℕ)
    (u : Fin N) : IsEmpty (LaunchedLoop H x N u 1) := by
  refine ⟨fun f' => ?_⟩
  have h0eq : (0 : Fin 1) = (-1 : Fin 1) := Subsingleton.elim _ _
  have htrue : (f'.1.1 (-1)).isLeft = true :=
    (congrArg (fun j : Fin 1 => (f'.1.1 j).isLeft) h0eq).symm.trans f'.2.1
  have hfalse := f'.2.2
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

private theorem card_launchedLoop_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (N : ℕ) [NeZero N] (u : Fin N) :
    ∀ (k : ℕ) [NeZero k],
      Fintype.card (LaunchedLoop H x N 0 k) ≤ Fintype.card (LaunchedLoop H x N u k) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk_nz
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
    · exact absurd rfl (NeZero.ne 0)
    · have := launchedLoop_one_isEmpty H x N 0
      have := launchedLoop_one_isEmpty H x N u
      simp
    · rw [Fintype.card_congr (launchedLoopEquiv H x N 0 k),
        Fintype.card_congr (launchedLoopEquiv H x N u k),
        Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
      refine Nat.add_le_add (card_blockSeq_le H x N u hk2) (Finset.sum_le_sum fun r _ => ?_)
      have hr_mem := Finset.mem_Ico.mp r.2
      rw [Fintype.card_prod, Fintype.card_prod]
      exact Nat.mul_le_mul (card_blockSeq_le H x N u hr_mem.1) (ih (k - r.1) (by omega))

private theorem card_mixedLoop_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (N : ℕ) (u : Fin N)
    (k : ℕ) [NeZero k] :
    Fintype.card (MixedLoop H x N u k) =
      k * Fintype.card (BlockSeq H x N u k) +
        ∑ r : Finset.Ico 2 k,
          r.1 * Fintype.card (BlockSeq H x N u r.1) *
            Fintype.card (LaunchedLoop H x N u (k - r.1)) := by
  classical
  rw [Fintype.card_congr (mixedLoopEquivLaunched H x N u k), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Equiv.sum_comp (launchedLoopEquiv H x N u k).symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  dsimp only [launchedLoopEquiv]
  congr 1
  · simp [firstBlockLen_launchedOfBlock]
    ring
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp [firstBlockLen_launchedOfPair, mul_assoc]
    ring

private theorem card_mixedLoop_one_isEmpty {V : Type*} (H : SimpleGraph V) (x : V) (N : ℕ)
    (u : Fin N) : IsEmpty (MixedLoop H x N u 1) := by
  refine ⟨fun ⟨_, ⟨tL, htL⟩, ⟨tR, htR⟩⟩ => ?_⟩
  have heq : tL = tR := Subsingleton.elim tL tR
  rw [heq, htR] at htL
  exact Bool.noConfusion htL

private theorem card_mixedLoop_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (N : ℕ) [NeZero N] (u : Fin N)
    (k : ℕ) [NeZero k] :
    Fintype.card (MixedLoop H x N 0 k) ≤ Fintype.card (MixedLoop H x N u k) := by
  classical
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
  · exact absurd rfl (NeZero.ne 0)
  · have := card_mixedLoop_one_isEmpty H x N 0
    have := card_mixedLoop_one_isEmpty H x N u
    simp
  · rw [card_mixedLoop_eq H x N 0 k, card_mixedLoop_eq H x N u k]
    refine Nat.add_le_add (Nat.mul_le_mul_left k (card_blockSeq_le H x N u hk2))
      (Finset.sum_le_sum fun r _ => ?_)
    have hr_mem := Finset.mem_Ico.mp r.2
    refine Nat.mul_le_mul ?_ (card_launchedLoop_le H x N u (k - r.1))
    exact Nat.mul_le_mul_left r.1 (card_blockSeq_le H x N u hr_mem.1)

private theorem card_mixedLoop_four_lt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (hdeg : 1 ≤ H.degree x)
    (N : ℕ) [NeZero N] (u : Fin N) (hu0 : 0 < u.val) (huN : u.val + 1 < N) :
    Fintype.card (MixedLoop H x N 0 4) < Fintype.card (MixedLoop H x N u 4) := by
  classical
  rw [card_mixedLoop_eq H x N 0 4, card_mixedLoop_eq H x N u 4]
  refine Nat.add_lt_add_of_lt_of_le ?_ (Finset.sum_le_sum fun r _ => ?_)
  · exact Nat.mul_lt_mul_of_pos_left (card_blockSeq_four_lt H x hdeg N u hu0 huN) (by omega)
  · have hr_mem := Finset.mem_Ico.mp r.2
    refine Nat.mul_le_mul ?_ (card_launchedLoop_le H x N u (4 - r.1))
    exact Nat.mul_le_mul_left r.1 (card_blockSeq_le H x N u hr_mem.1)

private theorem glueGraph_closedWalkCount_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (N : ℕ) [NeZero N] (u : Fin N) (k : ℕ) :
    closedWalkCount (glueGraph H x N 0) k ≤ closedWalkCount (glueGraph H x N u) k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · unfold closedWalkCount
    refine Finset.sum_le_sum fun v _ => le_of_eq (Fintype.card_congr ?_)
    exact
      { toFun := fun _ => ⟨.nil, rfl⟩
        invFun := fun _ => ⟨.nil, rfl⟩
        left_inv := fun ⟨p, hp⟩ => by
          cases p with
          | nil => rfl
          | cons _ _ => simp at hp
        right_inv := fun ⟨q, hq⟩ => by
          cases q with
          | nil => rfl
          | cons _ _ => simp at hq }
  · have : NeZero k := ⟨hk.ne'⟩
    rw [closedWalkCount_eq_card_closedLoop _ k, closedWalkCount_eq_card_closedLoop _ k,
      Fintype.card_congr (closedLoopGlueSplit H x N 0 k),
      Fintype.card_congr (closedLoopGlueSplit H x N u k),
      Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
    refine Nat.add_le_add_left (Nat.add_le_add_left (card_mixedLoop_le H x N u k) _) _

private theorem glueGraph_closedWalkCount_four_lt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (hdeg : 1 ≤ H.degree x)
    (N : ℕ) [NeZero N] (u : Fin N) (hu0 : 0 < u.val) (huN : u.val + 1 < N) :
    closedWalkCount (glueGraph H x N 0) 4 < closedWalkCount (glueGraph H x N u) 4 := by
  classical
  rw [closedWalkCount_eq_card_closedLoop _ 4, closedWalkCount_eq_card_closedLoop _ 4,
    Fintype.card_congr (closedLoopGlueSplit H x N 0 4),
    Fintype.card_congr (closedLoopGlueSplit H x N u 4),
    Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
  exact Nat.add_lt_add_left
    (Nat.add_lt_add_left (card_mixedLoop_four_lt H x hdeg N u hu0 huN) _) _

open Classical in
private theorem glueGraph_walkToRoot {V : Type*} (H : SimpleGraph V) (x : V)
    (N : ℕ) (u : Fin N) : ∀ {z : V}, H.Walk z x → (hz : z ≠ x) →
    (glueGraph H x N u).Reachable (.inr u) (.inl ⟨z, hz⟩)
  | _, .nil, hz => absurd rfl hz
  | z, @SimpleGraph.Walk.cons _ _ _ y _ hadj q, hz =>
    if hy : y = x then
      have hstep : (glueGraph H x N u).Adj (.inr u) (.inl ⟨z, hz⟩) :=
        ⟨rfl, (hy ▸ hadj).symm⟩
      hstep.reachable
    else
      have hstep : (glueGraph H x N u).Adj (.inl ⟨z, hz⟩) (.inl ⟨y, hy⟩) := hadj
      (glueGraph_walkToRoot H x N u q hy).trans hstep.reachable.symm

private theorem glueGraph_reachable_root {V : Type*} (H : SimpleGraph V) (hH : H.Connected)
    (x : V) (N : ℕ) (u : Fin N) (v : GlueVert x N) :
    (glueGraph H x N u).Reachable (.inr u) v := by
  cases v with
  | inl a =>
    obtain ⟨w⟩ := hH a.1 x
    exact glueGraph_walkToRoot H x N u w a.2
  | inr j =>
    have hN : N ≠ 0 := by intro h0; subst h0; exact Fin.elim0 u
    have hP : (SimpleGraph.pathGraph N).Connected :=
      (SimpleGraph.isTree_pathGraph.mpr hN).connected
    obtain ⟨w⟩ := hP u j
    exact ⟨w.map ⟨Sum.inr, fun h => h⟩⟩

private theorem glueGraph_connected {V : Type*} (H : SimpleGraph V) (hH : H.Connected)
    (x : V) (N : ℕ) (u : Fin N) : (glueGraph H x N u).Connected :=
  { preconnected := fun v₁ v₂ =>
      (glueGraph_reachable_root H hH x N u v₁).symm.trans
        (glueGraph_reachable_root H hH x N u v₂)
    nonempty := ⟨.inr u⟩ }

private theorem glueGraph_degree_inl {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (N : ℕ) (u : Fin N)
    (a : { v : V // v ≠ x }) :
    (glueGraph H x N u).degree (.inl a) = H.degree a.1 := by
  classical
  rw [← (glueGraph H x N u).card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree,
    ← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨v, hv⟩ =>
        ⟨Sum.elim (fun b : { v : V // v ≠ x } => b.1) (fun _ : Fin N => x) v, by
          cases v with
          | inl b =>
            exact (H.mem_neighborFinset _ _).mpr
              (((glueGraph H x N u).mem_neighborFinset _ _).mp hv)
          | inr i =>
            exact (H.mem_neighborFinset _ _).mpr
              ((((glueGraph H x N u).mem_neighborFinset _ _).mp hv).1)⟩
      invFun := fun ⟨y, hy⟩ =>
        ⟨if h : y = x then .inr u else .inl ⟨y, h⟩, by
          split_ifs with h
          · exact ((glueGraph H x N u).mem_neighborFinset _ _).mpr
              ⟨(H.mem_neighborFinset _ _).mp (h ▸ hy), rfl⟩
          · exact ((glueGraph H x N u).mem_neighborFinset _ _).mpr
              ((H.mem_neighborFinset _ _).mp hy)⟩
      left_inv := fun ⟨v, hv⟩ => by
        cases v with
        | inl b => apply Subtype.ext; simp [b.2]
        | inr i =>
          apply Subtype.ext
          have hadj := ((glueGraph H x N u).mem_neighborFinset _ _).mp hv
          simp [hadj.2.symm]
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        dsimp only
        split_ifs with h
        · exact h.symm
        · rfl }

private theorem glueGraph_degree_inr_ne {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (N : ℕ) (u i : Fin N) (hi : i ≠ u) :
    (glueGraph H x N u).degree (.inr i) = (SimpleGraph.pathGraph N).degree i := by
  classical
  rw [← (glueGraph H x N u).card_neighborFinset_eq_degree,
    ← (SimpleGraph.pathGraph N).card_neighborFinset_eq_degree,
    ← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨v, hv⟩ =>
        match v, hv with
        | .inl b, hb =>
          False.elim (hi (((glueGraph H x N u).mem_neighborFinset _ _).mp hb).1)
        | .inr j, hb =>
          ⟨j, ((SimpleGraph.pathGraph N).mem_neighborFinset _ _).mpr
            (((glueGraph H x N u).mem_neighborFinset _ _).mp hb)⟩
      invFun := fun ⟨j, hj⟩ =>
        ⟨.inr j, ((glueGraph H x N u).mem_neighborFinset _ _).mpr
          (((SimpleGraph.pathGraph N).mem_neighborFinset _ _).mp hj)⟩
      left_inv := fun ⟨v, hv⟩ => by
        cases v with
        | inl b => exact False.elim (hi (((glueGraph H x N u).mem_neighborFinset _ _).mp hv).1)
        | inr j => rfl
      right_inv := fun ⟨j, hj⟩ => rfl }

private theorem glueGraph_degree_inr_root {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (N : ℕ) (u : Fin N) :
    (glueGraph H x N u).degree (.inr u) = H.degree x + (SimpleGraph.pathGraph N).degree u := by
  classical
  rw [← (glueGraph H x N u).card_neighborFinset_eq_degree,
    ← H.card_neighborFinset_eq_degree,
    ← (SimpleGraph.pathGraph N).card_neighborFinset_eq_degree,
    ← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_sum]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨v, hv⟩ =>
        match v, hv with
        | .inl b, hb =>
          .inl ⟨b.1, (H.mem_neighborFinset _ _).mpr
            ((((glueGraph H x N u).mem_neighborFinset _ _).mp hb).2)⟩
        | .inr j, hb =>
          .inr ⟨j, ((SimpleGraph.pathGraph N).mem_neighborFinset _ _).mpr
            (((glueGraph H x N u).mem_neighborFinset _ _).mp hb)⟩
      invFun := fun
        | .inl ⟨y, hy⟩ =>
          have hadj := (H.mem_neighborFinset _ _).mp hy
          ⟨.inl ⟨y, (H.ne_of_adj hadj).symm⟩,
            ((glueGraph H x N u).mem_neighborFinset _ _).mpr ⟨rfl, hadj⟩⟩
        | .inr ⟨j, hj⟩ =>
          ⟨.inr j, ((glueGraph H x N u).mem_neighborFinset _ _).mpr
            (((SimpleGraph.pathGraph N).mem_neighborFinset _ _).mp hj)⟩
      left_inv := fun ⟨v, hv⟩ => by cases v <;> rfl
      right_inv := fun
        | .inl ⟨y, hy⟩ => rfl
        | .inr ⟨j, hj⟩ => rfl }

private theorem glueGraph_isTree {V : Type*} [Finite V]
    (H : SimpleGraph V) (hH : H.IsTree) (x : V)
    (N : ℕ) [NeZero N] (u : Fin N) : (glueGraph H x N u).IsTree := by
  classical
  have := Fintype.ofFinite V
  have hconn := glueGraph_connected H hH.connected x N u
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hsplit :
      ∀ f : V → ℕ, (∑ a : { v : V // v ≠ x }, f a.1) + f x = ∑ v : V, f v := by
    intro f
    have heq := Fintype.sum_equiv (Equiv.sumCompl fun v : V => v = x)
      (fun s => match s with | .inl a => f a.1 | .inr b => f b.1) f
      (fun s => by cases s <;> rfl)
    rw [Fintype.sum_sum_type, Fintype.sum_unique, add_comm] at heq
    convert heq using 2
  have hdeg_sum :
      ∑ v : GlueVert x N, (glueGraph H x N u).degree v =
        (∑ v : V, H.degree v) + ∑ i : Fin N, (SimpleGraph.pathGraph N).degree i := by
    rw [Fintype.sum_sum_type]
    have hL : ∑ a : { v : V // v ≠ x }, (glueGraph H x N u).degree (.inl a) =
        ∑ a : { v : V // v ≠ x }, H.degree a.1 :=
      Finset.sum_congr rfl fun a _ => glueGraph_degree_inl H x N u a
    have hR : ∑ i : Fin N, (glueGraph H x N u).degree (.inr i) =
        H.degree x + ∑ i : Fin N, (SimpleGraph.pathGraph N).degree i := by
      have hi : ∀ i : Fin N, (glueGraph H x N u).degree (.inr i) =
          (if i = u then H.degree x else 0) + (SimpleGraph.pathGraph N).degree i := by
        intro i
        by_cases hiu : i = u
        · subst hiu; simp [glueGraph_degree_inr_root]
        · simp [hiu, glueGraph_degree_inr_ne H x N u i hiu]
      simp_rw [hi, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hL, hR, ← add_assoc, hsplit (fun v => H.degree v)]
  have hedge : Finset.card (glueGraph H x N u).edgeFinset =
      Finset.card H.edgeFinset + Finset.card (SimpleGraph.pathGraph N).edgeFinset := by
    have h2 : 2 * Finset.card (glueGraph H x N u).edgeFinset =
        2 * (Finset.card H.edgeFinset + Finset.card (SimpleGraph.pathGraph N).edgeFinset) := by
      rw [mul_add, ← SimpleGraph.sum_degrees_eq_twice_card_edges,
        ← SimpleGraph.sum_degrees_eq_twice_card_edges,
        ← SimpleGraph.sum_degrees_eq_twice_card_edges, hdeg_sum]
    omega
  have hP_tree : (SimpleGraph.pathGraph N).IsTree :=
    SimpleGraph.isTree_pathGraph.mpr (NeZero.ne N)
  have hH_card := hH.card_edgeFinset
  have hP_card := hP_tree.card_edgeFinset
  have hV_glue : Fintype.card (GlueVert x N) + 1 = Fintype.card V + N := by
    have hcompl := Fintype.card_congr (Equiv.sumCompl fun v : V => v = x)
    have hne_card : Fintype.card { v : V // v ≠ x } = Fintype.card { v : V // ¬ v = x } := rfl
    rw [Fintype.card_sum, Fintype.card_unique, add_comm] at hcompl
    rw [Fintype.card_sum, Fintype.card_fin, hne_card]
    omega
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    SimpleGraph.card_edgeSet, hedge]
  simp only [Fintype.card_fin] at hP_card
  omega

private theorem glueGraph_sum_degree_sq_lt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (hdeg : 1 ≤ H.degree x)
    (N : ℕ) [NeZero N] (u : Fin N) (hu0 : 0 < u.val) (huN : u.val + 1 < N) :
    ∑ v : GlueVert x N, (glueGraph H x N 0).degree v ^ 2 <
      ∑ v : GlueVert x N, (glueGraph H x N u).degree v ^ 2 := by
  classical
  have hN3 : 3 ≤ N := by omega
  have hu_ne0 : u ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_zero] at hv
    omega
  have h0_eq : (0 : Fin N) = ⟨0, NeZero.pos N⟩ := rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hL : ∑ a : { v : V // v ≠ x }, (glueGraph H x N 0).degree (.inl a) ^ 2 =
      ∑ a : { v : V // v ≠ x }, (glueGraph H x N u).degree (.inl a) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [glueGraph_degree_inl, glueGraph_degree_inl]
  rw [hL]
  refine Nat.add_lt_add_left ?_ _
  have hsplit : ∀ f : Fin N → ℕ,
      ∑ i : Fin N, f i = f 0 + f u + ∑ i ∈ (Finset.univ.erase 0).erase u, f i := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0),
      ← Finset.add_sum_erase (Finset.univ.erase 0) f
        (Finset.mem_erase.mpr ⟨hu_ne0, Finset.mem_univ u⟩)]
    omega
  rw [hsplit, hsplit]
  have hrest :
      ∑ i ∈ (Finset.univ.erase 0).erase u, (glueGraph H x N 0).degree (.inr i) ^ 2 =
        ∑ i ∈ (Finset.univ.erase 0).erase u, (glueGraph H x N u).degree (.inr i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    rw [glueGraph_degree_inr_ne H x N 0 i hi.2.1, glueGraph_degree_inr_ne H x N u i hi.1]
  rw [hrest]
  refine Nat.add_lt_add_right ?_ _
  rw [glueGraph_degree_inr_root H x N 0, glueGraph_degree_inr_ne H x N 0 u hu_ne0,
    glueGraph_degree_inr_ne H x N u 0 hu_ne0.symm, glueGraph_degree_inr_root H x N u,
    h0_eq, pathGraph_degree_zero (by omega : 2 ≤ N), pathGraph_degree_mid u hu0 huN]
  nlinarith

end PathExtremality

section TreeSurgery

open Classical in
private theorem exists_adj_mem_support_notMem_support {V : Type*} {G : SimpleGraph V}
    (S : Set V) : ∀ {a b : V}, (w : G.Walk a b) → a ∈ S → b ∉ S →
    ∃ y ∈ S, ∃ z ∉ S, G.Adj y z ∧ y ∈ w.support ∧ z ∈ w.support
  | _, _, .nil, ha, hb => absurd ha hb
  | a, _, @SimpleGraph.Walk.cons _ _ _ c _ hadj q, ha, hb =>
    if hc : c ∈ S then
      let ⟨y, hyS, z, hzS, hyz, hyw, hzw⟩ :=
        exists_adj_mem_support_notMem_support S q hc hb
      ⟨y, hyS, z, hzS, hyz, q.support_subset_support_cons hadj hyw,
        q.support_subset_support_cons hadj hzw⟩
    else
      ⟨a, ha, c, hc, hadj, SimpleGraph.Walk.start_mem_support _, by simp⟩

private theorem exists_path_length_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : ∃ p : T.Walk u v, p.IsPath ∧ p.length = T.dist u v := by
  classical
  obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hp : w.bypass.IsPath := w.bypass_isPath
  have hle : w.bypass.length ≤ w.length := w.length_bypass_le_length
  have hge : T.dist u v ≤ w.bypass.length := T.dist_le w.bypass
  exact ⟨w.bypass, hp, by omega⟩

private theorem isTree_iso_pathGraph_of_degree_le_two_at_root {W : Type*}
    [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (hT : T.IsTree) (hdeg : ∀ v : W, T.degree v ≤ 2)
    (r : W) (hr : T.degree r ≤ 1) :
    ∃ e : SimpleGraph.pathGraph (Fintype.card W) ≃g T,
      e ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ = r := by
  classical
  have : Nonempty W := ⟨r⟩
  let s : Set ℕ := { k | ∃ v : W, ∃ p : T.Walk r v, p.IsPath ∧ p.length = k }
  have hs_fin : s.Finite :=
    Set.finite_le_nat (Fintype.card W) |>.subset fun k ⟨_, _, hp, hk⟩ =>
      hk ▸ hp.length_lt.le
  have hs_ne : s.Nonempty := ⟨0, r, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  let sFin := hs_fin.toFinset
  have hsFin_ne : sFin.Nonempty := hs_fin.toFinset_nonempty.mpr hs_ne
  obtain ⟨v, p, hp, hlen_m⟩ := hs_fin.mem_toFinset.mp (Finset.max'_mem sFin hsFin_ne)
  have hlen_max : ∀ w : W, ∀ q : T.Walk r w, q.IsPath → q.length ≤ p.length := by
    intro w q hq
    rw [hlen_m]
    exact Finset.le_max' sFin q.length (hs_fin.mem_toFinset.mpr ⟨w, q, hq, rfl⟩)
  have hcover : ∀ z : W, z ∈ p.support := by
    intro z
    by_contra hz
    obtain ⟨w_conn⟩ := hT.connected r z
    obtain ⟨y, hy_sup, x, hx_sup, hyx, _, _⟩ :=
      exists_adj_mem_support_notMem_support { u | u ∈ p.support } w_conn
        (SimpleGraph.Walk.start_mem_support p) hz
    obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy_sup
    rcases lt_or_eq_of_le hi_le with hi_lt | hi_end
    · rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · have hyr : y = r := by simpa using hi_eq.symm
        subst hyr
        let y₁ := p.getVert 1
        have hadj1 : T.Adj y y₁ := by
          simpa [SimpleGraph.Walk.getVert_zero] using p.adj_getVert_succ hi_lt
        have hy1_sup : y₁ ∈ p.support :=
          SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr ⟨1, rfl, hi_lt⟩
        have hne : x ≠ y₁ := fun h => hx_sup (h ▸ hy1_sup)
        have hpair : {x, y₁} ⊆ T.neighborFinset y := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rw [SimpleGraph.mem_neighborFinset]
          rcases ha with rfl | rfl <;> assumption
        have h2 : 2 ≤ T.degree y := by
          rw [← T.card_neighborFinset_eq_degree, ← Finset.card_pair hne]
          exact Finset.card_le_card hpair
        omega
      · let y₀ := p.getVert (i - 1)
        let y₂ := p.getVert (i + 1)
        have hadj0 : T.Adj y y₀ := by
          have h := (p.adj_getVert_succ (by omega : i - 1 < p.length)).symm
          rw [show i - 1 + 1 = i by omega, hi_eq] at h
          exact h
        have hadj2 : T.Adj y y₂ := by
          have h := p.adj_getVert_succ hi_lt
          rwa [hi_eq] at h
        have hy0_sup : y₀ ∈ p.support :=
          SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr ⟨i - 1, rfl, by omega⟩
        have hy2_sup : y₂ ∈ p.support :=
          SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr ⟨i + 1, rfl, hi_lt⟩
        have hne0x : y₀ ≠ x := fun h => hx_sup (h ▸ hy0_sup)
        have hne2x : y₂ ≠ x := fun h => hx_sup (h ▸ hy2_sup)
        have hne02 : y₀ ≠ y₂ := by
          intro h
          have hinj := hp.getVert_injOn (by simp; omega : i - 1 ∈ {k | k ≤ p.length})
            (by simp; omega : i + 1 ∈ {k | k ≤ p.length}) h
          omega
        have htri : {y₀, y₂, x} ⊆ T.neighborFinset y := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rw [SimpleGraph.mem_neighborFinset]
          rcases ha with rfl | rfl | rfl <;> assumption
        have h3 : 3 ≤ T.degree y := by
          have hcard : Finset.card ({y₀, y₂, x} : Finset W) = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hne2x]
            simp [hne02, hne0x]
          rw [← T.card_neighborFinset_eq_degree, ← hcard]
          exact Finset.card_le_card htri
        have hdy := hdeg y
        omega
    · subst hi_end
      have hyv : y = v := by simpa [SimpleGraph.Walk.getVert_length] using hi_eq.symm
      subst hyv
      have hlen := hlen_max x (p.concat hyx) (hp.concat hx_sup hyx)
      rw [SimpleGraph.Walk.length_concat] at hlen
      omega
  have hlen_card : p.length + 1 = Fintype.card W := by
    have huniv : p.support.toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun z => List.mem_toFinset.mpr (hcover z)
    have hcard := congrArg Finset.card huniv
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support,
      Finset.card_univ] at hcard
    exact hcard
  let φ : SimpleGraph.pathGraph (Fintype.card W) →g T :=
    { toFun := fun i => p.getVert i.val
      map_rel' := by
        intro i j hij
        rw [SimpleGraph.pathGraph_adj] at hij
        rcases hij with hij | hij
        · have hi_lt : i.val < p.length := by omega
          have h := p.adj_getVert_succ hi_lt
          rwa [hij] at h
        · have hj_lt : j.val < p.length := by omega
          have h := (p.adj_getVert_succ hj_lt).symm
          rwa [hij] at h }
  have hinj : Function.Injective φ := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (hp.getVert_injOn (by simp; omega) (by simp; omega) hij)
  let eEquiv := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hinj, by simp⟩)
  let G' : SimpleGraph W :=
    { Adj := fun a b =>
        (SimpleGraph.pathGraph (Fintype.card W)).Adj (eEquiv.symm a) (eEquiv.symm b)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => (SimpleGraph.pathGraph _).loopless.irrefl _ h⟩ }
  let isoG' : SimpleGraph.pathGraph (Fintype.card W) ≃g G' :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {i j} => by simp [G'] }
  have hG'_conn : G'.Connected := by
    have hP_conn : (SimpleGraph.pathGraph (Fintype.card W)).Connected :=
      (SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt Fintype.card_pos)).connected
    exact hP_conn.map isoG'.toHom eEquiv.surjective
  have hG'_le : G' ≤ T := by
    intro a b hab
    have h1 := φ.map_rel hab
    have he1 : φ (eEquiv.symm a) = a := eEquiv.apply_symm_apply a
    have he2 : φ (eEquiv.symm b) = b := eEquiv.apply_symm_apply b
    rwa [he1, he2] at h1
  have hT_le : T ≤ G' := (SimpleGraph.isTree_iff_minimal_connected.mp hT).2 hG'_conn hG'_le
  have hG'_eq : G' = T := le_antisymm hG'_le hT_le
  let isoT : SimpleGraph.pathGraph (Fintype.card W) ≃g T :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {i j} => by
        rw [← hG'_eq]
        exact isoG'.map_rel_iff }
  refine ⟨isoT, ?_⟩
  change φ ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ = r
  exact p.getVert_zero

private theorem isTree_iso_pathGraph_of_degree_le_two {n : ℕ}
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg : ∀ v : Fin n, T.degree v ≤ 2) :
    Nonempty (T ≃g SimpleGraph.pathGraph n) := by
  have hnpos : 0 < n := by
    obtain ⟨v⟩ := hT.nonempty
    exact v.pos
  rcases Nat.eq_or_lt_of_le hnpos with hn1 | hn2
  · subst hn1
    exact ⟨{ toEquiv := Equiv.refl (Fin 1)
             map_rel_iff' := fun {a b} => by
               have hab : a = b := Subsingleton.elim a b
               subst hab
               simp }⟩
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
    obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨e, _⟩ := isTree_iso_pathGraph_of_degree_le_two_at_root T hT hdeg r (by omega)
    have he_eq : Fintype.card (Fin n) = n := Fintype.card_fin n
    exact ⟨{ toEquiv := e.symm.toEquiv.trans (Fin.castOrderIso he_eq).toEquiv
             map_rel_iff' := fun {a b} => by
               change (SimpleGraph.pathGraph n).Adj (Fin.cast he_eq (e.symm a))
                   (Fin.cast he_eq (e.symm b)) ↔ T.Adj a b
               have hc : ∀ x y : Fin (Fintype.card (Fin n)),
                   (SimpleGraph.pathGraph n).Adj (Fin.cast he_eq x) (Fin.cast he_eq y) ↔
                     (SimpleGraph.pathGraph (Fintype.card (Fin n))).Adj x y := by
                 intro x y
                 simp [SimpleGraph.pathGraph_adj]
               rw [hc, e.symm.map_rel_iff] }⟩

private def branchSet {V : Type*} (T : SimpleGraph V) (x u : V) : Set V :=
  { w | T.dist u w < T.dist x w }

private theorem mem_branchSet_self {V : Type*} {T : SimpleGraph V} {x u : V} (hadj : T.Adj x u) :
    u ∈ branchSet T x u := by
  change T.dist u u < T.dist x u
  rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  omega

private theorem notMem_branchSet_center {V : Type*} {T : SimpleGraph V} {x u : V}
    (hadj : T.Adj x u) : x ∉ branchSet T x u := by
  change ¬ (T.dist u x < T.dist x x)
  rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm]
  omega

private theorem dist_eq_of_mem_branchSet {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x u w : V} (hadj : T.Adj x u) (hw : w ∈ branchSet T x u) :
    T.dist x w = T.dist u w + 1 := by
  rcases hT.dist_eq_dist_add_one_of_adj w hadj with h | h
  · rwa [T.dist_comm (u := w) (v := x), T.dist_comm (u := w) (v := u)] at h
  · rw [T.dist_comm (u := w) (v := u), T.dist_comm (u := w) (v := x)] at h
    change T.dist u w < T.dist x w at hw
    omega

private theorem dist_eq_of_notMem_branchSet {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x u w : V} (hadj : T.Adj x u) (hw : w ∉ branchSet T x u) :
    T.dist u w = T.dist x w + 1 := by
  rcases hT.dist_eq_dist_add_one_of_adj w hadj with h | h
  · rw [T.dist_comm (u := w) (v := x), T.dist_comm (u := w) (v := u)] at h
    change ¬ (T.dist u w < T.dist x w) at hw
    omega
  · rwa [T.dist_comm (u := w) (v := u), T.dist_comm (u := w) (v := x)] at h

private theorem walk_mem_branchSet_of_length_eq_dist {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x u w : V} (hadj : T.Adj x u) (hw : w ∈ branchSet T x u)
    (q : T.Walk u w) (hq_path : q.IsPath) (hq_len : q.length = T.dist u w) :
    ∀ z ∈ q.support, z ∈ branchSet T x u := by
  intro z hz
  obtain ⟨q₁, q₂, _, _, hsplit⟩ := hq_path.mem_support_iff_exists_append.mp hz
  have hlen : q.length = q₁.length + q₂.length := by rw [hsplit, SimpleGraph.Walk.length_append]
  have h1 : T.dist u z ≤ q₁.length := T.dist_le q₁
  have h2 : T.dist z w ≤ q₂.length := T.dist_le q₂
  have htri : T.dist u w ≤ T.dist u z + T.dist z w := hT.connected.dist_triangle
  have hz1 : T.dist u z = q₁.length := by omega
  have hz2 : T.dist z w = q₂.length := by omega
  by_contra hz_not
  have huz := dist_eq_of_notMem_branchSet hT hadj hz_not
  have hxzw : T.dist x w ≤ T.dist x z + T.dist z w := hT.connected.dist_triangle
  have hlt : T.dist x w < T.dist u w := by omega
  change T.dist u w < T.dist x w at hw
  omega

private theorem walk_notMem_branchSet_of_length_eq_dist {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x u b : V} (hadj : T.Adj x u) (hb : b ∉ branchSet T x u)
    (p : T.Walk x b) (hp_path : p.IsPath) (hp_len : p.length = T.dist x b) :
    ∀ z ∈ p.support, z ∉ branchSet T x u := by
  intro z hz hz_mem
  obtain ⟨p₁, p₂, _, _, hsplit⟩ := hp_path.mem_support_iff_exists_append.mp hz
  have hlen : p.length = p₁.length + p₂.length := by rw [hsplit, SimpleGraph.Walk.length_append]
  have h1 : T.dist x z ≤ p₁.length := T.dist_le p₁
  have h2 : T.dist z b ≤ p₂.length := T.dist_le p₂
  have htri : T.dist x b ≤ T.dist x z + T.dist z b := hT.connected.dist_triangle
  have hz1 : T.dist x z = p₁.length := by omega
  have hz2 : T.dist z b = p₂.length := by omega
  have hxz := dist_eq_of_mem_branchSet hT hadj hz_mem
  have huzb : T.dist u b ≤ T.dist u z + T.dist z b := hT.connected.dist_triangle
  have hub := dist_eq_of_notMem_branchSet hT hadj hb
  omega

private theorem branchSet_adj_outside {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x u a b : V} (hadj : T.Adj x u) (ha : a ∈ branchSet T x u)
    (hb : b ∉ branchSet T x u) (hab : T.Adj a b) : a = u ∧ b = x := by
  have hxa := dist_eq_of_mem_branchSet hT hadj ha
  have hub := dist_eq_of_notMem_branchSet hT hadj hb
  have hxb : T.dist x a = T.dist x b + 1 := by
    rcases hT.dist_eq_dist_add_one_of_adj x hab with h | h
    · exact h
    · exfalso
      have htri : T.dist u b ≤ T.dist u a + T.dist a b := hT.connected.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab] at htri
      omega
  obtain ⟨q, hq_path, hq_len⟩ := exists_path_length_eq_dist hT u a
  obtain ⟨p, hp_path, hp_len⟩ := exists_path_length_eq_dist hT x b
  have hq_in := walk_mem_branchSet_of_length_eq_dist hT hadj ha q hq_path hq_len
  have hp_out := walk_notMem_branchSet_of_length_eq_dist hT hadj hb p hp_path hp_len
  have hx_not : x ∉ q.support := fun hx => notMem_branchSet_center hadj (hq_in x hx)
  have ha_not : a ∉ p.support := fun ha' => hp_out a ha' ha
  have hp1 : (.cons hadj q : T.Walk x a).IsPath := SimpleGraph.Walk.IsPath.cons hq_path hx_not
  have hp2 : (p.concat hab.symm : T.Walk x a).IsPath := hp_path.concat ha_not hab.symm
  have heq : (SimpleGraph.Walk.cons hadj q : T.Walk x a) = p.concat hab.symm :=
    (hT.existsUnique_path x a).unique hp1 hp2
  cases p with
  | nil =>
    have hlen_eq : (SimpleGraph.Walk.cons hadj q).length =
        ((SimpleGraph.Walk.nil : T.Walk x x).concat hab.symm).length :=
      congrArg SimpleGraph.Walk.length heq
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_nil] at hlen_eq
    cases q with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => simp at hlen_eq
  | @cons _ w _ hxw p' =>
    have h1 : (SimpleGraph.Walk.cons hadj q).getVert 1 =
        ((SimpleGraph.Walk.cons hxw p').concat hab.symm).getVert 1 :=
      congrArg (fun g : T.Walk x a => g.getVert 1) heq
    have h1L : (SimpleGraph.Walk.cons hadj q).getVert 1 = u := by
      simp [SimpleGraph.Walk.getVert_zero]
    have h1R : ((SimpleGraph.Walk.cons hxw p').concat hab.symm).getVert 1 = w := by
      change (SimpleGraph.Walk.cons hxw (p'.concat hab.symm)).getVert 1 = w
      simp [SimpleGraph.Walk.getVert_zero]
    have huw : u = w := h1L.symm.trans (h1.trans h1R)
    have hw_mem : w ∈ (SimpleGraph.Walk.cons hxw p').support := by simp
    exact False.elim (hp_out w hw_mem (huw ▸ mem_branchSet_self hadj))

private theorem induce_branchSet_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x u : V} (hadj : T.Adj x u) : (T.induce (branchSet T x u)).IsTree := by
  have hconn : (T.induce (branchSet T x u)).Connected := by
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨u, mem_branchSet_self hadj⟩⟩ }
    suffices hroot : ∀ c : branchSet T x u,
        (T.induce (branchSet T x u)).Reachable ⟨u, mem_branchSet_self hadj⟩ c from
      (hroot a).symm.trans (hroot b)
    intro ⟨c, hc⟩
    obtain ⟨q, hq_path, hq_len⟩ := exists_path_length_eq_dist hT u c
    have hsub := walk_mem_branchSet_of_length_eq_dist hT hadj hc q hq_path hq_len
    exact ⟨q.induce (branchSet T x u) hsub⟩
  exact ⟨hconn, hT.isAcyclic.induce _⟩

private theorem induce_degree_le {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (S : Set V) [Fintype S]
    [DecidableRel (T.induce S).Adj] (w : S) :
    (T.induce S).degree w ≤ T.degree w.1 := by
  classical
  rw [← (T.induce S).card_neighborFinset_eq_degree, ← T.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun z => z.1) (fun z hz => by
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hz ⊢
    exact hz) (fun z₁ _ z₂ _ h => Subtype.ext h)

private theorem induce_branchSet_degree_root {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {x u : V} (hadj : T.Adj x u)
    [Fintype (branchSet T x u)]
    [DecidableRel (T.induce (branchSet T x u)).Adj] :
    (T.induce (branchSet T x u)).degree ⟨u, mem_branchSet_self hadj⟩ + 1 ≤ T.degree u := by
  classical
  rw [← (T.induce (branchSet T x u)).card_neighborFinset_eq_degree,
    ← T.card_neighborFinset_eq_degree]
  have hx_mem : x ∈ T.neighborFinset u := (T.mem_neighborFinset u x).mpr hadj.symm
  rw [← Finset.card_erase_add_one hx_mem]
  refine Nat.add_le_add_right ?_ 1
  refine Finset.card_le_card_of_injOn (fun z => z.1) (fun z hz => ?_)
    (fun z₁ _ z₂ _ h => Subtype.ext h)
  rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hz
  refine ⟨fun hzx => notMem_branchSet_center hadj (by simpa [hzx] using z.2), hz⟩

open Classical in
private theorem tree_branch_surgery {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) (hx₀ : ∃ v₀ : Fin n, 3 ≤ T.degree v₀) :
    ∃ T' : SimpleGraph (Fin n), ∃ _ : DecidableRel T'.Adj,
      T'.IsTree ∧
      (∑ v : Fin n, T'.degree v ^ 2) < (∑ v : Fin n, T.degree v ^ 2) ∧
      estradaIndex T' < estradaIndex T := by
  classical
  have hnpos : 0 < n := by
    obtain ⟨v₀, _⟩ := hx₀
    exact v₀.pos
  let root : Fin n := ⟨0, hnpos⟩
  let bigSet := Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v
  have hbig_ne : bigSet.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hx₀
    exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
  obtain ⟨x, hx_mem, hx_max⟩ := Finset.exists_max_image bigSet (fun v => T.dist root v) hbig_ne
  have hx3 : 3 ≤ T.degree x := (Finset.mem_filter.mp hx_mem).2
  have hdeg_gt : ∀ w : Fin n, T.dist root x < T.dist root w → T.degree w ≤ 2 := by
    intro w hw
    by_contra h3
    have hw_mem : w ∈ bigSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hle := hx_max w hw_mem
    omega
  have hparent_uniq : ∀ w₁ w₂ : Fin n,
      T.Adj x w₁ → T.dist root x = T.dist root w₁ + 1 →
      T.Adj x w₂ → T.dist root x = T.dist root w₂ + 1 → w₁ = w₂ := by
    intro w₁ w₂ h1 hd1 h2 hd2
    obtain ⟨p₁, hp1, hl1⟩ := exists_path_length_eq_dist hT root w₁
    obtain ⟨p₂, hp2, hl2⟩ := exists_path_length_eq_dist hT root w₂
    have hx_not1 : x ∉ p₁.support := by
      intro hx1
      obtain ⟨q₁, r₁, _, _, hsp⟩ := hp1.mem_support_iff_exists_append.mp hx1
      have hlen : p₁.length = q₁.length + r₁.length := by
        rw [hsp, SimpleGraph.Walk.length_append]
      have hd : T.dist root x ≤ q₁.length := T.dist_le q₁
      omega
    have hx_not2 : x ∉ p₂.support := by
      intro hx2
      obtain ⟨q₂, r₂, _, _, hsp⟩ := hp2.mem_support_iff_exists_append.mp hx2
      have hlen : p₂.length = q₂.length + r₂.length := by
        rw [hsp, SimpleGraph.Walk.length_append]
      have hd : T.dist root x ≤ q₂.length := T.dist_le q₂
      omega
    have heq : p₁.concat h1.symm = p₂.concat h2.symm :=
      (hT.existsUnique_path root x).unique (hp1.concat hx_not1 h1.symm)
        (hp2.concat hx_not2 h2.symm)
    have hr := congrArg (fun g : T.Walk root x => g.reverse.getVert 1) heq
    have hs1 : (p₁.concat h1.symm).reverse.getVert 1 = w₁ := by
      rw [SimpleGraph.Walk.reverse_concat]
      simp [SimpleGraph.Walk.getVert_zero]
    have hs2 : (p₂.concat h2.symm).reverse.getVert 1 = w₂ := by
      rw [SimpleGraph.Walk.reverse_concat]
      simp [SimpleGraph.Walk.getVert_zero]
    exact hs1.symm.trans (hr.trans hs2)
  let F := (T.neighborFinset x).filter fun w => T.dist root x = T.dist root w + 1
  let C := (T.neighborFinset x).filter fun w => T.dist root w = T.dist root x + 1
  have hF_le : F.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    exact hparent_uniq w₁ w₂ hw₁.1 hw₁.2 hw₂.1 hw₂.2
  have hCF_sub : T.neighborFinset x ⊆ C ∪ F := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    rcases hT.dist_eq_dist_add_one_of_adj root hw with h | h
    · exact Or.inr ⟨hw, h⟩
    · exact Or.inl ⟨hw, h⟩
  have hC_ge : 2 ≤ C.card := by
    have h1 := Finset.card_le_card hCF_sub
    have h2 := Finset.card_union_le C F
    rw [T.card_neighborFinset_eq_degree] at h1
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
  have hadj1 : T.Adj x u₁ := hu₁.1
  have hdist1 : T.dist root u₁ = T.dist root x + 1 := hu₁.2
  have hadj2 : T.Adj x u₂ := hu₂.1
  have hdist2 : T.dist root u₂ = T.dist root x + 1 := hu₂.2
  let B₁ := branchSet T x u₁
  let B₂ := branchSet T x u₂
  let Scompl : Set (Fin n) := (B₁ ∪ B₂)ᶜ
  have hu1_not_B2 : u₁ ∉ B₂ := by
    intro h
    change T.dist u₂ u₁ < T.dist x u₁ at h
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj1] at h
    have h0 : T.dist u₂ u₁ = 0 := by omega
    exact hu_ne ((hT.connected.dist_eq_zero_iff).mp h0).symm
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    obtain ⟨q, hq_path, hq_len⟩ := exists_path_length_eq_dist hT u₁ w
    have hq_in := walk_mem_branchSet_of_length_eq_dist hT hadj1 hw1 q hq_path hq_len
    obtain ⟨b, hb_out, a, ha_in, hba, hb_sup, _⟩ :=
      exists_adj_mem_support_notMem_support B₂ᶜ q hu1_not_B2 (fun h => h hw2)
    have hax := branchSet_adj_outside hT hadj2 (by simpa using ha_in) hb_out hba.symm
    exact notMem_branchSet_center hadj1 (hax.2 ▸ hq_in b hb_sup)
  have hbranch_deg_of : ∀ {u : Fin n}, T.Adj x u → T.dist root u = T.dist root x + 1 →
      ∀ w ∈ branchSet T x u, T.degree w ≤ 2 := by
    intro u hadj hdist_u w hw
    apply hdeg_gt w
    have hroot_not : root ∉ branchSet T x u := by
      change ¬ (T.dist u root < T.dist x root)
      rw [T.dist_comm (u := u) (v := root), T.dist_comm (u := x) (v := root)]
      omega
    obtain ⟨p, hp_path, hp_len⟩ := exists_path_length_eq_dist hT root w
    obtain ⟨b, hb_out, a, ha_in, hba, hb_sup, _⟩ :=
      exists_adj_mem_support_notMem_support (branchSet T x u)ᶜ p hroot_not (fun h => h hw)
    have hbx := (branchSet_adj_outside hT hadj (by simpa using ha_in) hb_out hba.symm).2
    subst hbx
    obtain ⟨p₁, p₂, _, _, hsplit⟩ := hp_path.mem_support_iff_exists_append.mp hb_sup
    have hlen : p.length = p₁.length + p₂.length := by
      rw [hsplit, SimpleGraph.Walk.length_append]
    have hd1 : T.dist root b ≤ p₁.length := T.dist_le p₁
    have hne_bw : b ≠ w := fun h => hb_out (h ▸ hw)
    have hp2_pos : 1 ≤ p₂.length := by
      cases p₂ with
      | nil => exact absurd rfl hne_bw
      | cons _ _ => simp
    omega
  have hbranch_deg : ∀ i : Bool, ∀ w ∈ (if i then B₁ else B₂), T.degree w ≤ 2 := by
    intro i w hw
    cases i with
    | false => exact hbranch_deg_of hadj2 hdist2 w hw
    | true => exact hbranch_deg_of hadj1 hdist1 w hw
  have hx_S : x ∈ Scompl := fun h =>
    h.elim (notMem_branchSet_center hadj1) (notMem_branchSet_center hadj2)
  let H := T.induce Scompl
  let x₀ : Scompl := ⟨x, hx_S⟩
  have hH_tree : H.IsTree := by
    have hH_conn : H.Connected := by
      refine { preconnected := fun a b => ?_, nonempty := ⟨x₀⟩ }
      suffices hroot : ∀ v : Scompl, H.Reachable x₀ v from (hroot a).symm.trans (hroot b)
      intro ⟨v, hv⟩
      obtain ⟨p, hp_path, _⟩ := exists_path_length_eq_dist hT x v
      have hp_in : ∀ z ∈ p.support, z ∈ Scompl := by
        intro z hz hz_not
        have hz_ne_x : z ≠ x := fun h => hx_S (h ▸ hz_not)
        obtain ⟨p₁, p₂, _, _, hsplit⟩ := hp_path.mem_support_iff_exists_append.mp hz
        have hx_in_drop : x ∈ p₁.support.dropLast := by
          cases p₁ with
          | nil => exact absurd rfl hz_ne_x
          | cons _ q =>
            simp [SimpleGraph.Walk.support_cons,
              List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q)]
        have hx_in_p2 : x ∈ p₂.support := by
          rcases hz_not with hz1 | hz2
          · obtain ⟨a', ha', b', hb', hab', _, hb_sup⟩ :=
              exists_adj_mem_support_notMem_support B₁ p₂ hz1 (fun h => hv (Or.inl h))
            have hbx := (branchSet_adj_outside hT hadj1 ha' hb' hab').2
            exact hbx ▸ hb_sup
          · obtain ⟨a', ha', b', hb', hab', _, hb_sup⟩ :=
              exists_adj_mem_support_notMem_support B₂ p₂ hz2 (fun h => hv (Or.inr h))
            have hbx := (branchSet_adj_outside hT hadj2 ha' hb' hab').2
            exact hbx ▸ hb_sup
        have hsup : p.support = p₁.support.dropLast ++ p₂.support := by
          rw [hsplit, SimpleGraph.Walk.support_append_eq_support_dropLast_append]
        have hnodup := hp_path.support_nodup
        rw [hsup, List.nodup_append] at hnodup
        exact hnodup.2.2 x hx_in_drop x hx_in_p2 rfl
      exact ⟨p.induce Scompl hp_in⟩
    exact ⟨hH_conn, hT.isAcyclic.induce _⟩
  have hH_deg : 1 ≤ H.degree x₀ := by
    rw [← H.card_neighborFinset_eq_degree]
    have hsub : ((T.neighborFinset x).erase u₁).erase u₂ ⊆
        Finset.image (fun z : Scompl => z.1) (H.neighborFinset x₀) := by
      intro w hw
      rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
      have hw_not1 : w ∉ B₁ := fun h =>
        hw.2.1 (branchSet_adj_outside hT hadj1 h (notMem_branchSet_center hadj1) hw.2.2.symm).1
      have hw_not2 : w ∉ B₂ := fun h =>
        hw.1 (branchSet_adj_outside hT hadj2 h (notMem_branchSet_center hadj2) hw.2.2.symm).1
      have hw_S : w ∈ Scompl := fun h => h.elim hw_not1 hw_not2
      refine Finset.mem_image.mpr ⟨⟨w, hw_S⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hw.2.2
    have hcard : 1 ≤ (((T.neighborFinset x).erase u₁).erase u₂).card := by
      have hu₁_mem : u₁ ∈ T.neighborFinset x := (T.mem_neighborFinset _ _).mpr hadj1
      have hu₂_mem : u₂ ∈ (T.neighborFinset x).erase u₁ :=
        Finset.mem_erase.mpr ⟨hu_ne.symm, (T.mem_neighborFinset _ _).mpr hadj2⟩
      rw [Finset.card_erase_of_mem hu₂_mem, Finset.card_erase_of_mem hu₁_mem,
        T.card_neighborFinset_eq_degree]
      omega
    exact hcard.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have hT1 := induce_branchSet_isTree hT hadj1
  have hT2 := induce_branchSet_isTree hT hadj2
  obtain ⟨e₁, he₁0⟩ := isTree_iso_pathGraph_of_degree_le_two_at_root (T.induce B₁) hT1
    (fun w => (induce_degree_le T B₁ w).trans (hbranch_deg true w.1 w.2))
    ⟨u₁, mem_branchSet_self hadj1⟩
    (by have h1 :
          (T.induce B₁).degree ⟨u₁, mem_branchSet_self hadj1⟩ + 1 ≤ T.degree u₁ := by
          convert induce_branchSet_degree_root T hadj1
        have h2 : T.degree u₁ ≤ 2 := hbranch_deg true u₁ (mem_branchSet_self hadj1)
        omega)
  obtain ⟨e₂, he₂0⟩ := isTree_iso_pathGraph_of_degree_le_two_at_root (T.induce B₂) hT2
    (fun w => (induce_degree_le T B₂ w).trans (hbranch_deg false w.1 w.2))
    ⟨u₂, mem_branchSet_self hadj2⟩
    (by have h1 :
          (T.induce B₂).degree ⟨u₂, mem_branchSet_self hadj2⟩ + 1 ≤ T.degree u₂ := by
          convert induce_branchSet_degree_root T hadj2
        have h2 : T.degree u₂ ≤ 2 := hbranch_deg false u₂ (mem_branchSet_self hadj2)
        omega)
  let p₁ := Fintype.card B₁
  let p₂ := Fintype.card B₂
  have hp1_pos : 0 < p₁ := Fintype.card_pos_iff.mpr ⟨⟨u₁, mem_branchSet_self hadj1⟩⟩
  have hp2_pos : 0 < p₂ := Fintype.card_pos_iff.mpr ⟨⟨u₂, mem_branchSet_self hadj2⟩⟩
  let N := p₁ + 1 + p₂
  let uMid : Fin N := ⟨p₁, by omega⟩
  let toVert : GlueVert x₀ N → Fin n
    | .inl a => a.1.1
    | .inr i =>
      if hi : i.val < p₁ then (e₁ ⟨p₁ - 1 - i.val, by omega⟩).1
      else if hi2 : i.val = p₁ then x
      else (e₂ ⟨i.val - (p₁ + 1), by omega⟩).1
  have htoVert_lt : ∀ (i : Fin N) (hi : i.val < p₁),
      toVert (.inr i) = (e₁ ⟨p₁ - 1 - i.val, by omega⟩).1 := fun i hi => by
    dsimp only [toVert]; split_ifs; rfl
  have htoVert_mid : ∀ (i : Fin N), i.val = p₁ → toVert (.inr i) = x := fun i hi => by
    have hnot : ¬ i.val < p₁ := by omega
    dsimp only [toVert]; split_ifs; rfl
  have htoVert_gt : ∀ (i : Fin N) (hi1 : ¬ i.val < p₁) (hi2 : i.val ≠ p₁),
      toVert (.inr i) = (e₂ ⟨i.val - (p₁ + 1), by omega⟩).1 := fun i hi1 hi2 => by
    dsimp only [toVert]; split_ifs; rfl
  have htoVert_S : ∀ a : { v : Scompl // v ≠ x₀ },
      toVert (.inl a) ∈ Scompl ∧ toVert (.inl a) ≠ x :=
    fun a => ⟨a.1.2, fun h => a.2 (Subtype.ext h)⟩
  have htoVert_B1 : ∀ i : Fin N, (hi : i.val < p₁) → toVert (.inr i) ∈ B₁ := by
    intro i hi
    rw [htoVert_lt i hi]
    exact (e₁ ⟨p₁ - 1 - i.val, by omega⟩).2
  have htoVert_B2 :
      ∀ i : Fin N, ¬ i.val < p₁ → i.val ≠ p₁ → toVert (.inr i) ∈ B₂ := by
    intro i hi hi2
    rw [htoVert_gt i hi hi2]
    exact (e₂ ⟨i.val - (p₁ + 1), by omega⟩).2
  have hinj : Function.Injective toVert := by
    intro v₁ v₂ heq
    cases v₁ with
    | inl a₁ =>
      cases v₂ with
      | inl a₂ => exact congrArg Sum.inl (Subtype.ext (Subtype.ext heq))
      | inr i₂ =>
        exfalso
        have ⟨ha1_S, ha1_ne⟩ := htoVert_S a₁
        by_cases h1 : i₂.val < p₁
        · exact ha1_S (Or.inl (heq ▸ htoVert_B1 i₂ h1))
        · by_cases h2 : i₂.val = p₁
          · rw [htoVert_mid i₂ h2] at heq; exact ha1_ne heq
          · exact ha1_S (Or.inr (heq ▸ htoVert_B2 i₂ h1 h2))
    | inr i₁ =>
      cases v₂ with
      | inl a₂ =>
        exfalso
        have ⟨ha2_S, ha2_ne⟩ := htoVert_S a₂
        by_cases h1 : i₁.val < p₁
        · exact ha2_S (Or.inl (heq.symm ▸ htoVert_B1 i₁ h1))
        · by_cases h2 : i₁.val = p₁
          · rw [htoVert_mid i₁ h2] at heq; exact ha2_ne heq.symm
          · exact ha2_S (Or.inr (heq.symm ▸ htoVert_B2 i₁ h1 h2))
      | inr i₂ =>
        congr 1
        by_cases h1a : i₁.val < p₁ <;> by_cases h1b : i₂.val < p₁
        · rw [htoVert_lt i₁ h1a, htoVert_lt i₂ h1b] at heq
          have he := e₁.injective (Subtype.ext heq)
          have hv := congrArg Fin.val he
          dsimp only at hv
          exact Fin.ext (by omega)
        · exfalso
          by_cases h2b : i₂.val = p₁
          · rw [htoVert_mid i₂ h2b] at heq
            have hmem := htoVert_B1 i₁ h1a
            rw [heq] at hmem
            exact notMem_branchSet_center hadj1 hmem
          · exact Set.disjoint_left.mp hdisj
              (htoVert_B1 i₁ h1a) (heq ▸ htoVert_B2 i₂ h1b h2b)
        · exfalso
          by_cases h2a : i₁.val = p₁
          · rw [htoVert_mid i₁ h2a] at heq
            have hmem := htoVert_B1 i₂ h1b
            rw [← heq] at hmem
            exact notMem_branchSet_center hadj1 hmem
          · exact Set.disjoint_left.mp hdisj
              (heq ▸ htoVert_B1 i₂ h1b) (htoVert_B2 i₁ h1a h2a)
        · by_cases h2a : i₁.val = p₁ <;> by_cases h2b : i₂.val = p₁
          · exact Fin.ext (by omega)
          · exfalso
            rw [htoVert_mid i₁ h2a] at heq
            have hmem := htoVert_B2 i₂ h1b h2b
            rw [← heq] at hmem
            exact notMem_branchSet_center hadj2 hmem
          · exfalso
            rw [htoVert_mid i₂ h2b] at heq
            have hmem := htoVert_B2 i₁ h1a h2a
            rw [heq] at hmem
            exact notMem_branchSet_center hadj2 hmem
          · rw [htoVert_gt i₁ h1a h2a, htoVert_gt i₂ h1b h2b] at heq
            have he := e₂.injective (Subtype.ext heq)
            have hv := congrArg Fin.val he
            dsimp only at hv
            exact Fin.ext (by omega)
  have hcard_eq : Fintype.card (GlueVert x₀ N) = Fintype.card (Fin n) := by
    have hsum_compl : Fintype.card { v : Scompl // v ≠ x₀ } + 1 = Fintype.card Scompl := by
      have h := Fintype.card_congr (Equiv.sumCompl fun v : Scompl => v = x₀)
      have hne : Fintype.card { v : Scompl // v ≠ x₀ } =
          Fintype.card { v : Scompl // ¬ v = x₀ } := rfl
      rw [Fintype.card_sum, Fintype.card_unique, add_comm, ← hne] at h
      omega
    have hunion : Fintype.card ↑(B₁ ∪ B₂ : Set (Fin n)) = p₁ + p₂ := by
      rw [← Fintype.card_sum]
      refine (Fintype.card_congr ?_).symm
      exact
        { toFun := fun
            | .inl ⟨w, hw⟩ => ⟨w, Or.inl hw⟩
            | .inr ⟨w, hw⟩ => ⟨w, Or.inr hw⟩
          invFun := fun ⟨w, hw⟩ =>
            if h : w ∈ B₁ then .inl ⟨w, h⟩ else .inr ⟨w, hw.resolve_left h⟩
          left_inv := fun
            | .inl ⟨w, hw⟩ => by simp [hw]
            | .inr ⟨w, hw⟩ => by simp [Set.disjoint_right.mp hdisj hw]
          right_inv := fun ⟨w, hw⟩ => by
            dsimp only
            split_ifs <;> rfl }
    have hfin := Fintype.card_congr (Equiv.sumCompl fun v : Fin n => v ∈ B₁ ∪ B₂)
    have hbu : Fintype.card ↑(B₁ ∪ B₂ : Set (Fin n)) =
        Fintype.card { v : Fin n // v ∈ B₁ ∪ B₂ } := rfl
    have hsc : Fintype.card Scompl = Fintype.card { v : Fin n // ¬ v ∈ B₁ ∪ B₂ } := rfl
    rw [Fintype.card_sum, ← hbu, ← hsc] at hfin
    rw [Fintype.card_sum, Fintype.card_fin]
    dsimp only [N]
    omega
  let ψ : GlueVert x₀ N ≃ Fin n :=
    Equiv.ofBijective toVert ((Fintype.bijective_iff_injective_and_card toVert).mpr
      ⟨hinj, hcard_eq⟩)
  have hψ_mid : ψ (.inr uMid) = x := htoVert_mid uMid rfl
  have hiso_inr_inl : ∀ (i : Fin N) (a : { v : Scompl // v ≠ x₀ }),
      (glueGraph H x₀ N uMid).Adj (.inl a) (.inr i) ↔ T.Adj (ψ (.inl a)) (ψ (.inr i)) := by
    intro i a
    change (T.Adj a.1.1 x ∧ i = uMid) ↔ T.Adj a.1.1 (toVert (.inr i))
    have ⟨ha_S, ha_ne⟩ := htoVert_S a
    by_cases h1 : i.val < p₁
    · have hi_ne : i ≠ uMid := fun h => by
        have hv := congrArg Fin.val h
        dsimp only [uMid] at hv
        omega
      have hB1 : toVert (.inr i) ∈ B₁ := htoVert_B1 i h1
      constructor
      · intro h; exact absurd h.2 hi_ne
      · intro hadj
        have hax := branchSet_adj_outside hT hadj1 hB1 (fun h => ha_S (Or.inl h)) hadj.symm
        exact absurd hax.2 ha_ne
    · by_cases h2 : i.val = p₁
      · have hi_eq : i = uMid := Fin.ext h2
        subst hi_eq
        rw [show toVert (.inr uMid) = x from hψ_mid]
        simp
      · have hi_ne : i ≠ uMid := fun h => h2 (congrArg Fin.val h)
        have hB2 : toVert (.inr i) ∈ B₂ := htoVert_B2 i h1 h2
        constructor
        · intro h; exact absurd h.2 hi_ne
        · intro hadj
          have hax := branchSet_adj_outside hT hadj2 hB2 (fun h => ha_S (Or.inr h)) hadj.symm
          exact absurd hax.2 ha_ne
  have hiso_u : ∀ v₁ v₂ : GlueVert x₀ N,
      (glueGraph H x₀ N uMid).Adj v₁ v₂ ↔ T.Adj (ψ v₁) (ψ v₂) := by
    intro v₁ v₂
    cases v₁ with
    | inl a₁ =>
      cases v₂ with
      | inl a₂ => rfl
      | inr i₂ => exact hiso_inr_inl i₂ a₁
    | inr i₁ =>
      cases v₂ with
      | inl a₂ =>
        rw [(glueGraph H x₀ N uMid).adj_comm, T.adj_comm]
        exact hiso_inr_inl i₁ a₂
      | inr i₂ =>
        wlog hij : i₁.val ≤ i₂.val generalizing i₁ i₂
        · rw [(glueGraph H x₀ N uMid).adj_comm, T.adj_comm]
          exact this i₂ i₁ (by omega)
        change (SimpleGraph.pathGraph N).Adj i₁ i₂ ↔
          T.Adj (toVert (.inr i₁)) (toVert (.inr i₂))
        rw [SimpleGraph.pathGraph_adj]
        by_cases h1a : i₁.val < p₁ <;> by_cases h1b : i₂.val < p₁
        · rw [htoVert_lt i₁ h1a, htoVert_lt i₂ h1b]
          have hT1_adj : T.Adj (e₁ ⟨p₁ - 1 - i₁.val, by omega⟩).1
              (e₁ ⟨p₁ - 1 - i₂.val, by omega⟩).1 ↔
              (SimpleGraph.pathGraph p₁).Adj ⟨p₁ - 1 - i₁.val, by omega⟩
                ⟨p₁ - 1 - i₂.val, by omega⟩ := by
            change (T.induce B₁).Adj (e₁ _) (e₁ _) ↔ _
            exact e₁.map_rel_iff
          rw [hT1_adj, SimpleGraph.pathGraph_adj]
          dsimp only
          omega
        · by_cases h2b : i₂.val = p₁
          · rw [htoVert_mid i₂ h2b]
            constructor
            · intro h
              rw [htoVert_lt i₁ h1a]
              have hi1_eq : i₁.val = p₁ - 1 := by omega
              have hidx : (⟨p₁ - 1 - i₁.val, by omega⟩ : Fin p₁) = ⟨0, hp1_pos⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hidx, he₁0]
              exact hadj1.symm
            · intro hadj
              have hax := branchSet_adj_outside hT hadj1 (htoVert_B1 i₁ h1a)
                (notMem_branchSet_center hadj1) hadj
              rw [htoVert_lt i₁ h1a] at hax
              have hu1_eq : e₁ ⟨p₁ - 1 - i₁.val, by omega⟩ = e₁ ⟨0, hp1_pos⟩ :=
                Subtype.ext (hax.1.trans (congrArg Subtype.val he₁0).symm)
              have hv := congrArg Fin.val (e₁.injective hu1_eq)
              dsimp only at hv
              omega
          · constructor
            · intro h; omega
            · intro hadj
              have hax := branchSet_adj_outside hT hadj1 (htoVert_B1 i₁ h1a)
                (Set.disjoint_right.mp hdisj (htoVert_B2 i₂ h1b h2b)) hadj
              have hmem := htoVert_B2 i₂ h1b h2b
              rw [hax.2] at hmem
              exact absurd hmem (notMem_branchSet_center hadj2)
        · omega
        · by_cases h2a : i₁.val = p₁ <;> by_cases h2b : i₂.val = p₁
          · rw [htoVert_mid i₁ h2a, htoVert_mid i₂ h2b]
            simp only [SimpleGraph.irrefl]
            exact ⟨fun h => by omega, False.elim⟩
          · rw [htoVert_mid i₁ h2a]
            constructor
            · intro h
              rw [htoVert_gt i₂ h1b h2b]
              have hi2_eq : i₂.val = p₁ + 1 := by omega
              have hidx : (⟨i₂.val - (p₁ + 1), by omega⟩ : Fin p₂) = ⟨0, hp2_pos⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hidx, he₂0]
              exact hadj2
            · intro hadj
              have hax := branchSet_adj_outside hT hadj2 (htoVert_B2 i₂ h1b h2b)
                (notMem_branchSet_center hadj2) hadj.symm
              rw [htoVert_gt i₂ h1b h2b] at hax
              have hu2_eq : e₂ ⟨i₂.val - (p₁ + 1), by omega⟩ = e₂ ⟨0, hp2_pos⟩ :=
                Subtype.ext (hax.1.trans (congrArg Subtype.val he₂0).symm)
              have hv := congrArg Fin.val (e₂.injective hu2_eq)
              dsimp only at hv
              omega
          · omega
          · rw [htoVert_gt i₁ h1a h2a, htoVert_gt i₂ h1b h2b]
            have hT2_adj : T.Adj (e₂ ⟨i₁.val - (p₁ + 1), by omega⟩).1
                (e₂ ⟨i₂.val - (p₁ + 1), by omega⟩).1 ↔
                (SimpleGraph.pathGraph p₂).Adj ⟨i₁.val - (p₁ + 1), by omega⟩
                  ⟨i₂.val - (p₁ + 1), by omega⟩ := by
              change (T.induce B₂).Adj (e₂ _) (e₂ _) ↔ _
              exact e₂.map_rel_iff
            rw [hT2_adj, SimpleGraph.pathGraph_adj]
            dsimp only
            omega
  have : NeZero N := ⟨by omega⟩
  let isoU : glueGraph H x₀ N uMid ≃g T :=
    { toEquiv := ψ
      map_rel_iff' := fun {v₁ v₂} => (hiso_u v₁ v₂).symm }
  let T' := (glueGraph H x₀ N 0).map ψ
  let iso0 : glueGraph H x₀ N 0 ≃g T' := SimpleGraph.Iso.map ψ (glueGraph H x₀ N 0)
  have hT'_tree : T'.IsTree := iso0.isTree_iff.mp (glueGraph_isTree H hH_tree x₀ N 0)
  have hdeg_sq : ∑ v : Fin n, T'.degree v ^ 2 < ∑ v : Fin n, T.degree v ^ 2 := by
    have h1 : ∑ v : GlueVert x₀ N, (glueGraph H x₀ N 0).degree v ^ 2 =
        ∑ v : Fin n, T'.degree v ^ 2 := by
      refine Fintype.sum_equiv ψ _ _ fun v => ?_
      have hv : T'.degree (ψ v) = (glueGraph H x₀ N 0).degree v := iso0.degree_eq v
      rw [hv]
    have h2 : ∑ v : GlueVert x₀ N, (glueGraph H x₀ N uMid).degree v ^ 2 =
        ∑ v : Fin n, T.degree v ^ 2 := by
      refine Fintype.sum_equiv ψ _ _ fun v => ?_
      have hv : T.degree (ψ v) = (glueGraph H x₀ N uMid).degree v := isoU.degree_eq v
      rw [hv]
    rw [← h1, ← h2]
    exact glueGraph_sum_degree_sq_lt H x₀ hH_deg N uMid hp1_pos (by dsimp only [uMid, N]; omega)
  have hEE_lt : estradaIndex T' < estradaIndex T := by
    have hwc_le : ∀ k : ℕ, closedWalkCount T' k ≤ closedWalkCount T k := by
      intro k
      rw [← closedWalkCount_congr iso0 k, ← closedWalkCount_congr isoU k]
      exact glueGraph_closedWalkCount_le H x₀ N uMid k
    have hwc_4 : closedWalkCount T' 4 < closedWalkCount T 4 := by
      rw [← closedWalkCount_congr iso0 4, ← closedWalkCount_congr isoU 4]
      exact glueGraph_closedWalkCount_four_lt H x₀ hH_deg N uMid hp1_pos
        (by dsimp only [uMid, N]; omega)
    exact estradaIndex_lt_of_closedWalkCount_le hwc_le hwc_4
  exact ⟨T', inferInstance, hT'_tree, hdeg_sq, hEE_lt⟩

end TreeSurgery

section MainTheorem

private theorem estradaIndex_pathGraph_le_and_lt {n : ℕ} :
    ∀ (M : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
      (∑ v : Fin n, T.degree v ^ 2) ≤ M → T.IsTree →
        estradaIndex (SimpleGraph.pathGraph n) ≤ estradaIndex T ∧
        (4 ≤ n → ¬ Nonempty (T ≃g SimpleGraph.pathGraph n) →
          estradaIndex (SimpleGraph.pathGraph n) < estradaIndex T) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro T _ hM hT
    by_cases hdeg : ∀ v : Fin n, T.degree v ≤ 2
    · obtain ⟨e⟩ := isTree_iso_pathGraph_of_degree_le_two T hT hdeg
      have heq : estradaIndex T = estradaIndex (SimpleGraph.pathGraph n) :=
        estradaIndex_congr e
      exact ⟨le_of_eq heq.symm, fun _ hnot => False.elim (hnot ⟨e⟩)⟩
    · push Not at hdeg
      obtain ⟨T', _, hT'_tree, hdeg_sq, hEE_lt⟩ := tree_branch_surgery T hT hdeg
      obtain ⟨hle, _⟩ := ih (∑ v : Fin n, T'.degree v ^ 2) (by omega) T' (le_refl _) hT'_tree
      have hlt : estradaIndex (SimpleGraph.pathGraph n) < estradaIndex T :=
        lt_of_le_of_lt hle hEE_lt
      exact ⟨le_of_lt hlt, fun _ _ => hlt⟩

private theorem isTree_le_three_iso {n : ℕ} (T : SimpleGraph (Fin n))
    (hT : T.IsTree) (hn : n ≤ 3) :
    Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
      ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c) := by
  have hnpos : 0 < n := by
    obtain ⟨v⟩ := hT.nonempty
    exact v.pos
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
  · refine ⟨⟨{ toEquiv := Equiv.refl (Fin 1)
               map_rel_iff' := fun {a b} => by
                 have hab : a = b := Subsingleton.elim a b
                 subst hab; simp }⟩,
      0, ⟨{ toEquiv := Equiv.refl (Fin 1)
            map_rel_iff' := fun {a b} => by
              have hab : a = b := Subsingleton.elim a b
              subst hab; simp }⟩⟩
  · have hadj_ne : ∀ a b : Fin 2, T.Adj a b ↔ a ≠ b := by
      intro a b
      refine ⟨fun h => T.ne_of_adj h, fun hne => ?_⟩
      obtain ⟨p, hp_path, _⟩ := exists_path_length_eq_dist hT a b
      have hlt : p.length < 2 := by simpa using hp_path.length_lt
      have hne0 : p.length ≠ 0 := by
        intro h0
        cases p with
        | nil => exact hne rfl
        | cons _ _ => simp at h0
      have hlen1 : p.length = 1 := by omega
      cases p with
      | nil => simp at hlen1
      | @cons _ w _ hadj q =>
        cases q with
        | nil => exact hadj
        | cons _ _ => simp at hlen1
    have hP : ∀ a b : Fin 2, (SimpleGraph.pathGraph 2).Adj a b ↔ a ≠ b := by
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    have hS : ∀ a b : Fin 2, (SimpleGraph.starGraph (0 : Fin 2)).Adj a b ↔ a ≠ b := by
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    refine ⟨⟨{
        toEquiv := Equiv.refl (Fin 2)
        map_rel_iff' := fun {a b} => by rw [hadj_ne, hP]; exact Iff.rfl }⟩,
      0, ⟨{
        toEquiv := Equiv.refl (Fin 2)
        map_rel_iff' := fun {a b} => by rw [hadj_ne, hS]; exact Iff.rfl }⟩⟩
  · classical
    have hdeg2 : ∀ v : Fin 3, T.degree v ≤ 2 := fun v =>
      Nat.lt_succ_iff.mp (by simpa using T.degree_lt_card_verts v)
    refine ⟨isTree_iso_pathGraph_of_degree_le_two T hT hdeg2, ?_⟩
    have hsum : T.degree 0 + T.degree 1 + T.degree 2 = 4 := by
      have hs := T.sum_degrees_eq_twice_card_edges
      have he := hT.card_edgeFinset
      simp only [Fintype.card_fin] at he
      rw [Fin.sum_univ_three] at hs
      omega
    have h0 := hdeg2 0; have h1 := hdeg2 1; have h2 := hdeg2 2
    have hc_exists : ∃ c : Fin 3, T.degree c = 2 := by
      by_cases c0 : T.degree 0 = 2
      · exact ⟨0, c0⟩
      · by_cases c1 : T.degree 1 = 2
        · exact ⟨1, c1⟩
        · exact ⟨2, by omega⟩
    obtain ⟨c, hc⟩ := hc_exists
    have hnbr : T.neighborFinset c = Finset.univ.erase c := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_erase.mpr ⟨(T.ne_of_adj hw).symm, Finset.mem_univ w⟩
      · rw [T.card_neighborFinset_eq_degree, hc, Finset.card_erase_of_mem (Finset.mem_univ c),
          Finset.card_fin]
    have hc_adj : ∀ x : Fin 3, x ≠ c → T.Adj c x := fun x hx =>
      (T.mem_neighborFinset c x).mp (hnbr ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
    have hno_edge : ∀ x y : Fin 3, x ≠ c → y ≠ c → ¬ T.Adj x y := by
      intro x y hx hy hxy
      have hne_xy : x ≠ y := T.ne_of_adj hxy
      have hx2 : 2 ≤ T.degree x := by
        rw [← T.card_neighborFinset_eq_degree, ← Finset.card_pair (fun h : c = y => hy h.symm)]
        exact Finset.card_le_card fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact (hc_adj x hx).symm
          · exact hxy
      have hy2 : 2 ≤ T.degree y := by
        rw [← T.card_neighborFinset_eq_degree, ← Finset.card_pair (fun h : c = x => hx h.symm)]
        exact Finset.card_le_card fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact (hc_adj y hy).symm
          · exact hxy.symm
      have hsum6 : 6 ≤ T.degree 0 + T.degree 1 + T.degree 2 := by
        fin_cases c <;> fin_cases x <;> fin_cases y <;> simp_all <;> omega
      omega
    refine ⟨c, ⟨{
      toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := fun {a b} => by
        simp only [Equiv.refl_apply, SimpleGraph.starGraph_adj]
        constructor
        · rintro ⟨hne, rfl | rfl⟩
          · exact hc_adj b hne.symm
          · exact (hc_adj a hne).symm
        · intro hab
          refine ⟨T.ne_of_adj hab, ?_⟩
          by_cases ha : a = c
          · exact Or.inl ha
          · by_cases hb : b = c
            · exact Or.inr hb
            · exact False.elim (hno_edge a b ha hb hab) }⟩⟩

private theorem extremal_estradaIndex_of_isTree_fin
    (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (r : Fin n)
    (hT : T.IsTree) :
    estradaIndex (SimpleGraph.pathGraph n) ≤ estradaIndex T ∧
      estradaIndex T ≤ estradaIndex (SimpleGraph.starGraph r) ∧
      (4 ≤ n →
        (estradaIndex T = estradaIndex (SimpleGraph.pathGraph n) ↔
          Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (4 ≤ n →
        (estradaIndex T = estradaIndex (SimpleGraph.starGraph r) ↔
          ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (n ≤ 3 →
        Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
          ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) := by
  have ⟨hP_le, hP_lt⟩ := estradaIndex_pathGraph_le_and_lt
    (∑ v : Fin n, T.degree v ^ 2) T (le_refl _) hT
  refine ⟨hP_le, estradaIndex_le_starGraph T hT r, ?_, ?_, ?_⟩
  · intro hn4
    refine ⟨fun heq => ?_, fun ⟨e⟩ => estradaIndex_congr e⟩
    by_contra hnot
    exact absurd heq (ne_of_gt (hP_lt hn4 hnot))
  · intro hn4
    refine ⟨fun heq => ?_, fun ⟨c, ⟨e⟩⟩ => ?_⟩
    · by_contra hnot
      exact absurd heq (ne_of_lt (estradaIndex_lt_starGraph_of_not_iso hn4 T hT r hnot))
    · exact estradaIndex_congr (e.trans (starGraphIso c r))
  · exact isTree_le_three_iso T hT

/-- **Deng's extremal Estrada index theorem for trees.** For every tree $T$ on a finite vertex
type $V$ of cardinality $n = |V|$ ($n \ge 1$) and every vertex $r : V$,

$$EE(P_n) \le EE(T) \le EE(K_{1,n-1}),$$

where $EE$ is the Estrada index, $P_n$ is the path on $n$ vertices and $K_{1,n-1}$ is the star
on $V$ with centre $r$. For $n \ge 4$, equality on the left holds if and only if $T$ is isomorphic
to $P_n$, and equality on the right if and only if $T$ is isomorphic to a star $K_{1,n-1}$. For
$n \le 3$, $T$ is isomorphic both to $P_n$ and to a star $K_{1,n-1}$.

Source: [H. Deng, *A Proof of a Conjecture on the Estrada Index*
(Theorem 5, p. 604)][deng2009proof], which states the displayed strict chain
$EE(P_n) < EE(T) < EE(S_n)$ for every tree $T$ on $n$ vertices other than the path $P_n$ and the
star $S_n$; its upper-bound argument on pp. 604–605 (repeating Transformation I via Lemma 2) also
applies to $T = P_n$ when $n \ge 4$. The source does not state the case $n \le 3$. -/
public theorem SimpleGraph.extremal_estradaIndex_of_isTree
    {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (r : V) (hT : T.IsTree) :
    (SimpleGraph.pathGraph (Fintype.card V)).estradaIndex ≤ T.estradaIndex ∧
      T.estradaIndex ≤ (SimpleGraph.starGraph r).estradaIndex ∧
      (4 ≤ Fintype.card V →
        (T.estradaIndex = (SimpleGraph.pathGraph (Fintype.card V)).estradaIndex ↔
          Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)))) ∧
      (4 ≤ Fintype.card V →
        (T.estradaIndex = (SimpleGraph.starGraph r).estradaIndex ↔
          ∃ c : V, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (Fintype.card V ≤ 3 →
        Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) ∧
          ∃ c : V, Nonempty (T ≃g SimpleGraph.starGraph c)) := by
  let e0 : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let T' : SimpleGraph (Fin (Fintype.card V)) := T.comap e0.symm
  let iso : T ≃g T' :=
    { toEquiv := e0
      map_rel_iff' := fun {a b} => by simp [T'] }
  have hT' : T'.IsTree := iso.isTree_iff.mp hT
  have hstar : (SimpleGraph.starGraph r).estradaIndex =
      (SimpleGraph.starGraph (e0 r)).estradaIndex :=
    estradaIndex_congr
      { toEquiv := e0
        map_rel_iff' := fun {a b} => by simp [SimpleGraph.starGraph_adj] }
  have hT_eq : T.estradaIndex = T'.estradaIndex := estradaIndex_congr iso
  have hfin := extremal_estradaIndex_of_isTree_fin (Fintype.card V) T' (e0 r) hT'
  have pathIso : Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) ↔
      Nonempty (T' ≃g SimpleGraph.pathGraph (Fintype.card V)) :=
    ⟨fun ⟨e⟩ => ⟨iso.symm.trans e⟩, fun ⟨e⟩ => ⟨iso.trans e⟩⟩
  have starExists : (∃ c : V, Nonempty (T ≃g SimpleGraph.starGraph c)) ↔
      (∃ c' : Fin (Fintype.card V), Nonempty (T' ≃g SimpleGraph.starGraph c')) := by
    constructor
    · rintro ⟨c, ⟨e⟩⟩
      refine ⟨e0 c, ⟨iso.symm.trans (e.trans ?_)⟩⟩
      exact
        { toEquiv := e0
          map_rel_iff' := fun {a b} => by simp [SimpleGraph.starGraph_adj] }
    · rintro ⟨c', ⟨e⟩⟩
      refine ⟨e0.symm c', ⟨iso.trans (e.trans ?_)⟩⟩
      exact
        { toEquiv := e0.symm
          map_rel_iff' := fun {a b} => by simp [SimpleGraph.starGraph_adj] }
  rw [hT_eq, hstar]
  refine ⟨hfin.1, hfin.2.1, ?_, ?_, ?_⟩
  · intro h4
    rw [pathIso]
    exact hfin.2.2.1 h4
  · intro h4
    rw [starExists]
    exact hfin.2.2.2.1 h4
  · intro h3
    obtain ⟨hp, hs⟩ := hfin.2.2.2.2 h3
    exact ⟨pathIso.mpr hp, starExists.mpr hs⟩

end MainTheorem
