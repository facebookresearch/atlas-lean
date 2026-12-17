/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Counting Jordan blocks by nullities of powers

In a Jordan basis, applying $T-aI$ shortens the chains at $a$ by one and maps the span of
every chain at another eigenvalue onto itself. Iterating this description gives the rank,
then the nullity, and finally the number of blocks of each positive length.
-/

public section

namespace LinearMap

open Module Finset Submodule

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

private def headEmbedding (s t : ι → ℕ) (ht : ∀ i, t i ≤ s i) :
    (Σ i, Fin (t i)) ↪ Σ i, Fin (s i) :=
  Function.Embedding.sigmaMap (Function.Embedding.refl _) (fun i ↦ Fin.castLEEmb (ht i))

private lemma jordan_range_dimension [DecidableEq K]
    (T : Module.End K V) (d : ι → ℕ) (μ : ι → K) (b : Basis (Σ i, Fin (d i + 1)) K V)
    (h0 : ∀ i, T (b ⟨i, 0⟩) = μ i • b ⟨i, 0⟩)
    (hs : ∀ i (j : Fin (d i)), T (b ⟨i, j.succ⟩) = μ i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩)
    (a : K) (k : ℕ) :
    finrank K (range ((T - algebraMap K (Module.End K V) a) ^ k)) =
      ∑ i, (if μ i = a then d i + 1 - k else d i + 1) := by
  classical
  let N := T - algebraMap K (Module.End K V) a
  let c (k : ℕ) (i : ι) := if μ i = a then d i + 1 - k else d i + 1
  have hc (k i) : c k i ≤ d i + 1 := by dsimp [c]; split <;> omega
  let e (k : ℕ) := headEmbedding (fun i ↦ d i + 1) (c k) (hc k)
  let P (k : ℕ) := span K (Set.range (b ∘ e k))
  have memP (k : ℕ) (i : ι) (j : Fin (d i + 1)) (hj : j < c k i) : b ⟨i, j⟩ ∈ P k :=
    subset_span ⟨⟨i, ⟨j, hj⟩⟩, rfl⟩
  have hz (i : ι) : N (b ⟨i, 0⟩) = (μ i - a) • b ⟨i, 0⟩ := by
    simp [N, h0, sub_smul, Module.algebraMap_end_apply]
  have hn (i : ι) (j : Fin (d i)) : N (b ⟨i, j.succ⟩) =
      (μ i - a) • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩ := by
    simp [N, hs, sub_smul, Module.algebraMap_end_apply]; abel
  have mapP (k : ℕ) : (P k).map N = P (k + 1) := by
    apply le_antisymm
    · refine map_le_iff_le_comap.mpr (span_le.mpr ?_)
      rintro _ ⟨⟨i, j⟩, rfl⟩
      let j' : Fin (d i + 1) := ⟨j, (j.isLt.trans_le (hc k i))⟩
      change N (b ⟨i, j'⟩) ∈ P (k + 1)
      have hj : j'.val < c k i := j.isLt
      clear_value j'
      induction j' using Fin.cases with
      | zero =>
        rw [hz]; by_cases hm : μ i = a
        · simp [hm]
        · exact smul_mem _ _ (memP _ i 0 (by simp [c, hm]))
      | succ l =>
        rw [hn]; by_cases hm : μ i = a
        · simp only [hm, sub_self, zero_smul, zero_add]
          apply memP; simp [c, hm] at hj ⊢; omega
        · apply add_mem
          · exact smul_mem _ _ (memP _ i l.succ (by simp [c, hm]))
          · exact memP _ i l.castSucc (by simp [c, hm])
    · apply span_le.mpr
      rintro _ ⟨⟨i, j⟩, rfl⟩
      let j' : Fin (d i + 1) := ⟨j, j.isLt.trans_le (hc (k + 1) i)⟩
      change b ⟨i, j'⟩ ∈ (P k).map N
      by_cases hm : μ i = a
      · have hj := j.isLt
        simp only [c, hm, ite_true] at hj
        let l : Fin (d i) := ⟨j, by omega⟩
        refine ⟨b ⟨i, l.succ⟩, memP _ i l.succ ?_, ?_⟩
        · simp [c, hm, l]; omega
        · simpa [hm, l, j'] using hn i l
      · -- On a chain at a different eigenvalue, solve successively for each basis vector.
        have himg (l : Fin (d i + 1)) : N (b ⟨i, l⟩) ∈ (P k).map N :=
          ⟨_, memP _ i l (by simpa [c, hm] using l.isLt), rfl⟩
        have hdiv (S : Submodule K V) (v : V) (hx : (μ i - a) • v ∈ S) : v ∈ S := by
          simpa [smul_smul, sub_ne_zero.mpr hm] using S.smul_mem (μ i - a)⁻¹ hx
        induction j' using Fin.induction with
        | zero => exact hdiv _ _ (hz i ▸ himg 0)
        | succ l ih =>
          apply hdiv
          have h := ((P k).map N).sub_mem (himg l.succ) ih
          simpa [hn] using h
  have hr (k : ℕ) : range (N ^ k) = P k := by
    induction k with
    | zero =>
      rw [pow_zero]
      change range (LinearMap.id : Module.End K V) = _
      rw [LinearMap.range_id]
      refine le_antisymm ?_ le_top
      rw [← b.span_eq]; apply span_le.mpr
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact memP _ i j (by simpa [c] using j.isLt)
    | succ k ih => rw [pow_succ', Module.End.mul_eq_comp, range_comp, ih, mapP]
  change finrank K (range (N ^ k)) = _
  rw [hr]
  have hlin : LinearIndependent K (b ∘ e k) := b.linearIndependent.comp _ (e k).injective
  simpa [P, c, Fintype.card_sigma] using finrank_span_eq_card hlin

/-- **Jordan block counts from nullities of shifted powers.**
Let $T$ be a linear endomorphism over a field $K$ with a basis partitioned into a finite family
of Jordan chains. Chain $i$ has length $s_i=d_i+1$ and eigenvalue $\mu_i$.
For any scalar $a$ put $\nu_j=\dim\ker((T-aI)^j)$. Then
$\nu_j=\sum_{\mu_i=a}\min(j,s_i)$. For $j\ge1$ the number of chains at $a$ of length at
least $j$ is $\nu_j-\nu_{j-1}$, and the number of length exactly $j$ is
$2\nu_j-\nu_{j-1}-\nu_{j+1}$.

Source: E. Dummit, *Advanced Linear Algebra*, Math 4571 (Spring 2020), lecture 26,
§4.3.2, “Jordan Basis, IX–X,” PDF pp. 18–19
(https://dummit.cos.northeastern.edu/teaching_sp20_4571/4571_lecture_26_jordan_canonical_form.pdf).
The kernel extension on p. 18 gives the count at least $j$ (the subtraction printed there is
reversed); p. 19 states the exact-size formula.

For nilpotent $T$ on a nonzero finite-dimensional real or complex vector space, in the case
$a=0$ and $j=1$, S. Axler, *Linear Algebra Done Right*, 4th ed., Springer
(2024), §8C, exercise 13, p. 325 (doi:10.1007/978-3-031-41026-0,
[linear.axler.net/LADR4e.pdf](https://linear.axler.net/LADR4e.pdf)), asks the reader to prove that
the chain ends, here the vectors $b_{i,0}$, form a basis of $\ker T$, and notes that the number of
chains equals its dimension. The labelled-chain nullity sum over an arbitrary field
and the absent-scalar case are proved here.

See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 9, §4.3. -/
theorem jordanBlockCounts_of_chainBasis [DecidableEq K]
    (T : Module.End K V) (d : ι → ℕ) (μ : ι → K) (b : Basis (Σ i, Fin (d i + 1)) K V)
    (h0 : ∀ i, T (b ⟨i, 0⟩) = μ i • b ⟨i, 0⟩)
    (hs : ∀ i (j : Fin (d i)), T (b ⟨i, j.succ⟩) = μ i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩)
    (a : K) (k : ℕ) :
    let N := T - algebraMap K (Module.End K V) a
    let ν := fun t : ℕ ↦ finrank K (ker (N ^ t))
    ν k = ∑ i, (if μ i = a then min k (d i + 1) else 0) ∧
    ν (k + 1) = ν k + (univ.filter fun i ↦ μ i = a ∧ k ≤ d i).card ∧
    2 * ν (k + 1) = ν k + ν (k + 2) + (univ.filter fun i ↦ μ i = a ∧ d i = k).card := by
  classical
  let N := T - algebraMap K (Module.End K V) a
  let ν (t : ℕ) := finrank K (ker (N ^ t))
  let e (t : ℕ) (i : ι) := if μ i = a then min t (d i + 1) else 0
  let : FiniteDimensional K V := Module.Finite.of_basis b
  have dimV : finrank K V = ∑ i, (d i + 1) := by
    simpa [Fintype.card_sigma] using Module.finrank_eq_card_basis b
  have hν (t : ℕ) : ν t = ∑ i, e t i := by
    have hr := jordan_range_dimension T d μ b h0 hs a t
    have h := finrank_range_add_finrank_ker (N ^ t)
    change finrank K (range (N ^ t)) = _ at hr
    rw [hr, dimV] at h
    have he : (∑ i, (if μ i = a then d i + 1 - t else d i + 1)) +
        (∑ i, e t i) = ∑ i, (d i + 1) := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
      dsimp [e]; split <;> omega
    dsimp [ν]; omega
  have hcard (p : ι → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ i, (if p i then 1 else 0 : ℕ) := by simp
  refine ⟨hν k, ?_, ?_⟩
  · change ν (k + 1) = ν k + _
    rw [hν, hν, hcard, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    by_cases h : μ i = a <;> simp [e, h]
    split <;> omega
  · change 2 * ν (k + 1) = ν k + ν (k + 2) + _
    rw [hν, hν, hν, hcard, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    by_cases h : μ i = a <;> simp [e, h]
    split <;> omega

end LinearMap
