/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Tanner distance from expansion of subsets of a word's support

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.4, Theorem 11.4.4, pp. 216–217, and §11.7, Exercise 11.13(1),
p. 230.
-/

@[expose] public section

namespace Cslib.CodingTheory.LinearCode

open Finset

variable {F L R : Type*} [Field F] {d : ℕ}

/-- **Left-vertex Tanner code with ordered check ports.**
Let $F$ be a field, $L$ the coordinate set, $R$ the check set, and $d$ a natural number. Each
check $v$ has an injection $p_v$ from the $d$ port indices to $L$. Given a length-$d$ linear
code $D$ over $F$, take the subspace of words $x:L\to F$ for which $x\circ p_v$ belongs to
$D$ at every check. The port order is part of the specification of each check.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.4, Definition 11.4.1 and Theorem 11.4.4, pp. 215–217. This
uses left-vertex symbols and allows any coefficient field. -/
noncomputable def leftTannerCode (port : R → Fin d ↪ L) (D : LinearCode F (Fin d)) :
    LinearCode F L := ⨅ v, D.comap (LinearMap.funLeft F F (port v))

private lemma local_mem {port : R → Fin d ↪ L} {D : LinearCode F (Fin d)} {x : L → F}
    (hx : x ∈ leftTannerCode port D) (v : R) : x ∘ port v ∈ D :=
  (Submodule.mem_iInf _).mp hx v

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq F]

private lemma touched_bound (port : R → Fin d ↪ L) (D : LinearCode F (Fin d)) {c Δ : ℕ}
    (hreg : ∀ i : L, #{p : R × Fin d | port p.1 p.2 = i} = c) (hD : (Δ : ℕ∞) ≤ D.minDist)
    {x : L → F} (hx : x ∈ leftTannerCode port D) {T : Finset L}
    (hT : ∀ i ∈ T, x i ≠ 0) :
    Δ * #{v : R | ∃ j, port v j ∈ T} ≤ c * hammingNorm x := by
  classical
  let S := univ.filter fun i ↦ x i ≠ 0
  let N := univ.filter fun v : R ↦ ∃ j, port v j ∈ T
  have hlocal (v : R) (hv : v ∈ N) : Δ ≤ hammingNorm (x ∘ port v) := by
    obtain ⟨j, hj⟩ := (mem_filter.mp hv).2
    have hn : x ∘ port v ≠ 0 := fun h ↦ hT _ hj (congrFun h j)
    have h := hD.trans (minDist_le (local_mem hx v) D.zero_mem hn)
    rw [hammingDist_zero_right] at h
    exact_mod_cast h
  have hsum : ∑ v : R, hammingNorm (x ∘ port v) = c * S.card := by
    have h := sum_card_fiberwise_eq_card_filter (univ : Finset (R × Fin d)) S
      (fun p ↦ port p.1 p.2)
    simp_rw [hreg, sum_const, nsmul_eq_mul, Nat.cast_id] at h
    rw [mul_comm, h, card_filter, Fintype.sum_prod_type]
    simp [hammingNorm, card_filter, S]
  calc Δ * N.card = ∑ _ ∈ N, Δ := by simp [mul_comm]
       _ ≤ ∑ v ∈ N, hammingNorm (x ∘ port v) := sum_le_sum hlocal
       _ ≤ ∑ v : R, hammingNorm (x ∘ port v) := sum_le_sum_of_subset (subset_univ _)
       _ = _ := hsum

/-- **Strengthened distance bound from vertex expansion.**
Let $F$ be a field with decidable equality and let $L,R$ be finite sets of left vertices and
checks, with decidable equality on $L$. At each check $v$, $d$ ordered ports name distinct
left vertices; each left vertex occurs on $c>0$ ports overall. The inner linear code $D$ of
length $d$ has minimum Hamming distance at least the positive integer $\Delta$. Write $C$ for
the left-vertex Tanner code imposing $D$ at every check. Suppose $B\ge0$ is a real cutoff and
$\alpha>c/\Delta$: every nonempty set $S\subseteq L$ of size at most $B$ touches at least
$\alpha|S|$ distinct checks. Every nonzero $x\in C$ has weight strictly larger than $B$ and at
least $\alpha\Delta\lfloor B\rfloor/c$. Consequently $d(C)$ is at least the ceiling of the
second bound, with infinite distance allowed for the zero code.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.4, Theorem 11.4.4, pp. 216–217, proves the binary bound >γn.
Section 11.7, Exercise 11.13(1), p. 230, asks for the strict improvement >αγnΔ/c. Here the
finite arbitrary-field bound is >B and ≥αΔ⌊B⌋/c, not a strict improvement at the second
threshold. -/
theorem leftTannerCode_distance_of_expansion (port : R → Fin d ↪ L) (D : LinearCode F (Fin d))
    {c Δ : ℕ} (hc : 0 < c) (hΔ : 0 < Δ) (hD : (Δ : ℕ∞) ≤ D.minDist)
    (hreg : ∀ i : L, #{p : R × Fin d | port p.1 p.2 = i} = c) {B α : ℝ} (hB : 0 ≤ B)
    (hα : (c : ℝ) / Δ < α) (hexp : ∀ S : Finset L, S.Nonempty → (S.card : ℝ) ≤ B →
      α * S.card ≤ (#{v : R | ∃ j, port v j ∈ S} : ℕ)) :
    let C := leftTannerCode port D
    let b := α * Δ * (⌊B⌋₊ : ℕ) / c
    (∀ x ∈ C, x ≠ 0 → B < (hammingNorm x : ℝ) ∧ b ≤ (hammingNorm x : ℝ)) ∧
      (⌈b⌉₊ : ℕ∞) ≤ C.minDist := by
  intro C b
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hfactor := (div_lt_iff₀ hΔ').mp hα
  have hword (x : L → F) (hx : x ∈ C) (hn : x ≠ 0) :
      B < (hammingNorm x : ℝ) ∧ b ≤ (hammingNorm x : ℝ) := by
    let S := univ.filter (fun i ↦ x i ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have bounds (T : Finset L) (hTS : T ⊆ S) (hTB : (T.card : ℝ) ≤ B) :
        α * T.card * Δ ≤ (c : ℝ) * S.card := by
      rcases T.eq_empty_or_nonempty with rfl | hT
      · simp only [card_empty, Nat.cast_zero, mul_zero, zero_mul]; positivity
      have hedge : (Δ : ℝ) * (#{v : R | ∃ j, port v j ∈ T} : ℕ) ≤ (c : ℝ) * S.card := by
        exact_mod_cast touched_bound port D hreg hD hx (fun i hi ↦ (mem_filter.mp (hTS hi)).2)
      exact (mul_le_mul_of_nonneg_right (hexp T hT hTB) hΔ'.le).trans (mul_comm (Δ : ℝ) _ ▸ hedge)
    have hgt : B < (S.card : ℝ) := by
      by_contra! hsmall
      have h := bounds S (fun _ hi ↦ hi) hsmall
      have hstrict := mul_lt_mul_of_pos_right hfactor
        (show (0 : ℝ) < S.card by exact_mod_cast hS.card_pos)
      linarith
    have hfloor := Nat.floor_le hB
    have hK : ⌊B⌋₊ ≤ S.card := by exact_mod_cast hfloor.trans hgt.le
    obtain ⟨T, hTS, hcard⟩ := S.exists_subset_card_eq hK
    refine ⟨hgt, (div_le_iff₀ hc').mpr ?_⟩
    have h := bounds T hTS (by simpa only [hcard] using hfloor)
    rw [hcard] at h
    change _ ≤ (S.card : ℝ) * c
    linarith
  refine ⟨hword, ?_⟩
  rw [minDist_eq_minWeight, le_minWeight_iff]
  intro x hx hn
  exact_mod_cast (Nat.ceil_le.mpr (hword x hx hn).2)

end Cslib.CodingTheory.LinearCode
