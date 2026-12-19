/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MultipleZeta.BradleyZhaoQuasiShuffle
public import MathlibExt.NumberTheory.MultipleZeta.OOZDuality
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The OOZ quasi-shuffle product

The map `oozT` changes the first letter of a word by a finite difference, and
`stuffleComb` extends the stuffle product to rational formal combinations.
For positive words whose first entry, when present, is at least two, the
stuffle product of their images has a unique admissible preimage under `oozT`.
OOZ evaluation of this preimage is the product of the two OOZ values.

A telescoping inverse gives existence and uniqueness. Finite sums are
multiplied by separating the two largest indices into strict inequalities
and equality, then coefficient stabilization gives the formal-series identity.

## References

* Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
  Theorem 16 (after Castillo Medina, Ebrahimi-Fard and Manchon).
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

/-- **The map $T$ of the OOZ quasi-shuffle product.** Words are finite sequences of letters
$z_k$ with $k$ a natural number. The map $T$ sends each word to a finite formal
$\mathbb{Q}$-linear combination of words: it sends the empty word $\mathbf{1}$ to $\mathbf{1}$,
and a word $z_n v$ with first letter $z_n$ to $z_n v - z_{n-1} v$, where $n - 1$ is truncated
at $0$ (so $T(z_0 v) = 0$).

In the paper $T$ is defined only on a subspace of the combinations of words; here it is defined
on all words.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Definition of the OOZ quasi-shuffle product. -/
public noncomputable def oozT : List ℕ → (List ℕ →₀ ℚ)
  | [] => Finsupp.single [] 1
  | n :: v => Finsupp.single (n :: v) 1 - Finsupp.single ((n - 1) :: v) 1

/-- **Stuffle product of formal linear combinations of words.** On words in letters $z_k$
($k$ a natural number), the stuffle product $\ast$ is the quasi-shuffle product with letter
product $z_m \diamond z_n = z_{m+n}$: $\mathbf{1} \ast w = w \ast \mathbf{1} = w$ for the empty
word $\mathbf{1}$, and $z_m u \ast z_n v = z_m (u \ast z_n v) + z_n (z_m u \ast v) +
z_{m+n} (u \ast v)$, counted with multiplicity. It is extended $\mathbb{Q}$-bilinearly to finite
formal $\mathbb{Q}$-linear combinations of words: $A \ast B = \sum_{a, b} A_a B_b \, (a \ast b)$,
where $A_a$ is the coefficient of the word $a$ in $A$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Definition of the stuffle product `∗` on `𝔥¹`. -/
public noncomputable def stuffleComb (A B : List ℕ →₀ ℚ) : List ℕ →₀ ℚ :=
  A.sum fun a x => B.sum fun b y =>
    (x * y) • ((quasiShuffle (fun m n => [m + n]) a b).map fun w => Finsupp.single w (1 : ℚ)).sum

private noncomputable def undoT : List ℕ → (List ℕ →₀ ℚ)
  | [] => Finsupp.single [] 1
  | n :: v => ∑ k ∈ Finset.Icc 2 n, Finsupp.single (k :: v) 1

private lemma undoT_succ (n : ℕ) (hn : 1 ≤ n) (v : List ℕ) :
    undoT ((n + 1) :: v) = undoT (n :: v) + Finsupp.single ((n + 1) :: v) 1 := by
  classical
  exact Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1) _

private lemma undoT_oozT (x : List ℕ) (hx : ∀ k ∈ x.head?, 2 ≤ k) :
    Finsupp.linearCombination ℚ undoT (oozT x) = Finsupp.single x 1 := by
  classical
  cases x with
  | nil => simp [oozT, undoT]
  | cons n v =>
    have hn : 2 ≤ n := hx n (by simp)
    have heq : n - 1 + 1 = n := by omega
    simp only [oozT, map_sub, Finsupp.linearCombination_single, one_smul]
    rw [← heq, undoT_succ (n - 1) (by omega)]
    simp

private lemma undoT_transform (w : List ℕ →₀ ℚ)
    (hw : ∀ x ∈ w.support, ∀ k ∈ x.head?, 2 ≤ k) :
    Finsupp.linearCombination ℚ undoT (w.sum fun x c => c • oozT x) = w := by
  classical
  change Finsupp.linearCombination ℚ undoT (Finsupp.linearCombination ℚ oozT w) = w
  rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum]
  calc
    _ = ∑ x ∈ w.support, w x • Finsupp.single x 1 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Function.comp_apply, undoT_oozT x (hw x hx)]
    _ = w := by
      simpa only [Finsupp.sum, Finsupp.smul_single, smul_eq_mul, mul_one] using w.sum_single

private lemma oozT_injective (w z : List ℕ →₀ ℚ)
    (hw : ∀ x ∈ w.support, ∀ k ∈ x.head?, 2 ≤ k)
    (hz : ∀ x ∈ z.support, ∀ k ∈ x.head?, 2 ≤ k)
    (h : (w.sum fun x c => c • oozT x) = z.sum fun x c => c • oozT x) : w = z := by
  have h' := congrArg (Finsupp.linearCombination ℚ undoT) h
  simpa only [undoT_transform w hw, undoT_transform z hz] using h'

private noncomputable def shuffleWords (u v : List ℕ) : List ℕ →₀ ℚ :=
  ((quasiShuffle (fun m n => [m + n]) u v).map fun w => Finsupp.single w (1 : ℚ)).sum

private noncomputable def stuffleMap :
    (List ℕ →₀ ℚ) →ₗ[ℚ] (List ℕ →₀ ℚ) →ₗ[ℚ] (List ℕ →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun a => Finsupp.linearCombination ℚ (shuffleWords a)

private lemma stuffleMap_apply (A B : List ℕ →₀ ℚ) : stuffleMap A B = stuffleComb A B := by
  classical
  simp [stuffleMap, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    Finset.smul_sum, smul_smul, stuffleComb, shuffleWords]

private lemma stuffleComb_sub_left (A B C : List ℕ →₀ ℚ) :
    stuffleComb (A - B) C = stuffleComb A C - stuffleComb B C := by
  simp only [← stuffleMap_apply, map_sub, LinearMap.sub_apply]

private lemma stuffleComb_sub_right (A B C : List ℕ →₀ ℚ) :
    stuffleComb A (B - C) = stuffleComb A B - stuffleComb A C := by
  simp only [← stuffleMap_apply, map_sub]

private lemma stuffleComb_single (u v : List ℕ) :
    stuffleComb (Finsupp.single u 1) (Finsupp.single v 1) = shuffleWords u v := by
  simp [← stuffleMap_apply, stuffleMap]

private noncomputable def forgetHead : List ℕ → (List ℕ →₀ ℚ)
  | [] => 0
  | _ :: v => Finsupp.single (1 :: v) 1

private lemma forgetHead_shuffle (a b : ℕ) (u v : List ℕ) :
    Finsupp.linearCombination ℚ forgetHead (shuffleWords (a :: u) (b :: v)) =
      Finsupp.linearCombination ℚ (fun t => Finsupp.single (1 :: t) 1)
        (shuffleWords u (b :: v) + shuffleWords (a :: u) v + shuffleWords u v) := by
  classical
  simp [shuffleWords, quasiShuffle.eq_3, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, map_list_sum, forgetHead, add_assoc]

private lemma forgetHead_stuffle (u v : List ℕ) :
    Finsupp.linearCombination ℚ forgetHead (stuffleComb (oozT u) (oozT v)) = 0 := by
  classical
  cases u with
  | nil =>
    cases v with
    | nil => simp [oozT, stuffleComb_single, shuffleWords, quasiShuffle, forgetHead]
    | cons b v =>
      simp [oozT, stuffleComb_sub_right, stuffleComb_single, shuffleWords,
        quasiShuffle, forgetHead]
  | cons a u =>
    cases v with
    | nil =>
      simp [oozT, stuffleComb_sub_left, stuffleComb_single, shuffleWords,
        quasiShuffle, forgetHead]
    | cons b v =>
      simp only [oozT, stuffleComb_sub_left, stuffleComb_sub_right,
        stuffleComb_single, map_sub, forgetHead_shuffle, map_add]
      abel

private lemma oozT_undoT (x : List ℕ) (hx : ∀ k ∈ x, 1 ≤ k) :
    Finsupp.linearCombination ℚ oozT (undoT x) = Finsupp.single x 1 - forgetHead x := by
  classical
  cases x with
  | nil => simp [undoT, oozT, forgetHead]
  | cons n v =>
    have hn : 1 ≤ n := hx n (by simp)
    clear hx
    induction n, hn using Nat.le_induction with
    | base => simp [undoT, forgetHead]
    | succ n hn ih =>
      rw [undoT_succ n hn, map_add, Finsupp.linearCombination_single, one_smul, ih]
      simp only [oozT, Nat.add_sub_cancel, forgetHead]
      abel

private lemma oozT_undoT_comb (w : List ℕ →₀ ℚ)
    (hw : ∀ x ∈ w.support, ∀ k ∈ x, 1 ≤ k) :
    Finsupp.linearCombination ℚ oozT (Finsupp.linearCombination ℚ undoT w) =
      w - Finsupp.linearCombination ℚ forgetHead w := by
  classical
  rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_apply]
  calc
    _ = w.sum (fun x c => c • (Finsupp.single x 1 - forgetHead x)) := by
      apply Finset.sum_congr rfl
      intro x hx
      change w x • Finsupp.linearCombination ℚ oozT (undoT x) = _
      rw [oozT_undoT x (hw x hx)]
    _ = _ := by
      simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single,
        smul_eq_mul, mul_one, Finsupp.linearCombination_apply]
      congr 1
      exact w.sum_single

private lemma undoT_admissible (w : List ℕ →₀ ℚ)
    (hw : ∀ x ∈ w.support, ∀ k ∈ x, 1 ≤ k) :
    ∀ x ∈ (Finsupp.linearCombination ℚ undoT w).support,
      (∀ k ∈ x, 1 ≤ k) ∧ ∀ k ∈ x.head?, 2 ≤ k := by
  classical
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Finsupp.mem_support_finsetSum x hx
  have hxy' := Finsupp.support_smul hxy
  cases y with
  | nil =>
    have heq : x = [] := by simpa [undoT] using hxy'
    subst x
    simp
  | cons n v =>
    obtain ⟨k, hk, hxk⟩ := Finsupp.mem_support_finsetSum x hxy'
    have heq : x = k :: v := by simpa using hxk
    subst x
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    constructor
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · exact hw (n :: v) hy j (List.mem_cons_of_mem n hj)
    · simpa using hk2

private lemma oozT_positive (u : List ℕ) (hu : ∀ k ∈ u, 1 ≤ k)
    (hu₁ : ∀ k ∈ u.head?, 2 ≤ k) :
    ∀ x ∈ (oozT u).support, ∀ k ∈ x, 1 ≤ k := by
  classical
  intro x hx
  cases u with
  | nil =>
    have heq : x = [] := by simpa [oozT] using hx
    subst x
    simp
  | cons n u =>
    have hn : 2 ≤ n := hu₁ n (by simp)
    rcases Finset.mem_union.mp (Finsupp.support_sub hx) with hx | hx
    · have heq : x = n :: u := by simpa using hx
      subst x
      exact hu
    · have heq : x = (n - 1) :: u := by simpa using hx
      subst x
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · omega
      · exact hu k (List.mem_cons_of_mem n hk)

private lemma positive_shuffle (u v x : List ℕ) (hu : ∀ k ∈ u, 1 ≤ k)
    (hv : ∀ k ∈ v, 1 ≤ k) (hx : x ∈ quasiShuffle (fun m n => [m + n]) u v) :
    ∀ k ∈ x, 1 ≤ k := by
  induction u generalizing v x with
  | nil =>
    have heq : x = v := by simpa [quasiShuffle] using hx
    subst x
    exact hv
  | cons a u ihu =>
    induction v generalizing x with
    | nil =>
      have heq : x = a :: u := by simpa [quasiShuffle] using hx
      subst x
      exact hu
    | cons b v ihv =>
      obtain ⟨ha, hu'⟩ := List.forall_mem_cons.mp hu
      obtain ⟨hb, hv'⟩ := List.forall_mem_cons.mp hv
      simp only [quasiShuffle.eq_3, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, List.mem_map] at hx
      rcases hx with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
        simp only [List.forall_mem_cons]
      · exact ⟨ha, ihu (b :: v) t hu' hv ht⟩
      · exact ⟨hb, ihv t hv' ht⟩
      · exact ⟨by omega, ihu v t hu' hv' ht⟩

private lemma shuffleWords_positive (u v : List ℕ) (hu : ∀ k ∈ u, 1 ≤ k)
    (hv : ∀ k ∈ v, 1 ≤ k) :
    ∀ x ∈ (shuffleWords u v).support, ∀ k ∈ x, 1 ≤ k := by
  classical
  intro x hx
  have hx' : x ∈ (((quasiShuffle (fun m n => [m + n]) u v).map
      fun w => Finsupp.single w (1 : ℚ)) : Multiset (List ℕ →₀ ℚ)).sum.support := by
    simpa [shuffleWords] using hx
  obtain ⟨f, hf, hxf⟩ := Finsupp.mem_support_multiset_sum x hx'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hf)
  have heq : x = y := by simpa using hxf
  subst x
  exact positive_shuffle u v y hu hv hy

private lemma stuffleComb_positive (A B : List ℕ →₀ ℚ)
    (hA : ∀ x ∈ A.support, ∀ k ∈ x, 1 ≤ k)
    (hB : ∀ x ∈ B.support, ∀ k ∈ x, 1 ≤ k) :
    ∀ x ∈ (stuffleComb A B).support, ∀ k ∈ x, 1 ≤ k := by
  classical
  intro x hx
  obtain ⟨u, hu, hxu⟩ := Finsupp.mem_support_finsetSum x hx
  obtain ⟨v, hv, hxv⟩ := Finsupp.mem_support_finsetSum x hxu
  exact shuffleWords_positive u v (hA u hu) (hB v hv) x (Finsupp.support_smul hxv)

private lemma existsUnique_oozT (u v : List ℕ)
    (hu : ∀ k ∈ u, 1 ≤ k) (hu₁ : ∀ k ∈ u.head?, 2 ≤ k)
    (hv : ∀ k ∈ v, 1 ≤ k) (hv₁ : ∀ k ∈ v.head?, 2 ≤ k) :
    ∃! w : List ℕ →₀ ℚ,
      (∀ x ∈ w.support, (∀ k ∈ x, 1 ≤ k) ∧ ∀ k ∈ x.head?, 2 ≤ k) ∧
      (w.sum fun x c => c • oozT x) = stuffleComb (oozT u) (oozT v) := by
  classical
  let S := stuffleComb (oozT u) (oozT v)
  have hS := stuffleComb_positive (oozT u) (oozT v)
    (oozT_positive u hu hu₁) (oozT_positive v hv hv₁)
  let w := Finsupp.linearCombination ℚ undoT S
  have hw := undoT_admissible S hS
  have hwT : (w.sum fun x c => c • oozT x) = S := by
    change Finsupp.linearCombination ℚ oozT (Finsupp.linearCombination ℚ undoT S) = S
    rw [oozT_undoT_comb S hS, forgetHead_stuffle, sub_zero]
  refine ⟨w, ⟨hw, hwT⟩, ?_⟩
  intro z hz
  exact oozT_injective z w (fun x hx => (hz.1 x hx).2)
    (fun x hx => (hw x hx).2) (hz.2.trans hwT.symm)

private noncomputable def oozEncode : List ℕ → List (ℕ × Polynomial ℚ)
  | [] => []
  | n :: v => (n, Polynomial.X) :: v.map (fun k => (k, 1))

private lemma partial_constant_numerators (v : List ℕ) (M : ℕ) :
    qMZVPartial (v.map fun k => (k, 1)) M = oozQMZVPartial v M := by
  induction v generalizing M with
  | nil => rfl
  | cons n v ih => simp [qMZVPartial, oozQMZVPartial, ih]

private lemma oozEncode_eval (u : List ℕ) : qMZV (oozEncode u) = oozQMZV u := by
  cases u with
  | nil => rfl
  | cons n v =>
    ext N
    simp [oozEncode, qMZV, oozQMZV, partial_constant_numerators]

private lemma evalT_partial (u : List ℕ) (hu : ∀ k ∈ u.head?, 1 ≤ k) (M : ℕ) :
    Finsupp.linearCombination ℚ (fun x => oozQMZVPartial x M) (oozT u) =
      qMZVPartial (oozEncode u) M := by
  classical
  cases u with
  | nil => simp [oozT, oozEncode, oozQMZVPartial, qMZVPartial]
  | cons n v =>
    have hn : 1 ≤ n := hu n (by simp)
    simp only [oozT, map_sub, Finsupp.linearCombination_single, one_smul,
      oozEncode, qMZVPartial, Polynomial.aeval_X, partial_constant_numerators,
      oozQMZVPartial, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    have hm0 : 0 < m := (Finset.mem_Ioo.mp hm).1
    have hy := PowerSeries.mul_inv_cancel (1 - (X : ℚ⟦X⟧) ^ m) (by simp [hm0.ne'])
    have hpow : ((1 - (X : ℚ⟦X⟧) ^ m)⁻¹) ^ (n - 1) =
        (1 - X ^ m) * ((1 - X ^ m)⁻¹) ^ n := by
      calc
        _ = ((1 - (X : ℚ⟦X⟧) ^ m) * (1 - X ^ m)⁻¹) * ((1 - X ^ m)⁻¹) ^ (n - 1) := by
          rw [hy, one_mul]
        _ = _ := by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
    rw [hpow]
    ring

private lemma coeff_evalT_partial (u : List ℕ) (hu : ∀ k ∈ u.head?, 1 ≤ k)
    (N M : ℕ) (hNM : N < M) :
    coeff N (Finsupp.linearCombination ℚ (fun x => oozQMZVPartial x M) (oozT u)) =
      coeff N (oozQMZV u) := by
  rw [evalT_partial u hu M, ← oozEncode_eval u]
  symm
  apply coeff_qMZV_eq_coeff_partial _ _ hNM
  cases u <;> simp [oozEncode]

private lemma coeff_evalT_comb (w : List ℕ →₀ ℚ)
    (hw : ∀ x ∈ w.support, ∀ k ∈ x.head?, 1 ≤ k) (N M : ℕ) (hNM : N < M) :
    coeff N (Finsupp.linearCombination ℚ (fun x => oozQMZVPartial x M)
      (Finsupp.linearCombination ℚ oozT w)) =
      coeff N (w.sum fun x c => c • oozQMZV x) := by
  classical
  rw [Finsupp.apply_linearCombination ℚ
    (Finsupp.linearCombination ℚ (fun x => oozQMZVPartial x M)) oozT w,
    Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro x hx
  change w x • coeff N (Finsupp.linearCombination ℚ (fun x => oozQMZVPartial x M) (oozT x)) = _
  rw [coeff_evalT_partial x (hw x hx) N M hNM]

private lemma triangular_sum (M : ℕ) (f g : ℕ → ℚ⟦X⟧) :
    (∑ i ∈ Finset.Ioo 0 M, f i) * (∑ j ∈ Finset.Ioo 0 M, g j) =
      (∑ i ∈ Finset.Ioo 0 M, f i * ∑ j ∈ Finset.Ioo 0 i, g j) +
      (∑ j ∈ Finset.Ioo 0 M, g j * ∑ i ∈ Finset.Ioo 0 j, f i) +
      ∑ i ∈ Finset.Ioo 0 M, f i * g i := by
  classical
  have hlt (i : ℕ) (hi : i ∈ Finset.Ioo 0 M) :
      (Finset.Ioo 0 M).filter (fun j => j < i) = Finset.Ioo 0 i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ioo] at *
    omega
  rw [Finset.sum_mul_sum]
  calc
    _ = ∑ i ∈ Finset.Ioo 0 M, ∑ j ∈ Finset.Ioo 0 M,
        ((if j < i then f i * g j else 0) + (if i < j then f i * g j else 0) +
          (if i = j then f i * g j else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rcases lt_trichotomy i j with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_gt]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => if i < j then f i * g j else 0)]
      congr 1
      · congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.sum_filter, hlt i hi, Finset.mul_sum]
        · apply Finset.sum_congr rfl
          intro j hj
          rw [← Finset.sum_filter, hlt j hj, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          exact mul_comm _ _
      · apply Finset.sum_congr rfl
        intro i hi
        simp [hi]

private lemma partial_prefix_sum (l : List (List ℕ)) (a M : ℕ) :
    (l.map fun w => oozQMZVPartial (a :: w) M).sum =
      ∑ m ∈ Finset.Ioo 0 M, ((1 - X ^ m)⁻¹) ^ a *
        (l.map fun w => oozQMZVPartial w m).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, oozQMZVPartial, mul_add, Finset.sum_add_distrib]

private lemma partial_shuffle (u v : List ℕ) (M : ℕ) :
    oozQMZVPartial u M * oozQMZVPartial v M =
      ((quasiShuffle (fun a b => [a + b]) u v).map fun w => oozQMZVPartial w M).sum := by
  classical
  induction u generalizing v M with
  | nil => simp [quasiShuffle, oozQMZVPartial]
  | cons a u ihu =>
    induction v generalizing M with
    | nil => simp [quasiShuffle, oozQMZVPartial]
    | cons b v ihv =>
      rw [oozQMZVPartial, oozQMZVPartial, triangular_sum]
      simp only [quasiShuffle.eq_3, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.sum_append, List.map_map, Function.comp_def,
        partial_prefix_sum, ← ihu, ← ihv]
      simp only [oozQMZVPartial, pow_add]
      congr 1
      · congr 1 <;> apply Finset.sum_congr rfl <;> intro m hm <;> ring
      · apply Finset.sum_congr rfl
        intro m hm
        ring

private lemma eval_stuffle_partial (A B : List ℕ →₀ ℚ) (M : ℕ) :
    Finsupp.linearCombination ℚ (fun x => oozQMZVPartial x M) (stuffleComb A B) =
      Finsupp.linearCombination ℚ (fun x => oozQMZVPartial x M) A *
        Finsupp.linearCombination ℚ (fun x => oozQMZVPartial x M) B := by
  classical
  simp only [stuffleComb, Finsupp.sum, map_sum, map_smul, map_list_sum,
    List.map_map, Function.comp_def, Finsupp.linearCombination_single, one_smul,
    ← partial_shuffle]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul_sum,
    smul_smul, mul_comm]

/-- **OOZ qMZVs respect the OOZ quasi-shuffle product.** Identify words in letters $z_k$ with
lists $(k_1, \dots, k_r)$ of natural numbers, and call such a word admissible if every
$k_i \ge 1$ and, when $r \ge 1$, $k_1 \ge 2$. Let $T$ send the empty word $\mathbf{1}$ to
$\mathbf{1}$ and a word $z_n v$ with first letter $z_n$ to the formal $\mathbb{Q}$-linear
combination $z_n v - z_{n-1} v$ (with $n - 1$ truncated at $0$). Extend $T$ and the
Ohno–Okuda–Zudilin qMZV $\zeta_q^{\mathrm{OOZ}}$ $\mathbb{Q}$-linearly to finite formal
$\mathbb{Q}$-linear combinations of words, and let $\ast$ be the stuffle product (the
quasi-shuffle product with letter product $z_m \diamond z_n = z_{m+n}$) of such combinations.
For all admissible words $u$ and $v$, there is exactly one finite formal $\mathbb{Q}$-linear
combination $w$ of admissible words with $T(w) = T(u) \ast T(v)$, and every finite formal
$\mathbb{Q}$-linear combination $w$ of admissible words with $T(w) = T(u) \ast T(v)$ satisfies
$\zeta_q^{\mathrm{OOZ}}(w) = \zeta_q^{\mathrm{OOZ}}(u) \, \zeta_q^{\mathrm{OOZ}}(v)$.

Thus the OOZ quasi-shuffle product, defined by $T(u \ast_{\mathrm{OOZ}} v) = T(u) \ast T(v)$,
is well defined, and $\zeta_q^{\mathrm{OOZ}}$ is multiplicative for it.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 16 (after Castillo Medina, Ebrahimi-Fard and Manchon) (`integers-2024-A6-thm-16`). -/
public theorem oozQMZV_mul_eq_of_oozT_eq_stuffleComb (u v : List ℕ)
    (hu : ∀ k ∈ u, 1 ≤ k) (hu₁ : ∀ k₁ ∈ u.head?, 2 ≤ k₁)
    (hv : ∀ k ∈ v, 1 ≤ k) (hv₁ : ∀ k₁ ∈ v.head?, 2 ≤ k₁) :
    (∃! w : List ℕ →₀ ℚ, (∀ x ∈ w.support, (∀ k ∈ x, 1 ≤ k) ∧ ∀ k₁ ∈ x.head?, 2 ≤ k₁) ∧
        (w.sum fun x c => c • oozT x) = stuffleComb (oozT u) (oozT v)) ∧
      ∀ w : List ℕ →₀ ℚ, (∀ x ∈ w.support, (∀ k ∈ x, 1 ≤ k) ∧ ∀ k₁ ∈ x.head?, 2 ≤ k₁) →
        (w.sum fun x c => c • oozT x) = stuffleComb (oozT u) (oozT v) →
        (w.sum fun x c => c • oozQMZV x) = oozQMZV u * oozQMZV v
    := by
  constructor
  · exact existsUnique_oozT u v hu hu₁ hv hv₁
  · intro w hw hT
    ext N
    rw [← coeff_evalT_comb w (fun x hx k hk => le_trans (by decide) ((hw x hx).2 k hk))
      N (N + 1) (Nat.lt_succ_self N)]
    change coeff N (Finsupp.linearCombination ℚ (fun x => oozQMZVPartial x (N + 1))
      (w.sum fun x c => c • oozT x)) = _
    rw [hT, eval_stuffle_partial, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ hij
    have hij' := Finset.mem_antidiagonal.mp hij
    rw [coeff_evalT_partial u (fun k hk => le_trans (by decide) (hu₁ k hk))
        i (N + 1) (by omega),
      coeff_evalT_partial v (fun k hk => le_trans (by decide) (hv₁ k hk))
        j (N + 1) (by omega)]

end

end MetaMathlibExt
