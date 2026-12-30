/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Rotations of the circle have Kolmogorov–Sinai entropy zero

This file proves `ksEntropy_addCircle_rotation_eq_zero`: for any real `α`, the rotation
`x ↦ x + α` of the circle `ℝ / ℤ` (`AddCircle (1 : ℝ)`) with its Haar probability measure
`AddCircle.haarAddCircle` has Kolmogorov–Sinai entropy `0` (O. Sarig, *Lecture Notes on Ergodic
Theory*, Proposition 4.7, for irrational `α`; the irrationality hypothesis is dropped here because
the proof does not use it).

Sarig derives the irrational case from the generator theorem. The proof here is direct and does not
use the irrationality of `α`: it shows `h(T, ξ) = 0` for the rotation `T` and every finite
measurable partition `ξ`, writing `H` for `partitionEntropy` and `ξⁿ` for `iterateJoin T ξ n`.

* Entropy inequalities for finite partitions: `H(ξ ∨ η ∨ ζ) + H(η) ≤ H(ξ ∨ η) + H(η ∨ ζ)` (from
  the concavity of `Real.negMulLog`), hence `H(ξⁿ) ≤ H(ηⁿ) + n (H(ξ ∨ η) - H(η))` for a
  measure-preserving `T`, and a Fano-type bound on `H(ξ ∨ η) - H(η)` when each atom of `ξ`
  nearly coincides with an atom of `η`.
* A set of the circle has finitely many cut points `Θ` if membership of `x ∈ (0, 1]` depends only
  on which points of `Θ` lie below `x`. Such sets form a ring generating the Borel σ-algebra,
  so they approximate every measurable set; the preimage under a rotation of a set with cut
  points `Θ` has at most `2 |Θ| + 1` cut points.
* If every atom of a partition `η` into disjoint sets has its cut points in `Θ`, then `ηⁿ` has at
  most `(2 |Θ| + 1) n + 1` nonempty atoms, so `H(ηⁿ) ≤ log ((2 |Θ| + 1) n + 1)`. Approximating
  `ξ` by such an `η` with `H(ξ ∨ η) - H(η) < ε` gives `h(T, ξ) ≤ ε`.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (2023), Proposition 4.7.
-/

@[expose] public section

namespace MathlibExt.Dynamics.KolmogorovSinaiWanted

open MeasureTheory Filter Topology Finset
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open scoped ENNReal

/-- For real numbers $q$ and $c \ge 0$ such that $q = 0$ whenever $c = 0$,
$c \, \varphi(q / c) = \varphi(q) + q \log c$, where $\varphi(t) = -t \log t$ is `Real.negMulLog`,
with Lean's conventions $q / 0 = 0$ and $\log 0 = 0$.

Source: derived here. -/
lemma mul_negMulLog_div {q c : ℝ} (hc : 0 ≤ c) (hqc : c = 0 → q = 0) :
    c * Real.negMulLog (q / c) = Real.negMulLog q + q * Real.log c := by
  rcases eq_or_lt_of_le hc with h | h
  · subst h
    simp [hqc rfl]
  · rcases eq_or_ne q 0 with hq | hq
    · simp [hq]
    · have hcq : c * (q / c) = q := by field_simp
      simp only [Real.negMulLog, Real.log_div hq h.ne']
      calc c * (-(q / c) * (Real.log q - Real.log c))
          = -(c * (q / c)) * (Real.log q - Real.log c) := by ring
        _ = -q * Real.log q + q * Real.log c := by rw [hcq]; ring

/-- Let $I$ and $K$ be finite types and let $q_{ik} \ge 0$ be real numbers for $i \in I$ and
$k \in K$, with row sums $r_i = \sum_k q_{ik}$, column sums $c_k = \sum_i q_{ik}$ and total
$Q = \sum_{i, k} q_{ik}$. Then
$\sum_{i, k} \varphi(q_{ik}) + \varphi(Q) \le \sum_i \varphi(r_i) + \sum_k \varphi(c_k)$, where
$\varphi(t) = -t \log t$ is `Real.negMulLog`. The proof applies Jensen's inequality for the concave
function $\varphi$ (`Real.concaveOn_negMulLog`) to each row.

Source: derived here. -/
lemma sum_negMulLog_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ι → κ → ℝ)
    (hq : ∀ i k, 0 ≤ q i k) :
    ∑ i, ∑ k, Real.negMulLog (q i k) + Real.negMulLog (∑ i, ∑ k, q i k) ≤
      ∑ i, Real.negMulLog (∑ k, q i k) + ∑ k, Real.negMulLog (∑ i, q i k) := by
  set c : κ → ℝ := fun k => ∑ i, q i k with hc_def
  set s := ∑ i, ∑ k, q i k with hs_def
  have hc0 : ∀ k, 0 ≤ c k := fun k => sum_nonneg fun i _ => hq i k
  have hs : s = ∑ k, c k := Finset.sum_comm
  have hqc : ∀ i k, c k = 0 → q i k = 0 := fun i k h =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hq j k)).1 h i (mem_univ _)
  rcases eq_or_lt_of_le (sum_nonneg fun k _ => hc0 k : 0 ≤ ∑ k, c k) with h0 | hpos
  · have hc : ∀ k, c k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hc0 k)).1 h0.symm k (mem_univ _)
    have h : ∀ i k, q i k = 0 := fun i k => hqc i k (hc k)
    simp [s, h]
  rw [← hs] at hpos
  have key : ∀ i, ∑ k, (Real.negMulLog (q i k) + q i k * Real.log (c k)) ≤
      Real.negMulLog (∑ k, q i k) + (∑ k, q i k) * Real.log s := by
    intro i
    have hJ := Real.concaveOn_negMulLog.le_map_sum (t := univ) (w := fun k => c k / s)
      (p := fun k => q i k / c k) (fun k _ => div_nonneg (hc0 k) hpos.le)
      (by rw [← sum_div, ← hs, div_self hpos.ne'])
      (fun k _ => Set.mem_Ici.2 (div_nonneg (hq i k) (hc0 k)))
    have hsum : ∑ k, (c k / s) • (q i k / c k) = (∑ k, q i k) / s := by
      rw [sum_div]
      refine sum_congr rfl fun k _ => ?_
      rcases eq_or_ne (c k) 0 with h | h
      · simp [h, hqc i k h]
      · rw [smul_eq_mul]
        field_simp
    rw [hsum] at hJ
    have h1 : ∑ k, (Real.negMulLog (q i k) + q i k * Real.log (c k)) =
        s * ∑ k, (c k / s) • Real.negMulLog (q i k / c k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul, ← mul_negMulLog_div (hc0 k) (hqc i k)]
      field_simp
    have h2 : Real.negMulLog (∑ k, q i k) + (∑ k, q i k) * Real.log s =
        s * Real.negMulLog ((∑ k, q i k) / s) :=
      (mul_negMulLog_div hpos.le fun h => absurd h hpos.ne').symm
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hJ hpos.le
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => key i
  simp only [sum_add_distrib] at hsum
  rw [← sum_mul] at hsum
  have h3 : ∑ i, ∑ k, q i k * Real.log (c k) = - ∑ k, Real.negMulLog (c k) := by
    rw [sum_comm]
    simp only [Real.negMulLog, ← sum_mul, c]
    simp
  have h4 : s * Real.log s = - Real.negMulLog s := by simp [Real.negMulLog]
  rw [h3, ← hs_def, h4] at hsum
  linarith

/-- Let $S$ be a finite set and let $x_k \ge 0$ be real numbers for $k \in S$, with sum
$s = \sum_{k \in S} x_k$. Then $\sum_{k \in S} \varphi(x_k) \le \varphi(s) + s \log |S|$, where
$\varphi(t) = -t \log t$ is `Real.negMulLog` (for $S = \emptyset$ both sides are $0$). This is
Jensen's inequality for the concave function $\varphi$ (`Real.concaveOn_negMulLog`) with equal
weights.

Source: derived here. -/
lemma sum_negMulLog_le_log_card {κ : Type*} (S : Finset κ) (x : κ → ℝ)
    (hx : ∀ k ∈ S, 0 ≤ x k) :
    ∑ k ∈ S, Real.negMulLog (x k) ≤
      Real.negMulLog (∑ k ∈ S, x k) + (∑ k ∈ S, x k) * Real.log S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := S) (w := fun _ => (S.card : ℝ)⁻¹)
    (p := x) (fun _ _ => inv_nonneg.2 hN.le) (by simp [hN.ne'])
    (fun k hk => Set.mem_Ici.2 (hx k hk))
  simp only [smul_eq_mul, ← mul_sum] at hJ
  have h := mul_le_mul_of_nonneg_left hJ hN.le
  rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul, inv_mul_eq_div,
    mul_negMulLog_div hN.le fun h => absurd h hN.ne'] at h
  exact h

/-- Let $S$ be a finite set and let $x_k \ge 0$ be real numbers for $k \in S$. Then
$\varphi(\sum_{k \in S} x_k) \le \sum_{k \in S} \varphi(x_k)$, where $\varphi(t) = -t \log t$ is
`Real.negMulLog`.

Source: derived here. -/
lemma negMulLog_sum_le {κ : Type*} (S : Finset κ) (x : κ → ℝ)
    (hx : ∀ k ∈ S, 0 ≤ x k) :
    Real.negMulLog (∑ k ∈ S, x k) ≤ ∑ k ∈ S, Real.negMulLog (x k) := by
  rw [Real.negMulLog, neg_mul, sum_mul, ← sum_neg_distrib]
  refine sum_le_sum fun k hk => ?_
  rcases eq_or_lt_of_le (hx k hk) with h | h
  · simp [← h]
  · rw [Real.negMulLog, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log h (single_le_sum hx hk)) h.le

section Partitions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Let $\mu$ be a finite measure on a measurable space $\Omega$ and let $(\xi_i)_{i \in I}$, with
$I$ a finite type, be a measurable partition of $\Omega$ modulo $\mu$-null sets
(`IsMeasurablePartition`): measurable sets that are pairwise disjoint up to $\mu$-null sets and
cover $\Omega$ up to a $\mu$-null set. Then $\sum_{i \in I} \mu(\xi_i \cap B) = \mu(B)$ for every
measurable set $B \subseteq \Omega$, the measures being taken as real numbers.

Source: derived here. -/
lemma sum_measure_inter [IsFiniteMeasure μ] {ι : Type*} [Fintype ι] {ξ : ι → Set Ω}
    (hξ : IsMeasurablePartition μ ξ) {B : Set Ω} (hB : MeasurableSet B) :
    ∑ i, (μ (ξ i ∩ B)).toReal = (μ B).toReal := by
  have h1 : μ (B ∩ ⋃ i, ξ i) = μ B := measure_inter_conull hξ.measure_compl_iUnion
  have h2 : μ (⋃ i, ξ i ∩ B) = ∑ i, μ (ξ i ∩ B) := by
    rw [measure_iUnion₀ ?_ ?_, tsum_fintype]
    · exact fun i j hij =>
        (hξ.aedisjoint hij).mono Set.inter_subset_left Set.inter_subset_left
    · exact fun i => ((hξ.measurableSet i).inter hB).nullMeasurableSet
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top μ _), ← h2, ← h1, Set.inter_iUnion]
  simp_rw [Set.inter_comm B]

/-- Let $\mu$ be a measure on a measurable space $\Omega$. If $(\xi_i)_{i \in I}$ and
$(\eta_k)_{k \in K}$ are measurable partitions of $\Omega$ modulo $\mu$-null sets
(`IsMeasurablePartition`), then so is their join
$\xi \vee \eta = (\xi_i \cap \eta_k)_{(i, k) \in I \times K}$. The index types $I$ and $K$ are
arbitrary.

Source: derived here. -/
lemma isMeasurablePartition_join {ι κ : Type*} {ξ : ι → Set Ω} {η : κ → Set Ω}
    (hξ : IsMeasurablePartition μ ξ) (hη : IsMeasurablePartition μ η) :
    IsMeasurablePartition μ (fun p : ι × κ => ξ p.1 ∩ η p.2) where
  measurableSet p := (hξ.measurableSet p.1).inter (hη.measurableSet p.2)
  aedisjoint p q hpq := by
    by_cases h : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h h2)
      exact (hη.aedisjoint h2).mono Set.inter_subset_right Set.inter_subset_right
    · exact (hξ.aedisjoint h).mono Set.inter_subset_left Set.inter_subset_left
  measure_compl_iUnion := by
    refine measure_mono_null (t := (⋃ i, ξ i)ᶜ ∪ (⋃ j, η j)ᶜ) ?_
      (measure_union_null hξ.measure_compl_iUnion hη.measure_compl_iUnion)
    intro x hx
    by_contra h
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_iUnion] at h
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
    exact hx (Set.mem_iUnion.2 ⟨(i, j), hi, hj⟩)

/-- Let $T : \Omega \to \Omega$ preserve a measure $\mu$ on a measurable space $\Omega$ and let
$(\xi_i)_{i \in I}$, with $I$ countable, be a measurable partition of $\Omega$ modulo $\mu$-null
sets (`IsMeasurablePartition`). Then for every $n \in \mathbb{N}$ the refinement
$\xi^n = \xi \vee T^{-1}\xi \vee \dots \vee T^{-(n-1)}\xi$ (`iterateJoin T ξ n`), whose atom for a
word $w = (w_0, \dots, w_{n-1}) \in I^n$ is $\bigcap_{k < n} T^{-k}\xi_{w_k}$, is again a measurable
partition of $\Omega$ modulo $\mu$-null sets. For $n = 0$ it has the single atom $\Omega$.

Source: derived here. -/
lemma isMeasurablePartition_iterateJoin {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {ι : Type*} [Countable ι] {ξ : ι → Set Ω} (hξ : IsMeasurablePartition μ ξ) (n : ℕ) :
    IsMeasurablePartition μ (iterateJoin T ξ n) where
  measurableSet w := measurableSet_iterateJoin hT.measurable hξ.measurableSet n w
  aedisjoint w w' hww' := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hww'
    change μ (_ ∩ _) = 0
    refine measure_mono_null (t := T^[k] ⁻¹' (ξ (w k) ∩ ξ (w' k))) ?_ ?_
    · intro x hx
      simp only [iterateJoin, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage] at hx ⊢
      exact ⟨hx.1 k, hx.2 k⟩
    · rw [(hT.iterate k).measure_preimage
        ((hξ.measurableSet _).inter (hξ.measurableSet _)).nullMeasurableSet]
      exact hξ.aedisjoint hk
  measure_compl_iUnion := by
    refine measure_mono_null (t := ⋃ k : Fin n, T^[k] ⁻¹' (⋃ i, ξ i)ᶜ) ?_
      (measure_iUnion_null fun k => ?_)
    · intro x hx
      by_contra h
      have h' : ∀ k : Fin n, ∃ i, T^[k] x ∈ ξ i := fun k => by
        by_contra hk
        push Not at hk
        exact h (Set.mem_iUnion.2 ⟨k, by simpa using hk⟩)
      choose w hw using h'
      exact hx (Set.mem_iUnion.2 ⟨w, Set.mem_iInter.2 hw⟩)
    · rw [(hT.iterate k).measure_preimage
        (MeasurableSet.iUnion hξ.measurableSet).compl.nullMeasurableSet]
      exact hξ.measure_compl_iUnion

variable [IsProbabilityMeasure μ]

/-- Let $\mu$ be a probability measure on a measurable space $\Omega$ and let $(\xi_i)_{i \in I}$
and $(\eta_k)_{k \in K}$ be families of subsets of $\Omega$ indexed by finite types. If a bijection
$e : I \to K$ satisfies $\mu(\xi_i) = \mu(\eta_{e(i)})$ for every $i \in I$, then
$H_\mu(\xi) = H_\mu(\eta)$, where $H_\mu(\zeta) = -\sum_j \mu(\zeta_j) \log \mu(\zeta_j)$ is the
entropy `partitionEntropy` (with $0 \log 0 = 0$).

Source: derived here. -/
lemma partitionEntropy_congr {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ξ : ι → Set Ω} {η : κ → Set Ω} (e : ι ≃ κ) (h : ∀ i, μ (ξ i) = μ (η (e i))) :
    partitionEntropy μ ξ = partitionEntropy μ η := by
  unfold partitionEntropy
  exact Fintype.sum_equiv e _ _ fun i => by rw [h]

/-- Let $T : \Omega \to \Omega$ preserve a probability measure $\mu$ on a measurable space $\Omega$
and let $(\xi_i)_{i \in I}$, with $I$ a finite type, be measurable sets. Then
$H_\mu(T^{-1}\xi) = H_\mu(\xi)$, where $T^{-1}\xi = (T^{-1}\xi_i)_{i \in I}$ and
$H_\mu(\zeta) = -\sum_j \mu(\zeta_j) \log \mu(\zeta_j)$ is the entropy `partitionEntropy`.

Source: derived here. -/
lemma partitionEntropy_preimage {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {ι : Type*} [Fintype ι] {ξ : ι → Set Ω} (hξ : ∀ i, MeasurableSet (ξ i)) :
    partitionEntropy μ (fun i => T ⁻¹' ξ i) = partitionEntropy μ ξ := by
  unfold partitionEntropy
  simp only [hT.measure_preimage (hξ _).nullMeasurableSet]

/-- Let $\mu$ be a probability measure on a measurable space $\Omega$, let $(A_i)_{i \in I}$ and
$(C_l)_{l \in L}$ be measurable partitions of $\Omega$ modulo $\mu$-null sets
(`IsMeasurablePartition`) and let $(B_k)_{k \in K}$ be measurable sets, with $I$, $K$ and $L$ finite
types. Then $H_\mu(A \vee B \vee C) + H_\mu(B) \le H_\mu(A \vee B) + H_\mu(B \vee C)$, where
$A \vee B \vee C = (A_i \cap B_k \cap C_l)_{(i, k, l)}$, $A \vee B = (A_i \cap B_k)_{(i, k)}$,
$B \vee C = (B_k \cap C_l)_{(k, l)}$ and $H_\mu(\zeta) = -\sum_j \mu(\zeta_j) \log \mu(\zeta_j)$ is
the entropy `partitionEntropy`.

Source: derived here. -/
lemma partitionEntropy_submod {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    {A : ι → Set Ω} {B : κ → Set Ω} {C : ν → Set Ω} (hA : IsMeasurablePartition μ A)
    (hB : ∀ j, MeasurableSet (B j)) (hC : IsMeasurablePartition μ C) :
    partitionEntropy μ (fun p : ι × κ × ν => A p.1 ∩ B p.2.1 ∩ C p.2.2) +
        partitionEntropy μ B ≤
      partitionEntropy μ (fun p : ι × κ => A p.1 ∩ B p.2) +
        partitionEntropy μ (fun p : κ × ν => B p.1 ∩ C p.2) := by
  set p : κ → ι → ν → ℝ := fun j i k => (μ (A i ∩ B j ∩ C k)).toReal with hp
  have hk : ∀ j i, ∑ k, p j i k = (μ (A i ∩ B j)).toReal := fun j i => by
    rw [← sum_measure_inter hC ((hA.measurableSet i).inter (hB j))]
    simp only [p, Set.inter_comm (C _)]
  have hi : ∀ j k, ∑ i, p j i k = (μ (B j ∩ C k)).toReal := fun j k => by
    rw [← sum_measure_inter hA ((hB j).inter (hC.measurableSet k))]
    simp only [p, Set.inter_assoc]
  have hik : ∀ j, ∑ i, (μ (A i ∩ B j)).toReal = (μ (B j)).toReal := fun j =>
    sum_measure_inter hA (hB j)
  have hsum := sum_le_sum fun j (_ : j ∈ univ) =>
    sum_negMulLog_add_le (p j) (fun _ _ => ENNReal.toReal_nonneg)
  simp only [hk, hi, hik, sum_add_distrib, p] at hsum
  unfold partitionEntropy
  simp only [Fintype.sum_prod_type]
  have e1 : ∑ i, ∑ j, ∑ k, Real.negMulLog (μ (A i ∩ B j ∩ C k)).toReal =
      ∑ j, ∑ i, ∑ k, Real.negMulLog (μ (A i ∩ B j ∩ C k)).toReal := Finset.sum_comm
  have e2 : ∑ i, ∑ j, Real.negMulLog (μ (A i ∩ B j)).toReal =
      ∑ j, ∑ i, Real.negMulLog (μ (A i ∩ B j)).toReal := Finset.sum_comm
  rw [e1, e2]
  linarith

/-- Let $\mu$ be a probability measure on a measurable space $\Omega$, let $(\xi_i)_{i \in I}$ be
measurable sets and let $(\eta_k)_{k \in K}$ be a measurable partition of $\Omega$ modulo $\mu$-null
sets (`IsMeasurablePartition`), with $I$ and $K$ finite types. Then
$H_\mu(\xi) \le H_\mu(\xi \vee \eta)$, where $\xi \vee \eta = (\xi_i \cap \eta_k)_{(i, k)}$ and
$H_\mu(\zeta) = -\sum_j \mu(\zeta_j) \log \mu(\zeta_j)$ is the entropy `partitionEntropy`.

Source: derived here. -/
lemma partitionEntropy_le_join {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ξ : ι → Set Ω} {η : κ → Set Ω} (hξ : ∀ i, MeasurableSet (ξ i))
    (hη : IsMeasurablePartition μ η) :
    partitionEntropy μ ξ ≤ partitionEntropy μ (fun p : ι × κ => ξ p.1 ∩ η p.2) := by
  unfold partitionEntropy
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_measure_inter hη (hξ i)]
  simp only [Set.inter_comm (η _)]
  exact negMulLog_sum_le _ _ fun _ _ => ENNReal.toReal_nonneg

end Partitions

section Chain

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
/-- Let $T : \Omega \to \Omega$ be a map, $(\zeta_i)_{i \in I}$ subsets of $\Omega$,
$n \in \mathbb{N}$, $a \in I$ and $w = (w_0, \dots, w_{n-1}) \in I^n$. The atom of $\zeta^{n+1}$
(`iterateJoin T ζ (n + 1)`) for the word $(a, w_0, \dots, w_{n-1})$ is
$\zeta_a \cap T^{-1}\zeta^n_w$, where $\zeta^n_w = \bigcap_{k < n} T^{-k}\zeta_{w_k}$ is the atom of
$\zeta^n$ for $w$.

Source: derived here. -/
lemma iterateJoin_cons (T : Ω → Ω) {ι : Type*} (ζ : ι → Set Ω) (n : ℕ) (a : ι)
    (w : Fin n → ι) :
    iterateJoin T ζ (n + 1) (Fin.cons a w) = ζ a ∩ T ⁻¹' iterateJoin T ζ n w := by
  ext x
  simp [iterateJoin, Fin.forall_fin_succ, Function.iterate_succ_apply]

omit [MeasurableSpace Ω] in
/-- Let $T : \Omega \to \Omega$ be a map, let $(\xi_i)_{i \in I}$ and $(\eta_k)_{k \in K}$ be
subsets of $\Omega$, and let $w = ((i_0, k_0), \dots, (i_{n-1}, k_{n-1}))$ be a word over
$I \times K$. The atom of $(\xi \vee \eta)^n$ for $w$ is the intersection of the atom of $\xi^n$ for
$(i_0, \dots, i_{n-1})$ with the atom of $\eta^n$ for $(k_0, \dots, k_{n-1})$. Here
$\xi \vee \eta = (\xi_i \cap \eta_k)_{(i, k)}$ and the atom of $\zeta^n$ (`iterateJoin T ζ n`) for a
word $v$ is $\bigcap_{j < n} T^{-j}\zeta_{v_j}$.

Source: derived here. -/
lemma iterateJoin_join (T : Ω → Ω) {ι κ : Type*} (ξ : ι → Set Ω) (η : κ → Set Ω)
    (n : ℕ) (w : Fin n → ι × κ) :
    iterateJoin T (fun p : ι × κ => ξ p.1 ∩ η p.2) n w =
      iterateJoin T ξ n (fun k => (w k).1) ∩ iterateJoin T η n (fun k => (w k).2) := by
  ext x
  simp [iterateJoin, forall_and]

variable [IsProbabilityMeasure μ]

/-- Let $\mu$ be a probability measure on a measurable space $\Omega$, $T : \Omega \to \Omega$ a
map, $(\zeta_i)_{i \in I}$ subsets of $\Omega$ with $I$ a finite type, and $n \in \mathbb{N}$. Then
$H_\mu((\zeta_a \cap T^{-1}\zeta^n_w)_{(a, w) \in I \times I^n}) = H_\mu(\zeta^{n+1})$, where
$\zeta^n_w = \bigcap_{k < n} T^{-k}\zeta_{w_k}$ is the atom of $\zeta^n$ (`iterateJoin T ζ n`) for
the word $w$ and $H_\mu(\zeta) = -\sum_j \mu(\zeta_j) \log \mu(\zeta_j)$ is the entropy
`partitionEntropy`.

Source: derived here. -/
lemma partitionEntropy_iterateJoin_succ (T : Ω → Ω) {ι : Type*} [Fintype ι]
    (ζ : ι → Set Ω) (n : ℕ) :
    partitionEntropy μ (fun p : ι × (Fin n → ι) => ζ p.1 ∩ T ⁻¹' iterateJoin T ζ n p.2) =
      partitionEntropy μ (iterateJoin T ζ (n + 1)) :=
  partitionEntropy_congr (Fin.consEquiv fun _ => ι) fun p => by
    rw [Fin.consEquiv_apply, iterateJoin_cons]

/-- Let $T : \Omega \to \Omega$ preserve a probability measure $\mu$ on a measurable space $\Omega$
and let $(\xi_i)_{i \in I}$ and $(\eta_k)_{k \in K}$, with $I$ and $K$ finite types, be measurable
partitions of $\Omega$ modulo $\mu$-null sets (`IsMeasurablePartition`). Then for every
$n \in \mathbb{N}$, $H_\mu(\xi^n) \le H_\mu(\eta^n) + n (H_\mu(\xi \vee \eta) - H_\mu(\eta))$, where
$\zeta^n = \zeta \vee T^{-1}\zeta \vee \dots \vee T^{-(n-1)}\zeta$ is `iterateJoin T ζ n`,
$\xi \vee \eta = (\xi_i \cap \eta_k)_{(i, k)}$ and
$H_\mu(\zeta) = -\sum_j \mu(\zeta_j) \log \mu(\zeta_j)$ is the entropy `partitionEntropy`.

Source: derived here. -/
lemma partitionEntropy_iterateJoin_le {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {ξ : ι → Set Ω} {η : κ → Set Ω}
    (hξ : IsMeasurablePartition μ ξ) (hη : IsMeasurablePartition μ η) (n : ℕ) :
    partitionEntropy μ (iterateJoin T ξ n) ≤ partitionEntropy μ (iterateJoin T η n) +
      n * (partitionEntropy μ (fun p : ι × κ => ξ p.1 ∩ η p.2) - partitionEntropy μ η) := by
  set ζ := fun p : ι × κ => ξ p.1 ∩ η p.2 with hζ_def
  have hζ : IsMeasurablePartition μ ζ := isMeasurablePartition_join hξ hη
  have hX := isMeasurablePartition_iterateJoin hT hξ
  have hE := isMeasurablePartition_iterateJoin hT hη
  have hZ := isMeasurablePartition_iterateJoin hT hζ
  have hZn : ∀ n, partitionEntropy μ (iterateJoin T ζ n) ≤
      partitionEntropy μ (iterateJoin T η n) +
        n * (partitionEntropy μ ζ - partitionEntropy μ η) := by
    intro n
    induction n with
    | zero =>
      simp [partitionEntropy, iterateJoin]
    | succ n ih =>
      have F1 : partitionEntropy μ
          (fun q : ι × κ × (Fin n → ι × κ) =>
            ξ q.1 ∩ η q.2.1 ∩ T ⁻¹' iterateJoin T ζ n q.2.2) =
          partitionEntropy μ (iterateJoin T ζ (n + 1)) := by
        rw [← partitionEntropy_iterateJoin_succ]
        exact partitionEntropy_congr (Equiv.prodAssoc _ _ _).symm fun _ => rfl
      have S1 := partitionEntropy_submod (μ := μ) hξ hη.measurableSet
        ((hZ n).preimage hT)
      have S2 := partitionEntropy_submod (μ := μ) hη
        (fun v => ((hE n).measurableSet v).preimage hT.measurable) ((hX n).preimage hT)
      have Fa : partitionEntropy μ
          (fun p : κ × (Fin n → ι × κ) => η p.1 ∩ T ⁻¹' iterateJoin T ζ n p.2) =
          partitionEntropy μ (fun p : κ × (Fin n → κ) × (Fin n → ι) =>
            η p.1 ∩ T ⁻¹' iterateJoin T η n p.2.1 ∩ T ⁻¹' iterateJoin T ξ n p.2.2) := by
        refine partitionEntropy_congr ((Equiv.refl κ).prodCongr
          ((Equiv.arrowProdEquivProdArrow _ _ _).trans (Equiv.prodComm _ _))) fun ⟨j, w⟩ => ?_
        change μ (η j ∩ T ⁻¹' iterateJoin T ζ n w) = μ (η j ∩
          T ⁻¹' iterateJoin T η n (fun k => (w k).2) ∩ T ⁻¹' iterateJoin T ξ n (fun k => (w k).1))
        rw [hζ_def, iterateJoin_join, Set.preimage_inter, Set.inter_assoc,
          Set.inter_comm (T ⁻¹' iterateJoin T ξ n _)]
      have Fb := partitionEntropy_preimage hT (hE n).measurableSet
      have Fc := partitionEntropy_iterateJoin_succ (μ := μ) T η n
      have Fd : partitionEntropy μ (fun p : (Fin n → κ) × (Fin n → ι) =>
            T ⁻¹' iterateJoin T η n p.1 ∩ T ⁻¹' iterateJoin T ξ n p.2) =
          partitionEntropy μ (iterateJoin T ζ n) := by
        refine partitionEntropy_congr
          ((Equiv.prodComm _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun p => ?_
        rw [← Set.preimage_inter, hT.measure_preimage
          (((hE n).measurableSet _).inter ((hX n).measurableSet _)).nullMeasurableSet,
          iterateJoin_join, Set.inter_comm]
        rfl
      rw [F1] at S1
      rw [Fb, Fc, Fd] at S2
      rw [Fa] at S1
      push_cast
      linarith
  calc partitionEntropy μ (iterateJoin T ξ n)
      ≤ partitionEntropy μ (fun p : (Fin n → ι) × (Fin n → κ) =>
          iterateJoin T ξ n p.1 ∩ iterateJoin T η n p.2) :=
        partitionEntropy_le_join (hX n).measurableSet (hE n)
    _ = partitionEntropy μ (iterateJoin T ζ n) :=
        partitionEntropy_congr (Equiv.arrowProdEquivProdArrow _ _ _).symm fun p => by
          rw [iterateJoin_join]
          rfl
    _ ≤ _ := hZn n

end Chain

section Fano

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For real numbers $0 \le q \le c$, $\varphi(q) + q \log c \le c - q$, where
$\varphi(t) = -t \log t$ is `Real.negMulLog`. For $c > 0$ this is `Real.negMulLog_le_one_sub_self`,
which says $\varphi(t) \le 1 - t$ for $t \ge 0$, at $t = q / c$, multiplied by $c$ and rewritten
with `mul_negMulLog_div`.

Source: derived here. -/
lemma negMulLog_add_mul_log_le {q c : ℝ} (hq : 0 ≤ q) (hqc : q ≤ c) :
    Real.negMulLog q + q * Real.log c ≤ c - q := by
  rcases eq_or_lt_of_le (hq.trans hqc) with hc | hc
  · subst hc
    have h0 : q = 0 := le_antisymm hqc hq
    simp [h0]
  · rw [← mul_negMulLog_div hc.le fun h => absurd h hc.ne']
    calc c * Real.negMulLog (q / c) ≤ c * (1 - q / c) :=
          mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self (div_nonneg hq hc.le)) hc.le
      _ = c - q := by field_simp

/-- **A Fano-type bound.** Let $\mu$ be a probability measure on a measurable space $\Omega$, let
$(\xi_i)_{i \in I}$ and $(\eta_k)_{k \in K}$, with $I$ and $K$ finite types, be measurable
partitions of $\Omega$ modulo $\mu$-null sets (`IsMeasurablePartition`), and let $g : I \to K$ be
injective. With $\delta = \sum_{i \in I} \mu(\xi_i \setminus \eta_{g(i)})$,
$H_\mu(\xi \vee \eta) - H_\mu(\eta) \le \delta - \delta \log \delta + \delta \log(|I| \, |K|)$,
where $\xi \vee \eta = (\xi_i \cap \eta_k)_{(i, k)}$,
$H_\mu(\zeta) = -\sum_j \mu(\zeta_j) \log \mu(\zeta_j)$ is the entropy `partitionEntropy` and
$0 \log 0 = 0$.

Source: derived here. -/
lemma partitionEntropy_join_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ξ : ι → Set Ω} {η : κ → Set Ω} (hξ : IsMeasurablePartition μ ξ)
    (hη : IsMeasurablePartition μ η) {g : ι → κ} (hg : Function.Injective g) :
    partitionEntropy μ (fun p : ι × κ => ξ p.1 ∩ η p.2) - partitionEntropy μ η ≤
      (∑ i, (μ (ξ i \ η (g i))).toReal) + Real.negMulLog (∑ i, (μ (ξ i \ η (g i))).toReal) +
        (∑ i, (μ (ξ i \ η (g i))).toReal) * Real.log (Fintype.card (ι × κ)) := by
  classical
  set q : ι × κ → ℝ := fun p => (μ (ξ p.1 ∩ η p.2)).toReal with hq_def
  set c : κ → ℝ := fun j => (μ (η j)).toReal with hc_def
  set δ := ∑ i, (μ (ξ i \ η (g i))).toReal with hδ_def
  have hq0 : ∀ p, 0 ≤ q p := fun p => ENNReal.toReal_nonneg
  have hcol : ∀ j, ∑ i, q (i, j) = c j := fun j => sum_measure_inter hξ (hη.measurableSet j)
  have hrow : ∀ i, ∑ j, q (i, j) = (μ (ξ i)).toReal := fun i => by
    rw [← sum_measure_inter hη (hξ.measurableSet i)]
    simp only [q, Set.inter_comm (η _)]
  have hdiag : ∀ i, (μ (ξ i)).toReal = q (i, g i) + (μ (ξ i \ η (g i))).toReal := fun i => by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_inter_add_sdiff _ (hη.measurableSet (g i))]
  have htot : ∑ i, (μ (ξ i)).toReal = 1 := by
    have := sum_measure_inter hξ (μ := μ) MeasurableSet.univ
    simpa using this
  have hctot : ∑ j, c j = 1 := by
    have := sum_measure_inter hη (μ := μ) MeasurableSet.univ
    simpa using this
  have hqc : ∀ p, q p ≤ c p.2 := fun p =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)
  have hc1 : ∀ j, c j ≤ 1 := fun j => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := η j))
  set ψ : ι × κ → ℝ := fun p => Real.negMulLog (q p) + q p * Real.log (c p.2) with hψ_def
  have hsplit : partitionEntropy μ (fun p : ι × κ => ξ p.1 ∩ η p.2) -
      partitionEntropy μ η = ∑ p, ψ p := by
    have h1 : ∑ p, q p * Real.log (c p.2) = - ∑ j, Real.negMulLog (c j) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [← sum_mul, hcol, Real.negMulLog, neg_mul, sum_neg_distrib, neg_neg]
    simp only [partitionEntropy, ψ, sum_add_distrib, h1]
    ring
  set D := (univ : Finset (ι × κ)).filter fun p => p.2 = g p.1 with hD
  set O := (univ : Finset (ι × κ)).filter fun p => ¬ p.2 = g p.1 with hO
  have hsumD : ∀ f : ι × κ → ℝ, ∑ p ∈ D, f p = ∑ i, f (i, g i) := fun f => by
    rw [hD, sum_filter, Fintype.sum_prod_type]
    simp
  have hqO : ∑ p ∈ O, q p = δ := by
    have h := sum_filter_add_sum_filter_not (univ : Finset (ι × κ)) (fun p => p.2 = g p.1) q
    rw [← hD, ← hO, hsumD, Fintype.sum_prod_type] at h
    simp only [hrow, htot] at h
    have h2 : ∑ i, (μ (ξ i)).toReal = ∑ i, q (i, g i) + δ := by
      rw [hδ_def, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => hdiag i
    linarith
  have hDle : ∑ p ∈ D, ψ p ≤ δ := by
    rw [hsumD]
    have h1 : ∑ i, ψ (i, g i) ≤ ∑ i, (c (g i) - q (i, g i)) :=
      sum_le_sum fun i _ => negMulLog_add_mul_log_le (hq0 _) (hqc _)
    have h2 : ∑ i, c (g i) ≤ ∑ j, c j := by
      rw [← sum_image (f := c) (s := univ) (g := g) fun i _ j _ h => hg h]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => ENNReal.toReal_nonneg
    have h3 : ∑ i, (μ (ξ i)).toReal = ∑ i, q (i, g i) + δ := by
      rw [hδ_def, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => hdiag i
    rw [sum_sub_distrib] at h1
    linarith
  have hOle : ∑ p ∈ O, ψ p ≤ Real.negMulLog δ + δ * Real.log (Fintype.card (ι × κ)) := by
    have h1 : ∑ p ∈ O, ψ p ≤ ∑ p ∈ O, Real.negMulLog (q p) := sum_le_sum fun p _ => by
      have : q p * Real.log (c p.2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hq0 p) (Real.log_nonpos ENNReal.toReal_nonneg (hc1 _))
      simp only [ψ]
      linarith
    have h2 := sum_negMulLog_le_log_card O q fun p _ => hq0 p
    rw [hqO] at h2
    have h3 : δ * Real.log O.card ≤ δ * Real.log (Fintype.card (ι × κ)) := by
      rcases O.eq_empty_or_nonempty with hOe | hOne
      · rw [← hqO, hOe]
        simp
      · refine mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hOne.card_pos)
          (by exact_mod_cast card_le_univ O)) ?_
        rw [← hqO]
        exact sum_nonneg fun p _ => hq0 p
    linarith
  rw [hsplit, ← sum_filter_add_sum_filter_not univ (fun p : ι × κ => p.2 = g p.1), ← hD, ← hO]
  linarith

lemma exists_bool_partition_approx {r : ℕ} {ξ : Fin r → Set Ω}
    (hξ : IsMeasurablePartition μ ξ) (P : Set Ω → Prop)
    (happrox : ∀ {s : Set Ω}, MeasurableSet s → ∀ {δ : ℝ≥0∞}, 0 < δ →
      ∃ B, MeasurableSet B ∧ P B ∧ μ (symmDiff B s) < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Fin r → Set Ω, (∀ i, P (B i)) ∧
      let η : (Fin r → Bool) → Set Ω := fun s => ⋂ i, if s i then B i else (B i)ᶜ
      IsMeasurablePartition μ η ∧ (∀ x, ∃ s, x ∈ η s) ∧
        (Pairwise fun s s' => Disjoint (η s) (η s')) ∧
        partitionEntropy μ (fun p : Fin r × (Fin r → Bool) => ξ p.1 ∩ η p.2) -
          partitionEntropy μ η < ε := by
  classical
  set N : ℝ := (Fintype.card (Fin r × (Fin r → Bool)) : ℝ)
  set f : ℝ → ℝ := fun δ => δ + Real.negMulLog δ + δ * Real.log N with hf_def
  have hf : Continuous f := by
    have := Real.continuous_negMulLog
    fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  obtain ⟨δ₀, hδ₀, hδ₀f⟩ := Metric.continuous_iff.1 hf 0 ε hε
  set ε' := δ₀ / (r * r + 1) with hε'_def
  have hε' : 0 < ε' := by positivity
  choose B hB hBP hBε using fun i => happrox (hξ.measurableSet i) (ENNReal.ofReal_pos.2 hε')
  refine ⟨B, hBP, ?_⟩
  intro η
  have hηm : ∀ s, MeasurableSet (η s) := fun s => MeasurableSet.iInter fun i => by
    split_ifs
    · exact hB i
    · exact (hB i).compl
  have hdisj : Pairwise fun s s' => Disjoint (η s) (η s') := fun s s' hss' => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hss'
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 := Set.mem_iInter.1 hx i
    have h2 := Set.mem_iInter.1 hx' i
    cases hs : s i <;> cases hs' : s' i <;> simp_all
  have hcover : ∀ x, x ∈ η (fun i => decide (x ∈ B i)) := fun x =>
    Set.mem_iInter.2 fun i => by by_cases h : x ∈ B i <;> simp [h]
  have hη : IsMeasurablePartition μ η :=
    { measurableSet := hηm
      aedisjoint := fun s s' h => (hdisj h).aedisjoint
      measure_compl_iUnion := by
        rw [show (⋃ s, η s)ᶜ = ∅ from Set.compl_empty_iff.2
          (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨_, hcover x⟩)]
        exact measure_empty }
  set g : Fin r → (Fin r → Bool) := fun i j => decide (j = i) with hg_def
  have hg : Function.Injective g := fun i i' h => by
    have := congrFun h i
    simpa [g] using this
  have hsub : ∀ i, ξ i \ η (g i) ⊆
      (⋃ j, symmDiff (B j) (ξ j)) ∪ ⋃ j, ⋃ (_ : j ≠ i), ξ i ∩ ξ j := by
    intro i x ⟨hxi, hxη⟩
    obtain ⟨j, hj⟩ : ∃ j, x ∉ (if g i j then B j else (B j)ᶜ) := by
      by_contra h
      push Not at h
      exact hxη (Set.mem_iInter.2 h)
    by_cases hji : j = i
    · subst hji
      simp only [g, decide_true, ite_true] at hj
      exact Or.inl (Set.mem_iUnion.2 ⟨j, Or.inr ⟨hxi, hj⟩⟩)
    · simp only [g, hji, decide_false, Bool.false_eq_true, ite_false, Set.mem_compl_iff,
        not_not] at hj
      by_cases hxj : x ∈ ξ j
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, hji, hxi, hxj⟩)
      · exact Or.inl (Set.mem_iUnion.2 ⟨j, Or.inl ⟨hj, hxj⟩⟩)
  have hδi : ∀ i, (μ (ξ i \ η (g i))).toReal ≤ r * ε' := by
    intro i
    have hnull : μ (⋃ j, ⋃ (_ : j ≠ i), ξ i ∩ ξ j) = 0 :=
      measure_iUnion_null fun j => measure_iUnion_null fun hj => hξ.aedisjoint (Ne.symm hj)
    have h1 : μ (ξ i \ η (g i)) ≤ ∑ j, μ (symmDiff (B j) (ξ j)) :=
      (measure_mono (hsub i)).trans ((measure_union_le _ _).trans
        (by rw [hnull, add_zero]; exact measure_iUnion_fintype_le _ _))
    have h2 : ∑ j, μ (symmDiff (B j) (ξ j)) ≤ ENNReal.ofReal (r * ε') := by
      calc ∑ j, μ (symmDiff (B j) (ξ j)) ≤ ∑ _j : Fin r, ENNReal.ofReal ε' :=
            sum_le_sum fun j _ => (hBε j).le
        _ = ENNReal.ofReal (r * ε') := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans h2)
  set δ := ∑ i, (μ (ξ i \ η (g i))).toReal with hδ_def
  have hδ0 : 0 ≤ δ := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hδle : δ ≤ r * (r * ε') := by
    calc δ ≤ ∑ _i : Fin r, (r * ε' : ℝ) := sum_le_sum fun i _ => hδi i
      _ = r * (r * ε') := by simp
  have hδlt : δ < δ₀ := by
    have h1 : (r : ℝ) * (r * ε') = (r * r) / (r * r + 1) * δ₀ := by
      rw [hε'_def]
      field_simp
    have h2 : (r * r : ℝ) / (r * r + 1) < 1 := (div_lt_one (by positivity)).2 (lt_add_one _)
    have h3 : (r * r : ℝ) / (r * r + 1) * δ₀ < δ₀ := mul_lt_of_lt_one_left hδ₀ h2
    linarith
  have hfδ : f δ < ε := by
    have := hδ₀f δ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ0]; exact hδlt)
    rw [hf0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  exact ⟨hη, fun x => ⟨_, hcover x⟩, hdisj, (partitionEntropy_join_sub_le hξ hη hg).trans_lt hfδ⟩

end Fano

section Circle

local notation "𝕋" => AddCircle (1 : ℝ)

/-- A set `B` of the circle is determined by the finite set of cut points `Θ` if membership of
`x ∈ (0, 1]` in `B` depends only on which points of `Θ` lie below `x`. -/
private def CutDet (Θ : Finset ℝ) (B : Set 𝕋) : Prop :=
  ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, (∀ t ∈ Θ, t < x ↔ t < y) →
    (x : 𝕋) ∈ B → (y : 𝕋) ∈ B

private lemma CutDet.mono {Θ Θ' : Finset ℝ} {B : Set 𝕋} (h : CutDet Θ B) (hΘ : Θ ⊆ Θ') :
    CutDet Θ' B := fun x hx y hy hxy => h x hx y hy fun t ht => hxy t (hΘ ht)

private lemma CutDet.compl {Θ : Finset ℝ} {B : Set 𝕋} (h : CutDet Θ B) : CutDet Θ Bᶜ :=
  fun x hx y hy hxy hxB hyB => hxB (h y hy x hx (fun t ht => (hxy t ht).symm) hyB)

private lemma CutDet.inter {Θ : Finset ℝ} {B C : Set 𝕋} (hB : CutDet Θ B) (hC : CutDet Θ C) :
    CutDet Θ (B ∩ C) :=
  fun x hx y hy hxy h => ⟨hB x hx y hy hxy h.1, hC x hx y hy hxy h.2⟩

private lemma CutDet.union {Θ : Finset ℝ} {B C : Set 𝕋} (hB : CutDet Θ B) (hC : CutDet Θ C) :
    CutDet Θ (B ∪ C) :=
  fun x hx y hy hxy h => h.elim (fun h => Or.inl (hB x hx y hy hxy h))
    (fun h => Or.inr (hC x hx y hy hxy h))

private lemma CutDet.iInter {Θ : Finset ℝ} {ι : Sort*} {B : ι → Set 𝕋}
    (hB : ∀ i, CutDet Θ (B i)) : CutDet Θ (⋂ i, B i) :=
  fun x hx y hy hxy h => Set.mem_iInter.2 fun i => hB i x hx y hy hxy (Set.mem_iInter.1 h i)

private lemma cutDet_empty : CutDet ∅ (∅ : Set 𝕋) := fun _ _ _ _ _ h => h

private lemma cutDet_univ : CutDet ∅ (Set.univ : Set 𝕋) := fun _ _ _ _ _ _ => trivial

/-- The cut points of the preimage of a set under the rotation by `β`. -/
private noncomputable def rotCuts (β : ℝ) (Θ : Finset ℝ) : Finset ℝ :=
  insert (1 - Int.fract β) (Θ.image (· - Int.fract β) ∪ Θ.image (· + (1 - Int.fract β)))

private lemma card_rotCuts_le (β : ℝ) (Θ : Finset ℝ) :
    (rotCuts β Θ).card ≤ 2 * Θ.card + 1 := by
  unfold rotCuts
  refine (card_insert_le _ _).trans ?_
  have := card_union_le (Θ.image (· - Int.fract β)) (Θ.image (· + (1 - Int.fract β)))
  have h1 := card_image_le (s := Θ) (f := (· - Int.fract β))
  have h2 := card_image_le (s := Θ) (f := (· + (1 - Int.fract β)))
  omega

private lemma coe_add_eq_coe_add_fract (x β : ℝ) :
    ((x + β : ℝ) : 𝕋) = ((x + Int.fract β : ℝ) : 𝕋) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-⌊β⌋, ?_⟩
  simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
  rw [Int.fract]
  ring

private lemma coe_sub_one (x : ℝ) : ((x - 1 : ℝ) : 𝕋) = (x : 𝕋) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨1, by simp⟩

private lemma CutDet.preimage_add {Θ : Finset ℝ} {B : Set 𝕋} (h : CutDet Θ B) (β : ℝ) :
    CutDet (rotCuts β Θ) ((· + (β : 𝕋)) ⁻¹' B) := by
  intro x hx y hy hxy hxB
  set c := Int.fract β with hc
  have hc0 : 0 ≤ c := Int.fract_nonneg β
  have hc1 : c < 1 := Int.fract_lt_one β
  rw [Set.mem_preimage, ← AddCircle.coe_add, coe_add_eq_coe_add_fract] at hxB ⊢
  have hcut := hxy (1 - c) (mem_insert_self _ _)
  have hsub : ∀ t ∈ Θ, t - c < x ↔ t - c < y := fun t ht =>
    hxy _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ ht)))
  have hadd : ∀ t ∈ Θ, t + (1 - c) < x ↔ t + (1 - c) < y := fun t ht =>
    hxy _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem (· + (1 - c)) ht)))
  by_cases hx1 : 1 - c < x
  · have hy1 : 1 - c < y := hcut.1 hx1
    rw [← coe_sub_one] at hxB ⊢
    refine h (x + c - 1) ⟨by linarith, by linarith [hx.2]⟩ (y + c - 1)
      ⟨by linarith, by linarith [hy.2]⟩ (fun t ht => ?_) hxB
    have := hadd t ht
    constructor <;> intro h' <;> [linarith [this.1 (by linarith)];
      linarith [this.2 (by linarith)]]
  · have hy1 : ¬ 1 - c < y := fun h' => hx1 (hcut.2 h')
    refine h (x + c) ⟨by linarith [hx.1], by linarith⟩ (y + c) ⟨by linarith [hy.1], by linarith⟩
      (fun t ht => ?_) hxB
    have := hsub t ht
    constructor <;> intro h' <;> [linarith [this.1 (by linarith)];
      linarith [this.2 (by linarith)]]

private lemma exists_rep (z : 𝕋) : ∃ x ∈ Set.Ioc (0 : ℝ) 1, (x : 𝕋) = z := by
  refine ⟨AddCircle.equivIoc 1 0 z, ?_, AddCircle.coe_equivIoc⟩
  simpa using (AddCircle.equivIoc 1 0 z).2

private lemma card_le_of_nonempty {W : Type*} {F : W → Set 𝕋}
    (hdisj : Pairwise fun w w' => Disjoint (F w) (F w')) {Θ : Finset ℝ}
    (hF : ∀ w, CutDet Θ (F w)) (S : Finset W) (hS : ∀ w ∈ S, (F w).Nonempty) :
    S.card ≤ Θ.card + 1 := by
  have key : ∀ x y : ℝ, (Θ.filter (· < x)).card = (Θ.filter (· < y)).card →
      ∀ t ∈ Θ, t < x ↔ t < y := by
    intro x y hxy
    wlog h : x ≤ y generalizing x y
    · exact fun t ht => (this y x hxy.symm (le_of_not_ge h) t ht).symm
    have hsub : Θ.filter (· < x) ⊆ Θ.filter (· < y) := fun t ht => by
      simp only [mem_filter] at ht ⊢
      exact ⟨ht.1, ht.2.trans_le h⟩
    have heq := eq_of_subset_of_card_le hsub hxy.ge
    intro t ht
    have := congrArg (t ∈ ·) heq
    simpa [ht] using this
  have hrep : ∀ w, ∃ x ∈ Set.Ioc (0 : ℝ) 1, (F w).Nonempty → (x : 𝕋) ∈ F w := by
    intro w
    by_cases hw : (F w).Nonempty
    · obtain ⟨z, hz⟩ := hw
      obtain ⟨x, hx, rfl⟩ := exists_rep z
      exact ⟨x, hx, fun _ => hz⟩
    · exact ⟨1, ⟨one_pos, le_rfl⟩, fun h => absurd h hw⟩
  choose x hx hxF using hrep
  calc S.card
      ≤ (range (Θ.card + 1)).card := by
        refine card_le_card_of_injOn (fun w => (Θ.filter (· < x w)).card) (fun w _ => ?_) ?_
        · simpa using Nat.lt_succ_of_le (card_filter_le _ _)
        · intro w hw w' hw' hww'
          by_contra hne
          have h1 := hF w (x w) (hx w) (x w') (hx w') (key _ _ hww') (hxF w (hS w hw))
          exact Set.disjoint_left.1 (hdisj hne) h1 (hxF w' (hS w' hw'))
    _ = Θ.card + 1 := card_range _

private lemma generateFrom_cutDet :
    (inferInstance : MeasurableSpace 𝕋) =
      MeasurableSpace.generateFrom {B | MeasurableSet B ∧ ∃ Θ, CutDet Θ B} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun B hB => hB.1)
  set e := AddCircle.measurableEquivIoc 1 0
  set f : 𝕋 → ℝ := fun z => (e z : ℝ)
  have hfm : Measurable f := measurable_subtype_coe.comp e.measurable
  have hfinj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hf_coe : ∀ x ∈ Set.Ioc (0 : ℝ) 1, f x = x := fun x hx =>
    AddCircle.equivIoc_coe_of_mem (by simpa using hx)
  have hf : Measurable[MeasurableSpace.generateFrom
      {B | MeasurableSet B ∧ ∃ Θ, CutDet Θ B}] f := by
    refine measurable_of_Iic fun a => MeasurableSpace.measurableSet_generateFrom
      ⟨hfm measurableSet_Iic, {a}, ?_⟩
    intro x hx y hy hxy hxB
    simp only [Set.mem_preimage, Set.mem_Iic, hf_coe x hx, hf_coe y hy] at hxB ⊢
    have := hxy a (mem_singleton_self a)
    by_contra h
    push Not at h
    exact absurd (this.2 h) (not_lt.2 hxB)
  intro A hA
  have hS : MeasurableSet (f '' A) := by
    have : f '' A = Subtype.val '' (e '' A) := by rw [Set.image_image]
    rw [this]
    exact measurableSet_Ioc.subtype_image (e.measurableSet_image.2 hA)
  have := hf hS
  rwa [Set.preimage_image_eq A hfinj] at this

private lemma exists_cutDet_approx {A : Set 𝕋} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B, MeasurableSet B ∧ (∃ Θ, CutDet Θ B) ∧
      (AddCircle.haarAddCircle : Measure 𝕋) (symmDiff B A) < ε := by
  have hC : IsSetRing {B : Set 𝕋 | MeasurableSet B ∧ ∃ Θ, CutDet Θ B} :=
    { empty_mem := ⟨MeasurableSet.empty, ∅, cutDet_empty⟩
      union_mem := fun s t ⟨hs, Θ, h⟩ ⟨ht, Θ', h'⟩ => ⟨hs.union ht, Θ ∪ Θ',
        (h.mono subset_union_left).union (h'.mono subset_union_right)⟩
      sdiff_mem := fun s t ⟨hs, Θ, h⟩ ⟨ht, Θ', h'⟩ => ⟨hs.diff ht, Θ ∪ Θ',
        (h.mono subset_union_left).inter (h'.mono subset_union_right).compl⟩ }
  obtain ⟨B, ⟨hB, hΘ⟩, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := (AddCircle.haarAddCircle : Measure 𝕋)) hC
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.2 ⟨MeasurableSet.univ, ∅, cutDet_univ⟩, by simp⟩
    generateFrom_cutDet hA hε
  exact ⟨B, hB, hΘ, hlt⟩

end Circle

private lemma partitionEntropy_le_log_card {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Type*} [Fintype W] {F : W → Set Ω}
    (hF : IsMeasurablePartition μ F) (S : Finset W) (hS : ∀ w, μ (F w) ≠ 0 → w ∈ S) :
    partitionEntropy μ F ≤ Real.log S.card := by
  have hz : ∀ w ∈ univ, w ∉ S → (μ (F w)).toReal = 0 := fun w _ hw => by
    have : μ (F w) = 0 := by
      by_contra h
      exact hw (hS w h)
    simp [this]
  have h1 : ∑ w ∈ S, (μ (F w)).toReal = 1 := by
    rw [sum_subset (subset_univ S) hz]
    simpa using sum_measure_inter hF (μ := μ) MeasurableSet.univ
  unfold partitionEntropy
  rw [← sum_subset (subset_univ S) fun w _ hw => by rw [hz w (mem_univ _) hw,
    Real.negMulLog_zero]]
  have := sum_negMulLog_le_log_card S (fun w => (μ (F w)).toReal)
    fun _ _ => ENNReal.toReal_nonneg
  rwa [h1, Real.negMulLog_one, one_mul, zero_add] at this

section Rotation

local notation "𝕋" => AddCircle (1 : ℝ)

/-- The refinements of a partition into sets with finitely many cut points under a rotation have
entropy growing at most logarithmically. -/
private lemma partitionEntropy_iterateJoin_rotation_le {K : Type*} [Fintype K]
    {η : K → Set 𝕋} (hη : IsMeasurablePartition AddCircle.haarAddCircle η)
    (hdisj : Pairwise fun j j' => Disjoint (η j) (η j')) {Θ : Finset ℝ}
    (hΘ : ∀ j, CutDet Θ (η j)) (α : ℝ) (n : ℕ) :
    partitionEntropy AddCircle.haarAddCircle (iterateJoin (fun x => x + (α : 𝕋)) η n) ≤
      Real.log ((2 * Θ.card + 1) * n + 1) := by
  classical
  have hT : MeasurePreserving (fun x => x + (α : 𝕋)) AddCircle.haarAddCircle
      AddCircle.haarAddCircle := measurePreserving_add_right _ _
  set Θn := (range n).biUnion fun k => rotCuts (k * α) Θ with hΘn
  have hiter : ∀ k : ℕ, (fun x => x + (α : 𝕋))^[k] = fun x => x + ((k * α : ℝ) : 𝕋) :=
    fun k => by
      rw [add_right_iterate, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  have hcut : ∀ w, CutDet Θn (iterateJoin (fun x => x + (α : 𝕋)) η n w) := fun w => by
    refine CutDet.iInter fun k => ?_
    rw [hiter]
    exact ((hΘ _).preimage_add _).mono
      (subset_biUnion_of_mem (fun k : ℕ => rotCuts (k * α) Θ) (mem_range.2 k.2))
  have hdisjn : Pairwise fun w w' => Disjoint (iterateJoin (fun x => x + (α : 𝕋)) η n w)
      (iterateJoin (fun x => x + (α : 𝕋)) η n w') := fun w w' hww' => by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hww'
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    simp only [iterateJoin, Set.mem_iInter, Set.mem_preimage] at hx hx'
    exact Set.disjoint_left.1 (hdisj hk) (hx k) (hx' k)
  set S := univ.filter fun w => (AddCircle.haarAddCircle : Measure 𝕋)
    (iterateJoin (fun x => x + (α : 𝕋)) η n w) ≠ 0
  have hS := card_le_of_nonempty hdisjn hcut S fun w hw =>
    nonempty_of_measure_ne_zero (mem_filter.1 hw).2
  have hΘn : Θn.card ≤ n * (2 * Θ.card + 1) := by
    refine (card_biUnion_le).trans ?_
    simpa using sum_le_card_nsmul (range n) (fun k => (rotCuts (k * α) Θ).card) _
      fun k _ => card_rotCuts_le _ _
  have hle : (S.card : ℝ) ≤ (2 * Θ.card + 1) * n + 1 := by
    have : S.card ≤ (2 * Θ.card + 1) * n + 1 := by
      have := hS.trans (Nat.add_le_add_right hΘn 1)
      linarith
    exact_mod_cast this
  refine (partitionEntropy_le_log_card (isMeasurablePartition_iterateJoin hT hη n) S
    fun w hw => mem_filter.2 ⟨mem_univ _, hw⟩).trans ?_
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have : (0 : ℝ) ≤ (2 * Θ.card + 1) * n := by positivity
    exact Real.log_nonneg (by linarith)
  · exact Real.log_le_log (by exact_mod_cast hpos) hle

end Rotation

private lemma entropyRel_le_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} {ι : Type*} [Fintype ι] {ξ : ι → Set Ω} {C c : ℝ}
    (hC : 0 < C)
    (h : ∀ n : ℕ, partitionEntropy μ (iterateJoin T ξ n) ≤ Real.log (C * n + 1) + n * c) :
    entropyRel μ T ξ ≤ ENNReal.ofReal c := by
  have hlim : Tendsto (fun n : ℕ => Real.log (C * n + 1) / n + c) atTop (𝓝 c) := by
    have h1 : Tendsto (fun n : ℕ => (C * n + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop hC)
    have h2 := (Real.tendsto_pow_log_div_mul_add_atTop (1 / C) (-1 / C) 1
      (by positivity)).comp h1
    have h3 : Tendsto (fun n : ℕ => Real.log (C * n + 1) / n) atTop (𝓝 0) := by
      refine h2.congr' (Eventually.of_forall fun n => ?_)
      simp only [Function.comp_apply, pow_one]
      congr 1
      field_simp
      ring
    simpa using h3.add_const c
  unfold entropyRel
  calc limsup (fun n : ℕ => ENNReal.ofReal (partitionEntropy μ (iterateJoin T ξ n) / n)) atTop
      ≤ limsup (fun n : ℕ => ENNReal.ofReal (Real.log (C * n + 1) / n + c)) atTop := by
        refine limsup_le_limsup ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        refine ENNReal.ofReal_le_ofReal ?_
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']
        linarith [h n, mul_comm (n : ℝ) c]
    _ = ENNReal.ofReal c := (ENNReal.tendsto_ofReal hlim).limsup_eq

section Approximation

local notation "𝕋" => AddCircle (1 : ℝ)

/-- Every finite measurable partition of the circle is approximated, in conditional entropy, by
a partition into sets with finitely many cut points. -/
private lemma exists_cutDet_partition {r : ℕ} {ξ : Fin r → Set 𝕋}
    (hξ : IsMeasurablePartition (AddCircle.haarAddCircle : Measure 𝕋) ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Θ : Finset ℝ) (η : (Fin r → Bool) → Set 𝕋),
      IsMeasurablePartition AddCircle.haarAddCircle η ∧
      (Pairwise fun s s' => Disjoint (η s) (η s')) ∧ (∀ s, CutDet Θ (η s)) ∧
      partitionEntropy AddCircle.haarAddCircle
          (fun p : Fin r × (Fin r → Bool) => ξ p.1 ∩ η p.2) -
        partitionEntropy AddCircle.haarAddCircle η < ε := by
  obtain ⟨B, hBΘ, hη, -, hdisj, hlt⟩ :=
    exists_bool_partition_approx hξ (fun B => ∃ Θ, CutDet Θ B) exists_cutDet_approx hε
  choose Θs hΘs using hBΘ
  refine ⟨univ.biUnion Θs, _, hη, hdisj, fun s => CutDet.iInter fun i => ?_, hlt⟩
  have h := (hΘs i).mono (subset_biUnion_of_mem Θs (mem_univ i))
  split_ifs
  · exact h
  · exact h.compl

end Approximation

/-- **Circle rotations have entropy zero.** For every real `α`, the rotation `x ↦ x + α` of the
circle `ℝ / ℤ` has Kolmogorov–Sinai entropy `0` with respect to the Haar probability measure
`AddCircle.haarAddCircle`, which on `ℝ / ℤ` is the Lebesgue measure `volume` (O. Sarig,
*Lecture Notes on Ergodic Theory*, Proposition 4.7, for irrational `α`; the irrationality
hypothesis is dropped here because the proof does not use it). -/
public theorem ksEntropy_addCircle_rotation_eq_zero {α : ℝ} :
    ksEntropy (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))
      (fun x => x + (α : AddCircle (1 : ℝ))) = 0 := by
  have hT : MeasurePreserving (fun x => x + (α : AddCircle (1 : ℝ))) AddCircle.haarAddCircle
      AddCircle.haarAddCircle := measurePreserving_add_right _ _
  refine le_antisymm (iSup_le fun r => iSup_le fun ξ => iSup_le fun hξ => ?_) bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨Θ, η, hη, hdisj, hcut, hlt⟩ :=
    exists_cutDet_partition hξ (ε := ε) (by exact_mod_cast hε)
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  refine entropyRel_le_ofReal (C := 2 * Θ.card + 1) (by positivity) fun n => ?_
  have h1 := partitionEntropy_iterateJoin_le hT hξ hη n
  have h2 := partitionEntropy_iterateJoin_rotation_le hη hdisj hcut α n
  have h3 := mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg (α := ℝ) n)
  linarith

end MathlibExt.Dynamics.KolmogorovSinaiWanted
