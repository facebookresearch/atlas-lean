/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexWeightLcm

/-!
# Higher reflexive stabilizations of weighted projective simplices
-/

namespace MetaMathlibExt

/-- **Higher reflexive stabilizations.** For a list of natural-number weights
$q = (q_1, \dots, q_n)$ and a natural number $m$, the $m$th reflexive stabilization of $q$ is the
list $\mathrm{rs}(q, m) = (1^k, q_1, \dots, q_n)$ obtained by prepending $k$ entries equal to $1$,
where $k = \mathrm{rsn}(q) + (m - 1) \operatorname{lcm}(q)$. Here $\mathrm{rsn}(q)$ is the
reflexive stabilization number of $q$, $\operatorname{lcm}(q)$ is the least common multiple of
the weights (equal to $1$ for the empty list), and the subtraction $m - 1$ is truncated at $0$,
so $\mathrm{rs}(q, 0) = \mathrm{rs}(q, 1)$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 10. -/
@[expose] public noncomputable def reflexiveStabilizationAt (q : List ℕ) (m : ℕ) : List ℕ :=
  List.replicate (reflexiveStabilizationNumber q + (m - 1) * weightLcm q) 1 ++ q

/-- **Positive weights after padding with ones.** If every weight in $q$ is positive, then every
entry of $q$ with $k$ ones prepended is at least $1$. -/
public theorem stabilization_weights_pos {q : List ℕ} (hq : ∀ a ∈ q, 0 < a) (k : ℕ) :
    ∀ a ∈ List.replicate k 1 ++ q, 1 ≤ a := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · rcases List.mem_replicate.mp h with ⟨_, rfl⟩
    decide
  · exact hq _ h

/-- **Reflexive stabilizations.** If every weight in $q$ is positive, then for every $m$ the
weighted projective space simplex of the $m$th reflexive stabilization of $q$ is reflexive. -/
public theorem stabilization_reflexive {q : List ℕ} (hq : ∀ a ∈ q, 0 < a) (m : ℕ) :
    IsReflexive (weightedSimplexList (reflexiveStabilizationAt q m)) := by
  have hd (a : ℕ) (ha : a ∈ q) : a ∣ weightLcm q := by
    rw [weightLcm_eq_multiset_lcm]
    exact Multiset.dvd_lcm ha
  have hL : 0 < weightLcm q := by
    rw [Nat.pos_iff_ne_zero, weightLcm_eq_multiset_lcm, Multiset.lcm_ne_zero_iff]
    exact fun h ↦ Nat.lt_irrefl 0 (hq 0 h)
  let t := (1 + q.sum) * (weightLcm q - 1)
  have htotal : 1 + (t + q.sum) = (1 + q.sum) * weightLcm q := by
    have ht := Nat.mul_succ (1 + q.sum) (weightLcm q - 1)
    dsimp [t]
    rw [show (weightLcm q - 1).succ = weightLcm q by omega] at ht
    omega
  have hfound : IsReflexive (weightedSimplexList (List.replicate t 1 ++ q)) := by
    apply (isReflexive_weightedSimplexList_iff _ (stabilization_weights_pos hq t)).mpr
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · rw [(List.mem_replicate.mp h).2]; exact one_dvd _
    · simpa only [List.sum_append, List.sum_replicate, Nat.nsmul_eq_mul, Nat.mul_one, htotal]
        using dvd_mul_of_dvd_right (hd a h) (1 + q.sum)
  have hfirst : IsReflexive
      (weightedSimplexList (List.replicate (reflexiveStabilizationNumber q) 1 ++ q)) :=
    Nat.sInf_mem (s := {k | IsReflexive (weightedSimplexList (List.replicate k 1 ++ q))})
      ⟨t, hfound⟩
  have hbase := (isReflexive_weightedSimplexList_iff _ (stabilization_weights_pos hq _)).mp hfirst
  apply (isReflexive_weightedSimplexList_iff _ (stabilization_weights_pos hq _)).mpr
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · rw [(List.mem_replicate.mp h).2]; exact one_dvd _
  · have d := hbase a (List.mem_append_right _ h)
    simp only [List.sum_append, List.sum_replicate, Nat.nsmul_eq_mul, Nat.mul_one] at d ⊢
    convert dvd_add d (dvd_mul_of_dvd_right (hd a h) (m - 1)) using 1
    omega

private theorem no_idp_of_many_ones (q : List ℕ) {a t : ℕ} (ha : a ∈ q) (ha₂ : 2 ≤ a)
    (ht : a ≤ t) (href : IsReflexive (weightedSimplexList (List.replicate t 1 ++ q))) :
    ¬HasIDP (weightedSimplexList (List.replicate t 1 ++ q)) := by
  intro hidp
  let l := List.replicate t 1 ++ q
  obtain ⟨j, hj⟩ := List.get_of_mem (List.mem_append_right (List.replicate t 1) ha)
  have h := idp_reflexive_implies_necessary l.get href hidp j
  change l.get j = a at hj
  rw [hj] at h
  have hs : (l.map (· % a)).sum = ∑ i, l.get i % a := by
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [← hs] at h
  simp only [l, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    Nat.mod_eq_of_lt (by omega : 1 < a), Nat.nsmul_eq_mul, Nat.mul_one] at h
  omega

/-- **Higher reflexive stabilizations are not IDP.** Let $q = (q_1, \dots, q_n)$ be a nonempty
list of integers with $q_i \ge 2$ for all $i$, and let $m \ge 2$. Let $\operatorname{rsn}(q)$ be
the least $k$ for which the weighted simplex of $(1^k, q)$, the list $q$ preceded by $k$ ones, is
reflexive, and let
$\operatorname{rs}(q,m) = (1^{\operatorname{rsn}(q) + (m-1)\operatorname{lcm}(q)}, q)$ be the
$m$th reflexive stabilization. Then the weighted simplex $\Delta_{(1,\operatorname{rs}(q,m))}$,
the convex hull of the standard basis vectors and $-\operatorname{rs}(q,m)$, does not have the
integer decomposition property.

Nonemptiness is the paper's $q \in \mathbb{Z}^n_{\ge 1}$, $n \ge 1$: for the empty list,
$\operatorname{rs}((),2) = (1)$ gives the interval $[-1,1]$, which has IDP.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 10. -/
public theorem higher_reflexive_stabilizations_not_idp (q : List ℕ)
    (hne : q ≠ []) (hq : ∀ a ∈ q, 2 ≤ a) (m : ℕ) (hm : 2 ≤ m) :
    ¬HasIDP (weightedSimplexList (reflexiveStabilizationAt q m)) := by
  intro hidp
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil q hne
  have ha₂ := hq a ha
  have hL : 0 < weightLcm q := by
    rw [Nat.pos_iff_ne_zero, weightLcm_eq_multiset_lcm, Multiset.lcm_ne_zero_iff]
    exact fun h ↦ (by have := hq 0 h; omega)
  have hd : a ∣ weightLcm q := by
    rw [weightLcm_eq_multiset_lcm]
    exact Multiset.dvd_lcm ha
  have hle := Nat.le_of_dvd hL hd
  have hmL : weightLcm q ≤ (m - 1) * weightLcm q := by
    simpa only [one_mul] using Nat.mul_le_mul_right (weightLcm q) (by omega : 1 ≤ m - 1)
  exact no_idp_of_many_ones q ha ha₂ (by omega) (stabilization_reflexive (fun b hb ↦ by
    have := hq b hb
    omega) m) hidp

end MetaMathlibExt
