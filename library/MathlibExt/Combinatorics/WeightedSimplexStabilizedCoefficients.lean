/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPWeightedSimplexHStarFormula
public import MathlibExt.Combinatorics.WeightedProjectiveSimplexStabilization
import all MathlibExt.Combinatorics.WeightedProjectiveSimplexStabilization
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # Coefficients of the $h^*$-polynomial after many reflexive stabilizations

The polynomial is a sum of shifted intervals of monomials. As stabilization increases,
consecutive intervals meet or are adjacent, and nonconsecutive intervals are disjoint.
We locate two overlaps using multiples of the complementary divisor of a weight at least
three; the overlaps need not occur at the first two boundaries.
See [Braun et al., Theorem 11, pp. 12–13](https://math.colgate.edu/~integers/y60/y60.pdf#page=12).
-/

namespace MetaMathlibExt
/-- **$h^*$-unimodal polytopes.** Let $P \subseteq \mathbb{R}^n$, with coordinates indexed by a
finite set of size $n$, and let $L_P(t)$ be the number of lattice points of the dilate
$tP = \{t y : y \in P\}$ (taken to be $0$ if there are infinitely many). Then $P$ is
$h^*$-unimodal when there is a unimodal polynomial $h \in \mathbb{Z}[z]$ with
$$\Big(\sum_{t \ge 0} L_P(t)\, z^t\Big) (1 - z)^{n+1} = h(z)$$
as formal power series, that is, an $h^*$-polynomial of $P$ that is unimodal.

The identity determines $h$, so this says that the $h^*$-polynomial of $P$ exists and is unimodal;
it is not built from the explicit formula for weighted simplices.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 2. -/
@[expose] public def IsHStarUnimodal {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) : Prop :=
  ∃ h : Polynomial ℤ, IsHStarPolynomial P h ∧ IsUnimodal h

namespace StabilizedCoefficients

open Finset Polynomial

private noncomputable def blocks (L e : ℕ) (start : ℕ → ℕ) : ℤ[X] :=
  ∑ r ∈ range L, ∑ t ∈ range e, X ^ (start r + t)

private def hits (L e : ℕ) (start : ℕ → ℕ) (k : ℕ) :=
  (range L).filter fun r ↦ start r ≤ k ∧ k < start r + e

private lemma coeff_blocks (L e : ℕ) (S : ℕ → ℕ) (k : ℕ) :
    (blocks L e S).coeff k = (hits L e S k).card := by
  simp only [blocks, finsetSum_coeff, coeff_X_pow, hits, ← sum_boole]
  apply sum_congr rfl; intro r _
  by_cases h : S r ≤ k
  · have eq (t : ℕ) : k = S r + t ↔ k - S r = t := by omega
    simp only [eq, sum_ite_eq, mem_range, h, true_and]
    by_cases ht : k - S r < e
    · simp [ht, show k < S r + e by omega]
    · simp [ht, show ¬ k < S r + e by omega]
  · have ne (t : ℕ) : k ≠ S r + t := by omega
    simp [ne, h]

private lemma mem_hits {L e k r : ℕ} {S : ℕ → ℕ} : r ∈ hits L e S k ↔
    r < L ∧ S r ≤ k ∧ k < S r + e := by simp [hits]

-- The point r * e lies in interval r and in no other. In between two such points
-- only the corresponding two consecutive intervals can contribute.
private lemma hit_indices {L e k r : ℕ} {S : ℕ → ℕ} (he : 0 < e)
    (hb : ∀ i < L, S i ≤ i * e ∧ i * e < S i + e) (hr : r ∈ hits L e S k) :
    k / e ≤ r ∧ r ≤ k / e + 1 := by
  obtain ⟨hr, h₁, h₂⟩ := mem_hits.mp hr
  obtain ⟨ha, hb⟩ := hb r hr
  have h₃ : k / e < r + 1 := (Nat.div_lt_iff_lt_mul he).mpr (by rw [Nat.succ_mul]; omega)
  have h₄ := Nat.div_lt_iff_lt_mul he |>.not.mpr (show ¬ (k + e < r * e) by omega)
  rw [Nat.add_div_right _ he] at h₄
  omega

private lemma interval_bounds {L e : ℕ} {S : ℕ → ℕ} (hL : 0 < L) (he : 0 < e)
    (hb : ∀ i < L, S i ≤ i * e ∧ i * e < S i + e)
    (step : ∀ i, i + 1 < L → S (i + 1) ≤ S i + e) :
    ∀ k ≤ (blocks L e S).natDegree, (blocks L e S).coeff k = 1 ∨ (blocks L e S).coeff k = 2 := by
  have inc {a b : ℕ} (ha : a < b) (hb' : b < L) : S a < S b := by
    have h := Nat.mul_le_mul_right e (show a + 1 ≤ b by omega)
    rw [Nat.succ_mul] at h
    have := hb a (by omega); have := hb b hb'; omega
  have deg : (blocks L e S).natDegree ≤ S (L - 1) + e - 1 := by
    apply (Polynomial.natDegree_le_iff_coeff_eq_zero).mpr
    intro k hk; rw [coeff_blocks]
    suffices hits L e S k = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr; intro r hr
    obtain ⟨hr, -, ht⟩ := mem_hits.mp hr
    by_cases hh : r = L - 1
    · rw [hh] at ht; omega
    · have := inc (a := r) (b := L - 1) (by omega) (by omega); omega
  have cover (r : ℕ) (hr : r < L) (k : ℕ) (hk : k < S r + e) : (hits L e S k).Nonempty := by
    induction r with
    | zero =>
      have hz : S 0 ≤ 0 := by simpa using (hb 0 hr).1
      exact ⟨0, mem_hits.mpr ⟨hr, hz.trans (Nat.zero_le _), hk⟩⟩
    | succ r ih =>
      by_cases h : S (r + 1) ≤ k
      · exact ⟨r + 1, mem_hits.mpr ⟨hr, h, hk⟩⟩
      · exact ih (by omega) (lt_of_lt_of_le (by omega) (step r hr))
  intro k hk
  have hn := one_le_card.mpr (cover (L - 1) (by omega) k (by omega))
  have sub : hits L e S k ⊆ {k / e, k / e + 1} := by
    intro r hr; have := hit_indices he hb hr; simp only [mem_insert, mem_singleton]; omega
  have htwo := (card_le_card sub).trans card_le_two
  rw [coeff_blocks]; omega

-- At two overlapping starts the coefficient is two. Between them the point r * e
-- is covered exactly once; no possible unimodality peak can accommodate this dip.
private lemma notch {L e : ℕ} {S : ℕ → ℕ} (he : 0 < e)
    (hb : ∀ i < L, S i ≤ i * e ∧ i * e < S i + e)
    {r u : ℕ} (hr : 0 < r) (hru : r < u) (hu : u < L)
    (overlap : ∀ i ∈ ({r, u} : Finset ℕ), S i < S (i - 1) + e) :
    ¬ IsUnimodal (blocks L e S) := by
  have two (i : ℕ) (hi : i ∈ ({r, u} : Finset ℕ)) : 2 ≤ (blocks L e S).coeff (S i) := by
    have hs : i = r ∨ i = u := by simpa using hi
    have hiL : i < L := by omega
    have hpred : (i - 1) * e + e = i * e := by rw [← Nat.succ_mul, show (i - 1).succ = i by omega]
    have := hb (i - 1) (by omega : i - 1 < L); have := hb i hiL
    rw [coeff_blocks]; exact_mod_cast one_lt_card.mpr
      ⟨i - 1, mem_hits.mpr ⟨by omega, by omega, overlap i hi⟩,
        i, mem_hits.mpr ⟨hiL, le_rfl, by omega⟩, by omega⟩
  have one : (blocks L e S).coeff (r * e) = 1 := by
    rw [coeff_blocks]; norm_cast; apply card_eq_one.mpr; refine ⟨r, ?_⟩
    ext i; simp only [mem_singleton]; constructor
    · intro hi
      have := hit_indices he hb hi
      rw [Nat.mul_div_cancel _ he] at this
      obtain ⟨hil, hle, -⟩ := mem_hits.mp hi
      have := (hb i hil).2
      by_contra! h
      have hi' : i = r + 1 := by omega
      subst i; rw [Nat.succ_mul] at this; omega
    · rintro rfl; exact mem_hits.mpr ⟨by omega, hb _ (by omega)⟩
  have hl := two r (by simp); have hh := two u (by simp)
  have hdeg := le_natDegree_of_ne_zero (by omega : (blocks L e S).coeff (S u) ≠ 0)
  have hm := Nat.mul_le_mul_right e (show r + 1 ≤ u by omega)
  rw [Nat.succ_mul] at hm
  have := hb u hu; have := hb r (by omega)
  rintro ⟨t, -, left, right⟩
  by_cases ht : r * e ≤ t
  · have := left (S r) (r * e) (by omega) ht; omega
  · have := right (r * e) (S u) (by omega) (by omega) hdeg; omega

-- For block r, this is the sum of the floor terms contributed by the original weights.
private def debit (q : List ℕ) (L r : ℕ) : ℕ := (q.map (fun a ↦ r / (L / a))).sum

private lemma debit_mono (q : List ℕ) (L : ℕ) : Monotone (debit q L) :=
  fun _ _ h ↦ List.sum_le_sum (fun _ _ ↦ Nat.div_le_div_right h)

private lemma debit_zero (q : List ℕ) (L : ℕ) : debit q L 0 = 0 := by
  simp [debit]

private lemma debit_le {q : List ℕ} {L r : ℕ} (hr : r < L)
    (hd : ∀ a ∈ q, a ∣ L) : debit q L r ≤ q.sum := by
  simpa only [debit, List.map_id_fun, id_eq] using
    List.sum_le_sum (l := q) (g := id) (f := fun a ↦ r / (L / a))
    (fun a ha ↦ by
      have ha' : a ≠ 0 := fun hz ↦ by simpa [hz, show L ≠ 0 by omega] using hd a ha
      have hs : 0 < L / a := Nat.div_pos (Nat.le_of_dvd (by omega) (hd a ha)) (by omega)
      have hh := (Nat.div_lt_iff_lt_mul hs).mpr (show r < a * (L / a) by
        rw [Nat.mul_div_cancel' (hd a ha)]; exact hr)
      exact hh.le)

private lemma jump {q : List ℕ} {L a : ℕ} (ha : a ∈ q) (hs : 0 < L / a) {j : ℕ} (hj : 0 < j) :
    debit q L (j * (L / a) - 1) < debit q L (j * (L / a)) := by
  apply List.sum_lt_sum (h₁ := fun _ _ ↦ Nat.div_le_div_right (Nat.sub_le _ _))
  refine ⟨a, ha, ?_⟩
  rw [Nat.mul_div_cancel _ hs, Nat.div_lt_iff_lt_mul hs]
  have := Nat.mul_pos hj hs; omega

-- Write b = t + e*r. The new unit weights make no floor contribution and the
-- old weights contribute the same debit throughout this block.
private lemma decompose (q : List ℕ) (ones L e : ℕ) (he : q.sum < e)
    (hpos : ∀ a ∈ q, 0 < a) (hd : ∀ a ∈ q, a ∣ L)
    (hN : 1 + (List.replicate ones 1 ++ q).sum = L * e) :
    hStarFormula (List.replicate ones 1 ++ q) = blocks L e (fun r ↦ r * e - debit q L r) := by
  let w := List.replicate ones 1 ++ q
  have he' : 0 < e := by omega
  have weight (r t : ℕ) (hr : r < L) (ht : t < e) :
      weightStatistic w (t + e * r) = (r * e - debit q L r) + t := by
    have hb : t + e * r < L * e := by
      have := Nat.mul_le_mul_right e (show r + 1 ≤ L by omega)
      rw [Nat.succ_mul] at this; rw [Nat.mul_comm e r]; omega
    have term (a : ℕ) (ha : a ∈ q) : a * (t + e * r) / (L * e) = r / (L / a) := by
      have den : L * e = a * (e * (L / a)) := by
        rw [mul_left_comm, Nat.mul_div_cancel' (hd a ha), mul_comm]
      rw [den, Nat.mul_div_mul_left _ _ (hpos a ha), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ he', Nat.div_eq_of_lt ht, zero_add]
    have cap : debit q L r ≤ r * e := by
      cases r with
      | zero => simp [debit_zero]
      | succ r => have := debit_le hr hd; rw [Nat.succ_mul]; omega
    rw [weightStatistic]; dsimp only [w]
    rw [hN, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate]
    simp only [one_mul, Nat.div_eq_of_lt hb, nsmul_zero, zero_add]
    rw [List.map_congr_left term]; change t + e * r - debit q L r = _
    rw [Nat.mul_comm e r]; omega
  unfold hStarFormula blocks
  change (∑ b ∈ range (w.sum + 1), (X : ℤ[X]) ^ weightStatistic w b) = _
  have len : w.sum + 1 = L * e := (Nat.add_comm ..).trans hN
  rw [len, ← Fin.sum_univ_eq_sum_range,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro r _
  rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro t _
  rw [finProdFinEquiv_apply_val, weight r.val t.val r.isLt t.isLt]

private lemma coefficients (q : List ℕ) (hq : ∀ a ∈ q, 2 ≤ a) (hL : 3 ≤ weightLcm q)
    (ones e : ℕ) (he : q.sum < e) (hN : 1 + (List.replicate ones 1 ++ q).sum = weightLcm q * e) :
    let p := hStarFormula (List.replicate ones 1 ++ q)
    ¬IsUnimodal p ∧ ∀ j ≤ p.natDegree, p.coeff j = 1 ∨ p.coeff j = 2 := by
  let L := weightLcm q
  have hd (a : ℕ) (ha : a ∈ q) : a ∣ L := by
    change a ∣ weightLcm q; rw [weightLcm_eq_multiset_lcm]; exact Multiset.dvd_lcm ha
  -- A weight a ≥ 3 forces floor jumps at L/a and 2L/a, both strictly below L.
  have ha : ∃ a ∈ q, 3 ≤ a := by
    by_contra! h
    have dvd : weightLcm q ∣ 2 := by
      rw [weightLcm_eq_multiset_lcm, Multiset.lcm_dvd]; intro a ha
      have := h a ha; have := hq a ha; have : a = 2 := by omega
      simp [this]
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd; omega
  obtain ⟨a, ha, ha₃⟩ := ha
  let s := L / a
  have hpos : 0 < L := by dsimp [L]; omega
  have hs : 0 < s := Nat.div_pos (Nat.le_of_dvd hpos (hd a ha)) (by omega)
  have hprod : a * s = L := Nat.mul_div_cancel' (hd a ha)
  have hlast : 2 * s < L := by nlinarith only [hprod, Nat.mul_le_mul_right s ha₃, hs]
  let D := debit q L
  let S (i : ℕ) := i * e - D i
  have he' : 0 < e := by omega
  have bounded (i : ℕ) (hi : i < L) : D i < e := (debit_le hi hd).trans_lt he
  have exactS (i : ℕ) (hi : i < L) : S i + D i = i * e := by
    apply Nat.sub_add_cancel
    cases i with
    | zero => simp [D, debit_zero]
    | succ j => have := bounded _ hi; rw [Nat.succ_mul]; omega
  have hb (i : ℕ) (hi : i < L) : S i ≤ i * e ∧ i * e < S i + e := by
    have := exactS _ hi; have := bounded _ hi; omega
  have step (i : ℕ) (hi : i + 1 < L) : S (i + 1) ≤ S i + e := by
    have h₀ := exactS i (by omega); have h₁ := exactS (i + 1) hi
    have h₂ : D i ≤ D (i + 1) := debit_mono q L (Nat.le_succ i)
    rw [Nat.succ_mul] at h₁; omega
  dsimp only
  rw [decompose q ones L e he (fun a ha ↦ lt_of_lt_of_le (by decide : 0 < 2) (hq a ha)) hd hN]
  change ¬ IsUnimodal (blocks L e S) ∧ _
  refine ⟨notch he' hb hs (by omega : s < 2 * s) hlast ?_, interval_bounds (by omega) he' hb step⟩
  intro i hi
  have hd' : D (i - 1) < D i := by
    rcases Finset.mem_insert.mp hi with rfl | hz
    · simpa only [one_mul] using jump ha hs (j := 1) (by decide)
    · obtain rfl := Finset.mem_singleton.mp hz
      exact jump ha hs (j := 2) (by decide)
  have hi' : i = s ∨ i = 2 * s := by simpa using hi
  have h₀ := exactS (i - 1) (by omega); have h₁ := exactS i (by omega)
  have hm : (i - 1) * e + e = i * e := by rw [← Nat.succ_mul, show (i - 1).succ = i by omega]
  omega

end StabilizedCoefficients

open Filter in
/-- **Large reflexive stabilizations of weights at least $2$ with lcm at least $3$ are not
$h^\ast$-unimodal.** Let $q = (q_1, \dots, q_n)$ be a list of natural numbers with $q_i \ge 2$
for every $i$ and $\operatorname{lcm}(q) \ge 3$. For $m \in \mathbb{N}$ let
$\operatorname{rs}(q, m)$ be the $m$th reflexive stabilization of $q$, let
$\Delta_{(1,\operatorname{rs}(q,m))}$ be its weighted projective space simplex, and let
$h_m \in \mathbb{Z}[z]$ be the $h^\ast$ formula of $\operatorname{rs}(q, m)$. Then for all
sufficiently large $m$, the simplex $\Delta_{(1,\operatorname{rs}(q,m))}$ is not
$h^\ast$-unimodal, and the coefficient of $z^k$ in $h_m$ is $1$ or $2$ for every $k$ with
$0 \le k \le \deg h_m$.

The hypothesis $\operatorname{lcm}(q) \ge 3$ is the journal version's. The arXiv version omits
it, and then $q = (2)$ is a counterexample: its stabilizations have $h^\ast$-vector
$(1, \dots, 1, 2, 1, \dots, 1)$, which is unimodal.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 11. -/
public theorem stabilization_eventually_not_unimodal_coefficients_one_or_two
    (q : List ℕ) (hq : ∀ a ∈ q, 2 ≤ a) (hlcm : 3 ≤ weightLcm q) :
    ∀ᶠ m in atTop,
      ¬IsHStarUnimodal (weightedSimplexList (reflexiveStabilizationAt q m)) ∧
      ∀ k : ℕ, k ≤ (hStarFormula (reflexiveStabilizationAt q m)).natDegree →
        (hStarFormula (reflexiveStabilizationAt q m)).coeff k = 1 ∨
          (hStarFormula (reflexiveStabilizationAt q m)).coeff k = 2 := by
  let L := weightLcm q
  have hL : 0 < L := by dsimp [L]; omega
  filter_upwards [eventually_ge_atTop (q.sum + 2)] with m hm
  let ones := reflexiveStabilizationNumber q + (m - 1) * L
  let w := reflexiveStabilizationAt q m
  have hpos (a : ℕ) (ha : a ∈ q) : 0 < a := by have := hq a ha; omega
  have pos : ∀ a ∈ w, 1 ≤ a := stabilization_weights_pos hpos ones
  have each := (isReflexive_weightedSimplexList_iff w pos).mp (stabilization_reflexive hpos m)
  have divides : L ∣ 1 + w.sum := by
    change weightLcm q ∣ _
    rw [weightLcm_eq_multiset_lcm, Multiset.lcm_dvd]
    exact fun a ha ↦ each a (List.mem_append_right _ (Multiset.mem_coe.mp ha))
  let e := (1 + w.sum) / L
  have total : 1 + w.sum = L * e := (Nat.mul_div_cancel' divides).symm
  have he : q.sum < e := by
    have h₁ : (m - 1) * L ≤ 1 + w.sum := by
      simp only [w, reflexiveStabilizationAt, List.sum_append, List.sum_replicate,
        Nat.nsmul_eq_mul, Nat.mul_one, L]; omega
    have h₂ := (Nat.le_div_iff_mul_le hL).mpr h₁
    change q.sum < (1 + w.sum) / L
    omega
  obtain ⟨bad, bound⟩ := StabilizedCoefficients.coefficients q hq hlcm ones e he total
  refine ⟨?_, bound⟩
  rintro ⟨p, hp, good⟩
  have hform := weightedSimplex_hStar_formula w pos
  have eq : p = hStarFormula w := (Polynomial.coe_injective ℤ) (hp.symm.trans hform)
  exact bad (eq ▸ good)

end MetaMathlibExt
