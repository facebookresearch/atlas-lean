/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitions
public import Mathlib.Data.Set.Card
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectLeeForms
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectNcard
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsHalvedPerfectIsDoublePerfectNotTypeA
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsTypeADoublePerfectForms
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# Number of Type-B double-perfect partitions

For $r \ge 1$ and $N \ge 3r + 4$, `MetaMathlibExt.typeBDoublePerfect_ncard` counts the
double-perfect partitions of $N$ of order $r$ that are not of Type A.

Put $d = r + 1$ and let $\lambda$ be such a partition. The sums of the sub-multisets of $\lambda$
have the generating polynomial $(1 + x^d)(1 + x + \dots + x^{N-r-1})$, and this polynomial is
multiplicative over multisets without a common part. The proof has three steps.

* **The part $d$ occurs.** Two different sub-multisets have sum $d$, and they have no common part,
  since smaller sums are attained only once. Suppose the least part $x$ of the first is below the
  least part $y$ of the second. Exchanging $y$ for parts with sum $y - x$ gives a second
  sub-multiset with sum $d - x$, unless $y$ was the only part, so $y = d$.
* **Splitting at $d$.** If $d$ occurred exactly once, removing it would leave a perfect partition
  and $\lambda$ would be of Type A. As it occurs at least twice, comparing coefficients up to $2d$
  shows that the parts other than $d$ attain each sum below $2d$ once and do not attain $2d$, so the
  parts below $d$ form a perfect partition of $2d - 1$. Dividing the generating polynomials shows
  that the parts at least $d$, together with $r$ parts $1$, form a perfect partition of $N - r - 1$.
* **Counting.** By MacMahon's bijection (`exists_factorization_of_perfect`), the parts below $d$
  come from an ordered factorization $b$ of $2d$, and the others are $d$ times the parts of the
  perfect partition of an ordered factorization $c$ of $(N-r)/d$. If $b$ had a single factor,
  $\lambda$ would be of Type A; if its last factor were $2$, it would give a part $d$; and the first
  factor of $c$ is not $2$, since $d$ occurs at least twice. Conversely, each such pair gives a
  Type-B partition (`halvedPerfect_isDoublePerfect_not_typeA`). There are $f(2d) - 1 - f(d)$ choices
  for $b$. For $c$ there are $f((N-r)/d) - f((N-r)/(2d))$ if $2d$ divides $N - r$, there are
  $f((N-r)/d)$ if only $d$ does, and there are none otherwise.

## References

* Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
  Article A109, Theorem 6, display (27). The source is cited for the statement.

This formalisation makes no claim of independence or priority.
-/

namespace MetaMathlibExt

namespace typeBDoublePerfect_ncard

open Polynomial

/-! ### The generating polynomial of the sums of sub-multisets -/

/-- The sum of `X ^ s.sum` over the distinct sub-multisets `s` of `l`. -/
private noncomputable def sumPoly (l : Multiset ℕ) : ℤ[X] :=
  ∑ s ∈ l.powerset.toFinset, X ^ s.sum

private theorem coeff_sumPoly (l : Multiset ℕ) (m : ℕ) :
    (sumPoly l).coeff m = subpartitionCount l m := by
  simp only [sumPoly, subpartitionCount, finsetSum_coeff, coeff_X_pow, Finset.sum_boole,
    eq_comm (a := m)]

/-- The generating polynomial is multiplicative over multisets without a common part. -/
private theorem sumPoly_add {A B : Multiset ℕ} (h : ∀ a ∈ A, a ∉ B) :
    sumPoly (A + B) = sumPoly A * sumPoly B := by
  have h0 (a : ℕ) : A.count a = 0 ∨ B.count a = 0 := by
    by_cases ha : a ∈ A
    · exact Or.inr (Multiset.count_eq_zero_of_notMem (h a ha))
    · exact Or.inl (Multiset.count_eq_zero_of_notMem ha)
  have hsplit {s : Multiset ℕ} (hs : s ≤ A + B) : s ∩ A + s ∩ B = s := by
    ext a
    have h1 := Multiset.le_iff_count.mp hs a
    have h2 := h0 a
    simp only [Multiset.count_add, Multiset.count_inter] at h1 ⊢
    omega
  rw [sumPoly, sumPoly, sumPoly, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun s => (s ∩ A, s ∩ B)) (fun p => p.1 + p.2) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Finset.mem_product, Multiset.mem_toFinset, Multiset.mem_powerset]
  · exact fun s _ => ⟨Multiset.inter_le_right, Multiset.inter_le_right⟩
  · exact fun p hp => add_le_add hp.1 hp.2
  · exact fun s hs => hsplit hs
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    refine Prod.ext ?_ ?_ <;>
    · ext a
      have h1 := Multiset.le_iff_count.mp hu a
      have h2 := Multiset.le_iff_count.mp hv a
      have h3 := h0 a
      simp only [Multiset.count_add, Multiset.count_inter] at h1 h2 ⊢
      omega
  · intro s hs
    rw [← pow_add, ← Multiset.sum_add, hsplit hs]

private theorem sumPoly_replicate (k d : ℕ) :
    sumPoly (Multiset.replicate k d) * (1 - X ^ d) = 1 - X ^ ((k + 1) * d) := by
  have h : (Multiset.replicate k d).powerset.toFinset =
      (Finset.range (k + 1)).image fun i => Multiset.replicate i d := by
    ext s
    simp [Multiset.le_replicate_iff, eq_comm]
  rw [sumPoly, h, Finset.sum_image fun i _ j _ hij => by
    simpa using congrArg Multiset.card hij]
  simp only [Multiset.sum_replicate, smul_eq_mul, mul_comm _ d, pow_mul]
  exact geom_sum_mul_neg _ _

/-- Splitting off all the parts `d`. -/
private theorem sumPoly_filter_ne (l : Multiset ℕ) (d : ℕ) :
    sumPoly l * (1 - X ^ d) =
      sumPoly (l.filter (· ≠ d)) * (1 - X ^ ((l.count d + 1) * d)) := by
  have h : l.filter (· ≠ d) + Multiset.replicate (l.count d) d = l := by
    rw [← Multiset.filter_eq' l d, add_comm]
    exact Multiset.filter_add_not _ l
  conv_lhs => rw [← h]
  rw [sumPoly_add fun a ha hd => absurd (Multiset.eq_of_mem_replicate hd)
    (Multiset.mem_filter.mp ha).2, mul_assoc, sumPoly_replicate]

private theorem coeff_mul_one_sub_X_pow (p : ℤ[X]) (d m : ℕ) :
    (p * (1 - X ^ d)).coeff m = p.coeff m - if d ≤ m then p.coeff (m - d) else 0 := by
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']

private theorem coeff_mul_one_sub_X (p : ℤ[X]) (m : ℕ) :
    (p * (1 - X)).coeff m = p.coeff m - if 1 ≤ m then p.coeff (m - 1) else 0 := by
  simpa using coeff_mul_one_sub_X_pow p 1 m

/-- The defining counts of a double-perfect partition, extended to all sums. -/
private theorem count_at {r N : ℕ} {l : Multiset ℕ} (h : IsDoublePerfectOfOrder r N l) (m : ℕ) :
    subpartitionCount l m =
      if m ≤ N then (if r + 1 ≤ m ∧ m + r + 1 ≤ N then 2 else 1) else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ite_eq_left (Nat.zero_le N), ite_eq_right (by omega)]
    refine Finset.card_eq_one.mpr ⟨0, Finset.ext fun s => ?_⟩
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset,
      Finset.mem_singleton]
    refine ⟨fun hs => ?_, fun hs => by simp [hs]⟩
    refine Multiset.eq_zero_of_forall_notMem fun a ha => ?_
    have h1 := h.1 a (Multiset.mem_of_le hs.1 ha)
    have h2 := Multiset.le_sum_of_mem ha
    omega
  · split_ifs with h1 h2
    · rw [h.2.2 m (Finset.mem_Icc.mpr ⟨hm, h1⟩), ite_eq_left h2]
    · rw [h.2.2 m (Finset.mem_Icc.mpr ⟨hm, h1⟩), ite_eq_right h2]
    · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun s hs => ?_)
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset] at hs
      obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.mp hs.1
      have h3 := h.2.1
      rw [Multiset.sum_add] at h3
      omega

private theorem sumPoly_double {r N : ℕ} {l : Multiset ℕ} (hN : 2 * (r + 1) ≤ N)
    (h : IsDoublePerfectOfOrder r N l) :
    sumPoly l * (1 - X) = (1 + X ^ (r + 1)) * (1 - X ^ (N - r)) := by
  ext m
  rw [coeff_mul_one_sub_X, coeff_mul_one_sub_X_pow]
  simp only [coeff_sumPoly, count_at h, coeff_add, coeff_one, coeff_X_pow]
  split_ifs <;> omega

private theorem sumPoly_perfect {n : ℕ} {l : Multiset ℕ} (h : IsPerfectPartition n l) :
    sumPoly l * (1 - X) = 1 - X ^ (n + 1) := by
  -- The order `n` leaves no sum with two representations.
  have h' : IsDoublePerfectOfOrder n n l := ⟨h.1, h.2.1, fun m hm => by
    rw [ite_eq_right (by omega), h.2.2 m hm]⟩
  ext m
  rw [coeff_mul_one_sub_X]
  simp only [coeff_sumPoly, count_at h', coeff_sub, coeff_one, coeff_X_pow]
  split_ifs <;> omega

private theorem perfect_of_sumPoly {n : ℕ} {l : Multiset ℕ} (hpos : ∀ a ∈ l, 0 < a)
    (hsum : l.sum = n) (h : sumPoly l * (1 - X) = 1 - X ^ (n + 1)) :
    IsPerfectPartition n l := by
  have key (m : ℕ) (hm : m ≤ n) : (subpartitionCount l m : ℤ) = 1 := by
    induction m with
    | zero => simpa [coeff_sumPoly] using congrArg (fun p : ℤ[X] => p.coeff 0) h
    | succ m ih =>
      have h1 := congrArg (fun p : ℤ[X] => p.coeff (m + 1)) h
      simp only [coeff_mul_one_sub_X, coeff_sumPoly, coeff_sub, coeff_one, coeff_X_pow,
        Nat.add_sub_cancel, ih (by omega)] at h1
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h1
      omega
  exact ⟨hpos, hsum, fun m hm => by exact_mod_cast key m (Finset.mem_Icc.mp hm).2⟩

/-! ### Exchanging the least part of a sub-multiset -/

private theorem existsUnique_of_count {l : Multiset ℕ} {m : ℕ} (h : subpartitionCount l m = 1) :
    ∃! s : Multiset ℕ, s ≤ l ∧ s.sum = m := by
  simpa using Finset.card_eq_one_iff_existsUnique.mp h

/-- The least part `y` of `t ≤ l` can be exchanged for any `v ≤ l` with a sum below `y`. -/
private theorem erase_add_le {l t v : Multiset ℕ} {y : ℕ} (ht : t ≤ l) (hv : v ≤ l)
    (hmin : ∀ a ∈ t, y ≤ a) (hvy : v.sum < y) : t.erase y + v ≤ l := by
  refine Multiset.le_iff_count.mpr fun a => ?_
  rw [Multiset.count_add]
  have h1 := Multiset.le_iff_count.mp ht a
  have h2 := Multiset.le_iff_count.mp hv a
  have h3 := Multiset.le_iff_count.mp (Multiset.erase_le y t) a
  by_cases ha : a ∈ v
  · have h4 := Multiset.le_sum_of_mem ha
    have h5 : t.count a = 0 := Multiset.count_eq_zero_of_notMem fun h => by
      have := hmin a h
      omega
    omega
  · rw [Multiset.count_eq_zero_of_notMem ha]
    omega

/-- Let `d > 0` and let all parts of `l` be positive. If each sum below `d` is attained by exactly
one sub-multiset of `l`, and `d` by two different ones, then `d` is a part of `l`. -/
private theorem mem_of_two {l : Multiset ℕ} {d : ℕ} (hd : 0 < d) (hpos : ∀ a ∈ l, 0 < a)
    (huniq : ∀ k < d, ∃! s : Multiset ℕ, s ≤ l ∧ s.sum = k) {s t : Multiset ℕ}
    (hs : s ≤ l) (ht : t ≤ l) (hsd : s.sum = d) (htd : t.sum = d) (hne : s ≠ t) : d ∈ l := by
  -- The two sub-multisets have no common part.
  have hdisj (a : ℕ) (has : a ∈ s) (hat : a ∈ t) : False := by
    have h1 := Multiset.sum_erase has
    have h2 := Multiset.sum_erase hat
    have h3 := hpos a (Multiset.mem_of_le hs has)
    have h4 := (huniq (d - a) (by omega)).unique ⟨(Multiset.erase_le a s).trans hs, by omega⟩
      ⟨(Multiset.erase_le a t).trans ht, by omega⟩
    exact hne (by rw [← Multiset.cons_erase has, h4, Multiset.cons_erase hat])
  -- If the least part of `t` exceeds a part of `s`, then it is the only part of `t`.
  have key {s t : Multiset ℕ} (hs : s ≤ l) (ht : t ≤ l) (hsd : s.sum = d) (htd : t.sum = d)
      (hdisj : ∀ a ∈ s, a ∈ t → False) {x y : ℕ} (hx : x ∈ s) (hy : y ∈ t)
      (hmin : ∀ a ∈ t, y ≤ a) (hxy : x < y) : d ∈ l := by
    have h1 := Multiset.sum_erase hx
    have h2 := Multiset.sum_erase hy
    have h3 := hpos x (Multiset.mem_of_le hs hx)
    obtain ⟨v, ⟨hv, hvs⟩, -⟩ := huniq (y - x) (by omega)
    have h4 := (huniq (d - x) (by omega)).unique ⟨(Multiset.erase_le x s).trans hs, by omega⟩
      ⟨erase_add_le ht hv hmin (by omega), by rw [Multiset.sum_add]; omega⟩
    have h5 : t.erase y = 0 := Multiset.eq_zero_of_forall_notMem fun a ha =>
      hdisj a (Multiset.mem_of_mem_erase (h4 ▸ Multiset.mem_add.mpr (Or.inl ha)))
        (Multiset.mem_of_mem_erase ha)
    rw [h5, Multiset.sum_zero] at h2
    have h6 : y = d := by omega
    exact h6 ▸ Multiset.mem_of_le ht hy
  have hs0 : s ≠ 0 := by rintro rfl; rw [Multiset.sum_zero] at hsd; omega
  have ht0 : t ≠ 0 := by rintro rfl; rw [Multiset.sum_zero] at htd; omega
  obtain ⟨x, hx, hxmin : ∀ a ∈ s, x ≤ a⟩ := Multiset.exists_min_image id hs0
  obtain ⟨y, hy, hymin : ∀ a ∈ t, y ≤ a⟩ := Multiset.exists_min_image id ht0
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact key hs ht hsd htd hdisj hx hy hymin hxy
  · exact (hdisj x hx hy).elim
  · exact key ht hs htd hsd (fun a h1 h2 => hdisj a h2 h1) hy hx hxmin hxy

/-- If the parts of `l` are below `D`, every sum below `D` is attained and `D` is not, then the
sum of `l` is below `D`. -/
private theorem sum_lt_of_not_attained {l : Multiset ℕ} {D : ℕ} (hlt : ∀ a ∈ l, a < D)
    (hfill : ∀ k < D, ∃ s ≤ l, s.sum = k) (hno : ∀ s ≤ l, s.sum ≠ D) : l.sum < D := by
  by_contra! hD
  -- Take a sub-multiset `u` with sum at least `D` and as few parts as possible.
  obtain ⟨u, hu, hmin⟩ := (l.powerset.toFinset.filter fun s => D ≤ s.sum).exists_min_image
    Multiset.card ⟨l, by simpa using hD⟩
  simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset] at hu hmin
  have hDu := hno u hu.1
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [Multiset.sum_zero] at hu hDu
    omega
  obtain ⟨x, hx, hxmin : ∀ a ∈ u, x ≤ a⟩ := Multiset.exists_min_image id hu0
  have h1 := Multiset.sum_erase hx
  have h2 := hlt x (Multiset.mem_of_le hu.1 hx)
  have h3 : (u.erase x).sum < D := by
    by_contra! h
    have h4 := hmin _ ⟨(Multiset.erase_le x u).trans hu.1, h⟩
    have h5 := Multiset.card_erase_lt_of_mem hx
    omega
  -- Exchanging its least part for a smaller sum attains `D`.
  obtain ⟨v, hv, hvs⟩ := hfill (D - (u.erase x).sum) (by omega)
  exact hno _ (erase_add_le hu.1 hv hxmin (by omega)) (by rw [Multiset.sum_add]; omega)

/-! ### Splitting a double-perfect partition of order `r` at `r + 1` -/

/-- A double-perfect partition of `N ≥ 2 * (r + 1)` of order `r` has a part `r + 1`. -/
private theorem succ_order_mem {r N : ℕ} {l : Multiset ℕ} (hN : 2 * (r + 1) ≤ N)
    (hl : IsDoublePerfectOfOrder r N l) : r + 1 ∈ l := by
  have h1 : subpartitionCount l (r + 1) = 2 := by
    rw [count_at hl, ite_eq_left (by omega), ite_eq_left (by omega)]
  obtain ⟨s, t, hne, hst⟩ := Finset.card_eq_two.mp h1
  have hs : s ∈ l.powerset.toFinset.filter fun s => s.sum = r + 1 := by rw [hst]; simp
  have ht : t ∈ l.powerset.toFinset.filter fun s => s.sum = r + 1 := by rw [hst]; simp
  simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset] at hs ht
  refine mem_of_two r.succ_pos hl.1 (fun k hk => existsUnique_of_count ?_) hs.1 ht.1 hs.2 ht.2 hne
  rw [count_at hl, ite_eq_left (by omega), ite_eq_right (by omega)]

/-- If a double-perfect partition of `N ≥ 2 * (r + 1)` of order `r` is not of Type A, `r + 1` occurs
at least twice: if it occurred exactly once, removing it would leave a perfect partition. -/
private theorem two_le_count {r N : ℕ} {l : Multiset ℕ} (hN : 2 * (r + 1) ≤ N)
    (hl : IsDoublePerfectOfOrder r N l) (hA : ¬ IsTypeADoublePerfect r N l) :
    2 ≤ l.count (r + 1) := by
  have hmem := succ_order_mem hN hl
  have hpos := Multiset.count_pos.mpr hmem
  by_contra! hlt
  have hcount : l.count (r + 1) = 1 := by omega
  have hfilter : l.filter (· ≠ r + 1) = l.erase (r + 1) := by
    ext a
    rw [Multiset.count_filter]
    split_ifs with ha
    · rw [Multiset.count_erase_of_ne ha]
    · obtain rfl : a = r + 1 := not_not.mp ha
      rw [Multiset.count_erase_self, hcount]
  have hpoly := sumPoly_filter_ne l (r + 1)
  rw [hcount, hfilter] at hpoly
  have hsum := Multiset.sum_erase hmem
  rw [hl.2.1] at hsum
  refine hA ⟨hl, l.erase (r + 1), perfect_of_sumPoly
    (fun a ha => hl.1 a (Multiset.mem_of_mem_erase ha)) (by omega) ?_, Or.inr ?_⟩
  · have hne : (X ^ ((1 + 1) * (r + 1)) - 1 : ℤ[X]) ≠ 0 := by
      simpa using X_pow_sub_C_ne_zero (R := ℤ) (show 0 < (1 + 1) * (r + 1) by omega) 1
    refine mul_right_cancel₀ hne ?_
    rw [show N - r - 1 + 1 = N - r by omega]
    linear_combination (1 - X) * hpoly - (1 - X ^ (r + 1)) * sumPoly_double hN hl
  · rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hmem]

/-- If `r + 1` occurs at least twice in a double-perfect partition of `N ≥ 2 * (r + 1)` of order
`r`, the parts below `r + 1` form a perfect partition of `2 * (r + 1) - 1`. -/
private theorem low_perfect {r N : ℕ} {l : Multiset ℕ} (hN : 2 * (r + 1) ≤ N)
    (hl : IsDoublePerfectOfOrder r N l) (hcount : 2 ≤ l.count (r + 1)) :
    IsPerfectPartition (2 * (r + 1) - 1) (l.filter (· < r + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, d = r + 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = l.filter (· ≠ d) := ⟨_, rfl⟩
  rw [← hd] at hcount ⊢
  -- Up to `2 d`, the counts of the parts other than `d` are differences of counts of `l`.
  have hdiff (m : ℕ) (hm : m ≤ 2 * d) : (subpartitionCount ρ m : ℤ) =
      subpartitionCount l m - if d ≤ m then (subpartitionCount l (m - d) : ℤ) else 0 := by
    have h1 := congrArg (fun p : ℤ[X] => p.coeff m) (sumPoly_filter_ne l d)
    have h2 : 3 * d ≤ (l.count d + 1) * d := Nat.mul_le_mul_right d (by omega)
    simp only [coeff_mul_one_sub_X_pow, coeff_sumPoly, ← hρ] at h1
    rw [ite_eq_right (show ¬ (l.count d + 1) * d ≤ m by omega)] at h1
    omega
  -- At `2 d` this difference is not negative, so `3 d ≤ N` and `2 d` is not attained.
  have h2d := hdiff (2 * d) le_rfl
  rw [ite_eq_left (by omega), show 2 * d - d = d by omega, count_at hl, count_at hl,
    ite_eq_left (show 2 * d ≤ N by omega), ite_eq_left (show d ≤ N by omega),
    ite_eq_left (show r + 1 ≤ d ∧ d + r + 1 ≤ N by omega)] at h2d
  have h3d : 3 * d ≤ N := by
    by_contra h
    rw [ite_eq_right (by omega)] at h2d
    omega
  rw [ite_eq_left (by omega)] at h2d
  have hno (s : Multiset ℕ) (hs : s ≤ ρ) : s.sum ≠ 2 * d := fun h => by
    have h1 : subpartitionCount ρ (2 * d) = 0 := by omega
    have h2 : s ∈ ρ.powerset.toFinset.filter fun s => s.sum = 2 * d := by simp [hs, h]
    rw [Finset.card_eq_zero.mp h1] at h2
    exact Finset.notMem_empty s h2
  -- Every sum below `2 d` is attained exactly once.
  have hone (m : ℕ) (hm : m < 2 * d) : ∃! s : Multiset ℕ, s ≤ ρ ∧ s.sum = m := by
    refine existsUnique_of_count ?_
    have h1 := hdiff m hm.le
    simp only [count_at hl] at h1
    split_ifs at h1 <;> omega
  -- No part lies strictly between `d` and `2 d`: the missing sum would complete it to `2 d`.
  have hlow {s : Multiset ℕ} (hs : s ≤ ρ) (hs2 : s.sum < 2 * d) : s ≤ l.filter (· < d) := by
    refine Multiset.le_filter.mpr ⟨hs.trans (hρ ▸ Multiset.filter_le _ l), fun a ha => ?_⟩
    have h1 := Multiset.mem_of_le hs ha
    have h2 := Multiset.le_sum_of_mem ha
    have h3 : a ≠ d := Multiset.of_mem_filter (p := (· ≠ d)) (hρ ▸ h1)
    by_contra h4
    obtain ⟨v, ⟨hv, hvs⟩, -⟩ := hone (2 * d - a) (by omega)
    have h5 : a ∉ v := fun h => by
      have := Multiset.le_sum_of_mem h
      omega
    exact hno (a ::ₘ v) ((Multiset.cons_le_of_notMem h5).mpr ⟨h1, hv⟩)
      (by rw [Multiset.sum_cons]; omega)
  have hle : l.filter (· < d) ≤ ρ := hρ ▸ Multiset.monotone_filter_right l fun a ha => by omega
  have hfill (m : ℕ) (hm : m < 2 * d) : ∃ s ≤ l.filter (· < d), s.sum = m := by
    obtain ⟨s, ⟨hs, hsm⟩, -⟩ := hone m hm
    exact ⟨s, hlow hs (by omega), hsm⟩
  have hlt := sum_lt_of_not_attained (D := 2 * d)
    (fun a ha => by have := (Multiset.mem_filter.mp ha).2; omega) hfill
    fun s hs => hno s (hs.trans hle)
  have hge : 2 * d - 1 ≤ (l.filter (· < d)).sum := by
    obtain ⟨s, hs, hsm⟩ := hfill (2 * d - 1) (by omega)
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hs
    rw [ht, Multiset.sum_add]
    omega
  refine isPerfectPartition_iff_existsUnique.mpr ⟨by omega, fun m hm => ?_⟩
  obtain ⟨s, ⟨hs, hsm⟩, huniq⟩ := hone m (by omega)
  exact ⟨s, ⟨hlow hs (by omega), hsm⟩, fun t ht => huniq t ⟨ht.1.trans hle, ht.2⟩⟩

private theorem filter_lt_add_filter_le (l : Multiset ℕ) (d : ℕ) :
    l.filter (· < d) + l.filter (d ≤ ·) = l := by
  simpa only [not_lt] using Multiset.filter_add_not (· < d) l

/-- If the parts below `r + 1` of a double-perfect partition of `N ≥ 2 * (r + 1)` of order `r ≥ 1`
form a perfect partition of `2 * (r + 1) - 1`, the other parts and `r` parts `1` form a perfect
partition of `N - r - 1`. -/
private theorem high_perfect {r N : ℕ} {l : Multiset ℕ} (hr : 1 ≤ r) (hN : 2 * (r + 1) ≤ N)
    (hl : IsDoublePerfectOfOrder r N l)
    (hlow : IsPerfectPartition (2 * (r + 1) - 1) (l.filter (· < r + 1))) :
    IsPerfectPartition (N - r - 1) (Multiset.replicate r 1 + l.filter (r + 1 ≤ ·)) := by
  have hsplit := filter_lt_add_filter_le l (r + 1)
  have h1 := sumPoly_double hN hl
  conv_lhs at h1 => rw [← hsplit]
  rw [sumPoly_add fun a ha h => absurd (Multiset.mem_filter.mp ha).2
    (not_lt.mpr (Multiset.mem_filter.mp h).2)] at h1
  have h2 := sumPoly_perfect hlow
  rw [show 2 * (r + 1) - 1 + 1 = 2 * (r + 1) by omega] at h2
  have h3 : sumPoly (l.filter (r + 1 ≤ ·)) * (1 - X ^ (r + 1)) = 1 - X ^ (N - r) := by
    have hne : (X ^ (r + 1) + 1 : ℤ[X]) ≠ 0 := by
      simpa using X_pow_add_C_ne_zero (R := ℤ) r.succ_pos 1
    refine mul_right_cancel₀ hne ?_
    linear_combination h1 - sumPoly (l.filter (r + 1 ≤ ·)) * h2
  have h4 := sumPoly_replicate r 1
  rw [pow_one, mul_one] at h4
  refine perfect_of_sumPoly ?_ ?_ ?_
  · intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · exact Multiset.eq_of_mem_replicate ha ▸ Nat.one_pos
    · exact hl.1 a (Multiset.mem_filter.mp ha).1
  · have h5 := hl.2.1
    rw [← hsplit, Multiset.sum_add, hlow.2.1] at h5
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    omega
  · rw [sumPoly_add fun a ha h => ?_, show N - r - 1 + 1 = N - r by omega]
    · linear_combination sumPoly (l.filter (r + 1 ≤ ·)) * h4 + h3
    · have h5 := Multiset.eq_of_mem_replicate ha
      have h6 := (Multiset.mem_filter.mp h).2
      omega

/-! ### Type-B partitions and pairs of factorizations -/

/-- The ordered factorizations of `2 * d` into at least two factors `≥ 2`, the last one not `2`. -/
private def lowFactorizations (d : ℕ) : Set (List ℕ) :=
  {b | (∀ a ∈ b, 2 ≤ a) ∧ b.prod = 2 * d ∧ 2 ≤ b.length ∧ ∀ x ∈ b.getLast?, 2 < x}

/-- The nonempty ordered factorizations `c` into factors `≥ 2`, the first one not `2`, such that
`d * c.prod = m`. -/
private def highFactorizations (d m : ℕ) : Set (List ℕ) :=
  {c | (∀ a ∈ c, 2 ≤ a) ∧ d * c.prod = m ∧ c ≠ [] ∧ ∀ x ∈ c.head?, 2 < x}

/-- MacMahon's partition of the first factorization, with `d` times that of the second one. -/
private def glue (d : ℕ) (p : List ℕ × List ℕ) : Multiset ℕ :=
  perfectPartitionOfFactorization p.1 + (perfectPartitionOfFactorization p.2).map (d * ·)

/-- For `r ≥ 1` and `N ≥ 2 * (r + 1)`, a double-perfect partition of `N` of order `r` that is not of
Type A comes from a pair of factorizations. -/
private theorem exists_glue_eq {r N : ℕ} {l : Multiset ℕ} (hr : 1 ≤ r) (hN : 2 * (r + 1) ≤ N)
    (hl : IsDoublePerfectOfOrder r N l) (hA : ¬ IsTypeADoublePerfect r N l) :
    ∃ p ∈ lowFactorizations (r + 1) ×ˢ highFactorizations (r + 1) (N - r),
      glue (r + 1) p = l := by
  have hcount := two_le_count hN hl hA
  have hlow := low_perfect hN hl hcount
  have hhigh := high_perfect hr hN hl hlow
  have hsplit := filter_lt_add_filter_le l (r + 1)
  obtain ⟨b, hb, hbprod, hbP⟩ := exists_factorization_of_perfect _ _ hlow
  obtain ⟨as, has, hasprod, hasP⟩ := exists_factorization_of_perfect _ _ hhigh
  rw [show 2 * (r + 1) - 1 + 1 = 2 * (r + 1) by omega] at hbprod
  rw [show N - r - 1 + 1 = N - r by omega] at hasprod
  -- The first factor of the second factorization is `r + 1`.
  obtain ⟨a, c, rfl⟩ : ∃ a c, as = a :: c := List.exists_cons_of_ne_nil fun h => by
    rw [h, List.prod_nil] at hasprod
    omega
  obtain rfl : a = r + 1 := by
    have h1 := congrArg (Multiset.count 1) hasP
    rw [count_one_perfectPartitionOfFactorization a (has a (by simp)), Multiset.count_add,
      Multiset.count_replicate_self, Multiset.count_eq_zero_of_notMem (by simp; omega)] at h1
    have := has a (by simp)
    omega
  have hcP : l.filter (r + 1 ≤ ·) = (perfectPartitionOfFactorization c).map ((r + 1) * ·) := by
    rw [perfectPartitionOfFactorization, Nat.add_sub_cancel] at hasP
    exact (add_left_cancel hasP).symm
  -- The multiplicity of `r + 1` is that of `1` in the partition of the remaining factors.
  have hc1 : 2 ≤ (perfectPartitionOfFactorization c).count 1 := by
    have h1 := Multiset.count_map_eq_count' ((r + 1) * ·) (perfectPartitionOfFactorization c)
      (fun x y h => Nat.eq_of_mul_eq_mul_left r.succ_pos h) 1
    rw [mul_one] at h1
    rwa [← Multiset.count_filter_of_pos (p := (r + 1 ≤ ·)) le_rfl, hcP, h1] at hcount
  refine ⟨(b, c), ⟨⟨hb, hbprod, ?_, ?_⟩, fun a ha => has a (by simp [ha]), ?_, ?_, ?_⟩, ?_⟩
  · -- A single factor would make `l` a Type-A partition.
    by_contra hlen
    obtain ⟨x, rfl⟩ : ∃ x, b = [x] := by
      match b, hlen with
      | [], _ => rw [List.prod_nil] at hbprod; omega
      | [x], _ => exact ⟨x, rfl⟩
      | _ :: _ :: _, h => simp at h
    rw [List.prod_singleton] at hbprod
    refine hA ⟨hl, _, hhigh, Or.inl ?_⟩
    conv_lhs => rw [← hsplit, ← hbP]
    simp only [perfectPartitionOfFactorization, Multiset.map_zero, add_zero]
    rw [show x - 1 = r + (r + 1) by omega, Multiset.replicate_add]
    exact add_right_comm _ _ _
  · -- A last factor `2` would give a part `r + 1` in the partition of `b`.
    intro x hx
    obtain ⟨b', rfl⟩ := List.getLast?_eq_some_iff.mp hx
    refine lt_of_le_of_ne (hb x (by simp)) fun h => ?_
    subst h
    rw [List.prod_append, List.prod_singleton] at hbprod
    have h1 : r + 1 ∈ l.filter (· < r + 1) := by
      rw [← hbP, perfectPartitionOfFactorization_append_singleton]
      simp [show b'.prod = r + 1 by omega]
    simp at h1
  · rw [← hasprod, List.prod_cons]
  · rintro rfl
    simp [perfectPartitionOfFactorization] at hc1
  · intro y hy
    obtain ⟨c', rfl⟩ := List.head?_eq_some_iff.mp hy
    rw [count_one_perfectPartitionOfFactorization y (has y (by simp))] at hc1
    omega
  · rw [glue, hbP, ← hcP, hsplit]

/-- For `r ≥ 1` and `N ≥ 2 * (r + 1)`, the Type-B double-perfect partitions of `N` of order `r` are
the partitions glued from the pairs of factorizations. -/
private theorem typeB_eq_image {r N : ℕ} (hr : 1 ≤ r) (hN : 2 * (r + 1) ≤ N) :
    {l | IsDoublePerfectOfOrder r N l ∧ ¬ IsTypeADoublePerfect r N l} =
      glue (r + 1) '' (lowFactorizations (r + 1) ×ˢ highFactorizations (r + 1) (N - r)) := by
  ext l
  constructor
  · rintro ⟨hl, hA⟩
    exact exists_glue_eq hr hN hl hA
  · rintro ⟨⟨b, c⟩, ⟨⟨hb, hbprod, hlen, hlast⟩, hc, hcprod, hc0, hhead⟩, rfl⟩
    exact halvedPerfect_isDoublePerfect_not_typeA r N hr b c hb hc hlen hc0 hbprod
      (by rw [List.prod_append, hbprod, mul_assoc, hcprod]) hlast hhead

/-- If `b` is in `lowFactorizations d` and `c` in `highFactorizations d m`, the parts below `d` of
the partition glued from `(b, c)` are the parts of MacMahon's partition of `b`. -/
private theorem filter_glue {d m : ℕ} {b c : List ℕ} (hb : b ∈ lowFactorizations d)
    (hc : c ∈ highFactorizations d m) :
    (glue d (b, c)).filter (· < d) = perfectPartitionOfFactorization b := by
  obtain ⟨hb, hbprod, hlen, hlast⟩ := hb
  rw [glue, Multiset.filter_add, Multiset.filter_eq_self.mpr, Multiset.filter_eq_nil.mpr, add_zero]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
    exact not_lt.mpr (Nat.le_mul_of_pos_right d
      ((isPerfectPartition_perfectPartitionOfFactorization c hc.1).1 p hp))
  · intro x hx
    have hne : b ≠ [] := by rintro rfl; simp at hlen
    obtain ⟨y, hy⟩ : ∃ y, b.getLast? = some y := ⟨_, List.getLast?_eq_some_getLast hne⟩
    have hy2 := hlast y hy
    obtain ⟨b', rfl⟩ := List.getLast?_eq_some_iff.mp hy
    rw [List.prod_append, List.prod_singleton] at hbprod
    have h1 := perfectPartitionOfFactorization_sum_add_one b' fun a ha => by
      have := hb a (by simp [ha])
      omega
    have h2 : b'.prod * 3 ≤ b'.prod * y := Nat.mul_le_mul_left _ hy2
    rw [perfectPartitionOfFactorization_append_singleton] at hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · have := Multiset.le_sum_of_mem hx
      omega
    · rw [Multiset.eq_of_mem_replicate hx]
      omega

private theorem injOn_glue {d : ℕ} (hd : 0 < d) (m : ℕ) :
    Set.InjOn (glue d) (lowFactorizations d ×ˢ highFactorizations d m) := by
  rintro ⟨b, c⟩ ⟨hb, hc⟩ ⟨b', c'⟩ ⟨hb', hc'⟩ h
  have h1 := congrArg (Multiset.filter (· < d)) h
  rw [filter_glue hb hc, filter_glue hb' hc'] at h1
  obtain rfl : b = b' := perfectPartitionOfFactorization_inj hb.1 hb'.1 h1
  have h2 := Multiset.map_injective (fun x y h => Nat.eq_of_mul_eq_mul_left hd h)
    (add_left_cancel h)
  rw [show c = c' from perfectPartitionOfFactorization_inj hc.1 hc'.1 h2]

/-! ### Counting the factorizations -/

/-- Among the ordered factorizations of `2 * d`, `d ≥ 2`, one has a single factor and as many as
there are ordered factorizations of `d` end with `2`. -/
private theorem ncard_lowFactorizations {d : ℕ} (hd : 2 ≤ d) :
    ((lowFactorizations d).ncard : ℤ) =
      (orderedFactorizationCount (2 * d) : ℤ) - 1 - orderedFactorizationCount d := by
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_factorizations (2 * d)
  obtain ⟨hfin', hcard'⟩ := finite_and_ncard_factorizations d
  have hinj : Function.Injective fun b : List ℕ => b ++ [2] := fun b b' h =>
    List.append_cancel_right h
  have hsub : insert [2 * d] ((· ++ [2]) '' {b : List ℕ | (∀ a ∈ b, 2 ≤ a) ∧ b.prod = d}) ⊆
      {b : List ℕ | (∀ a ∈ b, 2 ≤ a) ∧ b.prod = 2 * d} := by
    rintro b (rfl | ⟨b, ⟨hb, hbd⟩, rfl⟩)
    · exact ⟨by simp; omega, by simp⟩
    · refine ⟨fun a ha => ?_, by simp [hbd, mul_comm]⟩
      rcases List.mem_append.mp ha with ha | ha
      · exact hb a ha
      · exact (List.mem_singleton.mp ha).ge
  have hnot : [2 * d] ∉ (· ++ [2]) '' {b : List ℕ | (∀ a ∈ b, 2 ≤ a) ∧ b.prod = d} := by
    rintro ⟨b, ⟨-, hbd⟩, hb⟩
    obtain rfl : b = [] := by simpa using congrArg List.length hb
    rw [List.prod_nil] at hbd
    omega
  have h1 := Set.ncard_sdiff_add_ncard_of_subset hsub hfin
  rw [Set.ncard_insert_of_notMem hnot (hfin'.image _), Set.ncard_image_of_injective _ hinj, hcard,
    hcard'] at h1
  rw [show lowFactorizations d = {b : List ℕ | (∀ a ∈ b, 2 ≤ a) ∧ b.prod = 2 * d} \
      insert [2 * d] ((· ++ [2]) '' {b : List ℕ | (∀ a ∈ b, 2 ≤ a) ∧ b.prod = d}) from ?_]
  · omega
  ext b
  constructor
  · rintro ⟨hb, hbd, hlen, hlast⟩
    refine ⟨⟨hb, hbd⟩, ?_⟩
    rintro (rfl | ⟨b, -, rfl⟩)
    · simp at hlen
    · simpa using hlast 2 (by simp)
  · rintro ⟨⟨hb, hbd⟩, hnot⟩
    refine ⟨hb, hbd, ?_, fun x hx => ?_⟩
    · by_contra hlen
      match b, hlen with
      | [], _ => rw [List.prod_nil] at hbd; omega
      | [x], _ =>
        rw [List.prod_singleton] at hbd
        exact hnot (Or.inl (by rw [hbd]))
      | _ :: _ :: _, h => simp at h
    · obtain ⟨b', rfl⟩ := List.getLast?_eq_some_iff.mp hx
      refine lt_of_le_of_ne (hb x (by simp)) fun h =>
        hnot (Or.inr ⟨b', ⟨fun a ha => hb a (List.mem_append.mpr (Or.inl ha)), ?_⟩, by simp [h]⟩)
      rw [List.prod_append, List.prod_singleton, ← h] at hbd
      omega

/-- Let `d > 0` and `C ≥ 2`. Then `highFactorizations d (d * C)` consists of the ordered
factorizations of `C` that do not begin with `2`. Those that begin with `2` correspond to the
ordered factorizations of `C / 2` if `C` is even, and there are none otherwise. -/
private theorem ncard_highFactorizations {d C : ℕ} (hd : 0 < d) (hC : 2 ≤ C) :
    ((highFactorizations d (d * C)).ncard : ℤ) = (orderedFactorizationCount C : ℤ) -
      if 2 ∣ C then (orderedFactorizationCount (C / 2) : ℤ) else 0 := by
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_factorizations C
  have hsub : (2 :: ·) '' {c : List ℕ | (∀ a ∈ c, 2 ≤ a) ∧ 2 * c.prod = C} ⊆
      {c : List ℕ | (∀ a ∈ c, 2 ≤ a) ∧ c.prod = C} := by
    rintro _ ⟨c, ⟨hc, hcC⟩, rfl⟩
    exact ⟨by simpa using hc, by simpa using hcC⟩
  have h1 := Set.ncard_sdiff_add_ncard_of_subset hsub hfin
  rw [Set.ncard_image_of_injective _ List.cons_injective, hcard] at h1
  have h2 : {c : List ℕ | (∀ a ∈ c, 2 ≤ a) ∧ 2 * c.prod = C}.ncard =
      if 2 ∣ C then orderedFactorizationCount (C / 2) else 0 := by
    split_ifs with h
    · rw [← (finite_and_ncard_factorizations (C / 2)).2]
      congr 1
      ext c
      exact and_congr_right fun _ => by omega
    · rw [show {c : List ℕ | (∀ a ∈ c, 2 ≤ a) ∧ 2 * c.prod = C} = ∅ from
        Set.eq_empty_of_forall_notMem fun c hc => h ⟨c.prod, hc.2.symm⟩, Set.ncard_empty]
  rw [show highFactorizations d (d * C) = {c : List ℕ | (∀ a ∈ c, 2 ≤ a) ∧ c.prod = C} \
      (2 :: ·) '' {c : List ℕ | (∀ a ∈ c, 2 ≤ a) ∧ 2 * c.prod = C} from ?_]
  · rw [h2] at h1
    split_ifs at h1 ⊢ <;> omega
  ext c
  constructor
  · rintro ⟨hc, hcC, -, hhead⟩
    refine ⟨⟨hc, Nat.eq_of_mul_eq_mul_left hd hcC⟩, ?_⟩
    rintro ⟨c, -, rfl⟩
    simpa using hhead 2 (by simp)
  · rintro ⟨⟨hc, hcC⟩, hnot⟩
    refine ⟨hc, by rw [hcC], ?_, fun x hx => ?_⟩
    · rintro rfl
      rw [List.prod_nil] at hcC
      omega
    · obtain ⟨c', rfl⟩ := List.head?_eq_some_iff.mp hx
      refine lt_of_le_of_ne (hc x (by simp)) fun h =>
        hnot ⟨c', ⟨fun a ha => hc a (List.mem_cons_of_mem x ha), ?_⟩, by simp [h]⟩
      rw [h, ← hcC, List.prod_cons]

end typeBDoublePerfect_ncard

open typeBDoublePerfect_ncard

/-- **Number of Type-B double-perfect partitions.** Let $f(n)$ be the number of ordered
factorizations of $n$ into factors greater than $1$. Let $r \ge 1$ and $N \ge 3r + 4$, that is,
$1 \le r \le \lfloor (N-4)/3 \rfloor$, and put $M = 2(r+1)$ and $c = f(M) - 1 - f(r+1)$. The
number $e_r(N)$ of Type-B double-perfect partitions of $N$ of order $r$, that is, of
double-perfect partitions of $N$ of order $r$ that are not of Type A, is
$c\,(f((N-r)/(r+1)) - f((N-r)/M))$ if $N \equiv r \pmod M$, $c\, f((N-r)/(r+1))$ if
$N \equiv -1 \pmod M$, and $0$ otherwise.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Theorem 6, display (27) (`integers-2025-A109-thm-6`). -/
public theorem typeBDoublePerfect_ncard (r N : ℕ) (hr : 1 ≤ r) (hN : 3 * r + 4 ≤ N) :
    ({l | IsDoublePerfectOfOrder r N l ∧ ¬ IsTypeADoublePerfect r N l}.ncard : ℤ) =
      if N % (2 * (r + 1)) = r then
        ((orderedFactorizationCount (2 * (r + 1)) : ℤ) - 1 - orderedFactorizationCount (r + 1)) *
          ((orderedFactorizationCount ((N - r) / (r + 1)) : ℤ) -
            orderedFactorizationCount ((N - r) / (2 * (r + 1))))
      else if N % (2 * (r + 1)) = 2 * (r + 1) - 1 then
        ((orderedFactorizationCount (2 * (r + 1)) : ℤ) - 1 - orderedFactorizationCount (r + 1)) *
          orderedFactorizationCount ((N - r) / (r + 1))
      else 0 := by
  rw [typeB_eq_image hr (by omega), (injOn_glue r.succ_pos _).ncard_image, Set.ncard_prod,
    Nat.cast_mul, ncard_lowFactorizations (by omega)]
  by_cases hdvd : r + 1 ∣ N - r
  · -- `N - r = (r + 1) C`; the two residues are the two parities of `C`.
    obtain ⟨C, hC⟩ := hdvd
    have hC2 : 2 ≤ C := by
      by_contra! h
      have := Nat.mul_le_mul_left (r + 1) (Nat.le_of_lt_succ h)
      omega
    rw [hC, ncard_highFactorizations r.succ_pos hC2, Nat.mul_div_cancel_left C r.succ_pos,
      mul_comm 2 (r + 1), Nat.mul_div_mul_left C 2 r.succ_pos]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' C
    · have hmod : N % ((r + 1) * 2) = r := by
        rw [show N = r + (r + 1) * 2 * k by rw [mul_assoc]; omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_left hmod, ite_eq_left (Dvd.intro k rfl)]
    · have h : (r + 1) * (2 * k + 1) = (r + 1) * 2 * k + (r + 1) := by ring
      have hmod : N % ((r + 1) * 2) = (r + 1) * 2 - 1 := by
        rw [show N = (r + 1) * 2 - 1 + (r + 1) * 2 * k by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_right (show ¬ N % ((r + 1) * 2) = r by omega), ite_eq_left hmod,
        ite_eq_right (show ¬ 2 ∣ 2 * k + 1 by omega), sub_zero]
  · -- Both residues would make `N - r` a multiple of `r + 1`.
    have hempty : highFactorizations (r + 1) (N - r) = ∅ :=
      Set.eq_empty_of_forall_notMem fun c hc => hdvd ⟨c.prod, hc.2.1.symm⟩
    have h1 := Nat.div_add_mod N (2 * (r + 1))
    rw [hempty, Set.ncard_empty, Nat.cast_zero, mul_zero, ite_eq_right, ite_eq_right]
    · intro h
      refine hdvd ⟨2 * (N / (2 * (r + 1))) + 1, ?_⟩
      have : (r + 1) * (2 * (N / (2 * (r + 1))) + 1) =
        2 * (r + 1) * (N / (2 * (r + 1))) + (r + 1) := by ring
      omega
    · intro h
      refine hdvd ⟨2 * (N / (2 * (r + 1))), ?_⟩
      have : (r + 1) * (2 * (N / (2 * (r + 1)))) = 2 * (r + 1) * (N / (2 * (r + 1))) := by ring
      omega

end MetaMathlibExt
