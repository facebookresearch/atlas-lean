/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedMuller
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots

/-!
# Support size of a reduced polynomial on a finite field grid

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.4, Lemma 9.4.1 and Claims 9.4.2–3, pp. 178–181.
-/

public section

namespace Cslib.CodingTheory.ReedMuller

open Finset MvPolynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma fiber_bound {p : Polynomial F} (hp : p ≠ 0) :
    Fintype.card F - p.natDegree ≤ #{x | p.eval x ≠ 0} := by
  classical
  have hz : #{x | p.eval x = 0} ≤ p.natDegree := calc
    _ ≤ p.roots.toFinset.card := card_le_card fun x hx ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (mem_filter.mp hx).2)
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := Polynomial.card_roots' _
  have h := card_filter_add_card_filter_not (s := univ) (fun x ↦ p.eval x = 0)
  rw [card_univ] at h
  change #{x | p.eval x = 0} + #{x | p.eval x ≠ 0} = Fintype.card F at h
  exact Nat.sub_le_iff_le_add.mpr (by simpa [← h, Nat.add_comm] using hz)

private lemma supported_product : ∀ {m : ℕ} (p : MvPolynomial (Fin m) F), p ≠ 0 →
    ∃ d ∈ p.support, (∏ i, (Fintype.card F - d i)) ≤ #{x | eval x p ≠ 0}
  | 0, p, hp => by
    obtain ⟨d, hd⟩ := support_nonempty.mpr hp
    refine ⟨d, hd, ?_⟩
    have hc : p.coeff 0 ≠ 0 := fun h ↦ hp (p.eq_C_of_isEmpty.trans (by rw [h, map_zero]))
    have he (x : Fin 0 → F) : eval x p ≠ 0 := by rwa [p.eq_C_of_isEmpty, eval_C]
    simp [he]
  | m + 1, p, hp => by
    classical
    let P := finSuccEquiv F m p
    have hn : P ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hp
    obtain ⟨d, hd, hind⟩ := supported_product P.leadingCoeff
      (Polynomial.leadingCoeff_ne_zero.mpr hn)
    let k := P.natDegree
    have hj : Finsupp.cons k d ∈ p.support := mem_support_coeff_finSuccEquiv.mp hd
    refine ⟨_, hj, ?_⟩
    have hcount : #{x | eval x p ≠ 0} = ∑ y : Fin m → F, #{a : F | eval (Fin.cons a y) p ≠ 0} := by
      simp only [card_filter]
      rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ F)).sum_comp, Fintype.sum_prod_type_right]
      rfl
    rw [Fin.prod_univ_succ, Finsupp.cons_zero, hcount]
    simp only [Finsupp.cons_succ]
    refine (Nat.mul_le_mul_left _ hind).trans ?_
    rw [card_filter, mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    by_cases hy : eval y P.leadingCoeff = 0
    · simp [hy]
    · rw [ite_eq_left hy, mul_one]
      let h := P.map (eval y)
      have hdeg : h.natDegree = k := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hy
      have hh : h ≠ 0 := by
        intro he
        apply hy
        change eval y (P.coeff k) = 0
        rw [← Polynomial.coeff_map, show P.map (eval y) = 0 from he, Polynomial.coeff_zero]
      simpa only [hdeg, eval_eq_eval_mv_eval', P, h] using fiber_bound hh

private lemma no_carry {q t b : ℕ} (ht : t < q - 1) (hb : b ≤ t) :
    (q - t) * q ≤ (q - b) * (q - (t - b)) := by
  have hbq : b ≤ q := by omega
  have htq : t ≤ q := by omega
  have htbq : t - b ≤ q := by omega
  zify [hbq, htq, htbq, hb]
  nlinarith [show 0 ≤ (b : ℤ) * (t - b) by exact mul_nonneg (by positivity) (by omega)]

private lemma carry {q t b : ℕ} (hb : b < q) (ht : t < b) :
    q - t ≤ (q - b) * (q - (q - 1 + t - b)) := by
  have hq : 1 ≤ q := by omega
  have htq : t ≤ q := by omega
  have hbt : b ≤ q - 1 + t := by omega
  have hu : q - 1 + t - b ≤ q := by omega
  zify [htq, hb.le, hq, hbt, hu]
  nlinarith [show 0 ≤ ((q : ℤ) - b - 1) * (b - t) by apply mul_nonneg <;> omega]

-- The denominators are cleared so the induction also covers budgets saturating a tail.
private lemma product_bound {q : ℕ} (hq : 1 < q) : ∀ {m : ℕ} (d : Fin m → ℕ) (s t : ℕ),
    t < q - 1 → (∀ i, d i < q) → (∑ i, d i) ≤ s * (q - 1) + t →
      (q - t) * q ^ m ≤ (∏ i, (q - d i)) * q ^ (s + 1)
  | 0, _, s, t, _, _, _ => by
    simp only [pow_zero, mul_one, Finset.prod_empty, univ_eq_empty, one_mul]
    have h := Nat.pow_le_pow_right (by omega : 0 < q) (show 1 ≤ s + 1 by omega)
    exact (Nat.sub_le q t).trans (by simpa using h)
  | m + 1, d, s, t, ht, hb, hsum => by
    let b := d 0
    let tail := fun i : Fin m ↦ d i.succ
    have hbt : b < q := hb 0
    rw [Fin.sum_univ_succ] at hsum
    change b + ∑ i, tail i ≤ _ at hsum
    rw [Fin.prod_univ_succ, pow_succ q m]
    change (q - t) * (q ^ m * q) ≤ ((q - b) * (∏ i, (q - tail i))) * q ^ (s + 1)
    by_cases h : b ≤ t
    · have hi := product_bound hq tail s (t - b) (by omega) (fun i ↦ hb i.succ) (by omega)
      calc _ = ((q - t) * q) * q ^ m := by ring
           _ ≤ ((q - b) * (q - (t - b))) * q ^ m := Nat.mul_le_mul_right _ (no_carry ht h)
           _ = (q - b) * ((q - (t - b)) * q ^ m) := by ring
           _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (q - b) hi
    · obtain ⟨s', rfl⟩ : ∃ v, s = v + 1 := Nat.exists_eq_succ_of_ne_zero (by
        rintro rfl; simp at hsum; omega)
      rw [Nat.succ_mul] at hsum
      let u := q - 1 + t - b
      have hi := product_bound hq tail s' u (by dsimp [u]; omega)
        (fun i ↦ hb i.succ) (by dsimp [u]; omega)
      calc _ = (q - t) * q ^ m * q := by ring
           _ ≤ ((q - b) * (q - u)) * q ^ m * q := Nat.mul_le_mul_right _
             (Nat.mul_le_mul_right _ (carry hbt (by omega : t < b)))
           _ = (q - b) * ((q - u) * q ^ m) * q := by ring
           _ ≤ (q - b) * ((∏ i, (q - tail i)) * q ^ (s'+1)) * q := Nat.mul_le_mul_right _
             (Nat.mul_le_mul_left _ hi)
           _ = _ := by rw [pow_succ q (s'+1)]; ring

/-- **Support on a finite-field grid.** Let $f$ be nonzero in $m$ variables over a field of
size $q$. Suppose every individual degree is below $q$. Take natural $s,t$, put
$u=\max\{q-1,0\}$, and assume $t<u$ and $r=su+t<mu$. If $f$ has total degree at most $r$, its
value is nonzero on at least $\max\{q-t,0\}q^{\max\{m-s-1,0\}}$ inputs of the full grid.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.4, Lemma 9.4.1 and Claim 9.4.2, pp. 178–180. -/
theorem card_nonzero_eval_ge {m s t : ℕ} (f : MvPolynomial (Fin m) F) (hf : f ≠ 0)
    (hred : ∀ i, f.degreeOf i < Fintype.card F) (ht : t < Fintype.card F - 1)
    (hr : s * (Fintype.card F - 1) + t < m * (Fintype.card F - 1))
    (hdeg : f.totalDegree ≤ s * (Fintype.card F - 1) + t) :
    (Fintype.card F - t) * Fintype.card F ^ (m - s - 1) ≤ #{x | eval x f ≠ 0} := by
  obtain ⟨d, hd, h⟩ := supported_product f hf
  apply le_trans _ h
  let q := Fintype.card F
  change s * (q - 1) + t < m * (q - 1) at hr
  have hs : s < m := Nat.lt_of_mul_lt_mul_right (by omega : s * (q - 1) < m * (q - 1))
  have hsum := (le_totalDegree hd).trans hdeg
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsum
  have hprod := product_bound (q := q) Fintype.one_lt_card (fun i ↦ d i) s t ht
    (fun i ↦ (monomial_le_degreeOf i hd).trans_lt (hred i)) hsum
  refine Nat.le_of_mul_le_mul_right (c := q ^ (s + 1)) ?_ (pow_pos Fintype.card_pos _)
  calc (q - t) * q ^ (m - s - 1) * q ^ (s + 1) = (q - t) * q ^ m := by
         rw [Nat.mul_assoc, ← pow_add, show m - s - 1 + (s + 1) = m by omega]
       _ ≤ _ := hprod

/-- **Real-exponent comparison.** For natural $q\ge2$, $s<m$ and $0\le t<q-1$, put
$r=s(q-1)+t$. The real power $q^{m-r/(q-1)}$ does not exceed the integer
$\max\{q-t,0\}q^{\max\{m-s-1,0\}}$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.4, Claim 9.4.3, pp. 180–181. -/
theorem rpow_le_grid_bound {q m s t : ℕ} (hq : 1 < q) (hs : s < m) (ht : t < q - 1) :
    (q : ℝ) ^ ((m : ℝ) - ((s : ℝ) * (q - 1) + t)/(q - 1)) ≤ ((q - t) * q ^ (m - s - 1) : ℕ) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have ht' : (t : ℝ) ≤ (q : ℝ) - 1 := by
    have hx : (t : ℝ) + 1 ≤ q := by exact_mod_cast (by omega : t + 1 ≤ q)
    linarith
  let u := (t : ℝ) / (q - 1)
  have hu : 0 ≤ u := div_nonneg (by positivity) (by linarith)
  have hu' : u ≤ 1 := (div_le_one (by linarith : 0 < (q : ℝ) - 1)).mpr ht'
  have h := Real.geom_mean_le_arith_mean2_weighted (p₁ := (q : ℝ)) (p₂ := 1)
    (sub_nonneg.mpr hu') hu hq0.le zero_le_one (sub_add_cancel _ _)
  rw [Real.one_rpow, mul_one, mul_one] at h
  have hx : (1 - u) * (q : ℝ) + u = q - t := by dsimp [u]; field_simp; ring
  rw [hx] at h
  have he : (m : ℝ) - ((s : ℝ) * (q - 1) + t)/(q - 1) = ((m - s - 1 : ℕ) : ℝ) + (1 - u) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m - s), Nat.cast_sub hs.le, Nat.cast_one]
    dsimp [u]; field_simp; ring
  rw [he, Real.rpow_add hq0, Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (by omega : t ≤ q)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left h (pow_nonneg hq0.le (m - s - 1))

private lemma grid_factors {m : ℕ} (S : Fin m → Finset F) :
    let p : MvPolynomial (Fin m) F := ∏ i, ∏ a ∈ S i, (X i - C a)
    p.totalDegree ≤ ∑ i, (S i).card ∧ (∀ i, p.degreeOf i ≤ (S i).card) ∧
      #{x | eval x p ≠ 0} = ∏ i, (Fintype.card F - (S i).card) := by
  classical
  intro p
  refine ⟨(totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ ↦ ?_), fun j ↦
    (degreeOf_prod_le j _ _).trans ?_, ?_⟩
  · exact (totalDegree_finsetProd _ _).trans ((sum_le_sum (fun a (_ : a ∈ S i) ↦
      (totalDegree_sub_C_le (X i) a).trans_eq (totalDegree_X i))).trans_eq (by simp))
  · calc _ ≤ ∑ i, ∑ _a ∈ S i, (if j = i then 1 else 0) := by
           refine sum_le_sum fun i _ ↦ (degreeOf_prod_le j _ _).trans (sum_le_sum fun a _ ↦ ?_)
           simpa only [degreeOf_C, degreeOf_X, max_eq_left (Nat.zero_le _)] using
             degreeOf_sub_le j (X i) (C a)
         _ = _ := by simp
  · have hset : (univ.filter fun x ↦ eval x p ≠ 0) = Fintype.piFinset (fun i ↦ (S i)ᶜ) := by
      ext x
      simp [p, Fintype.mem_piFinset, Finset.prod_ne_zero_iff, sub_ne_zero]
    rw [hset, Fintype.card_piFinset]
    exact prod_congr rfl fun i _ ↦ card_compl (S i)

/-- **Attainment of the support bound.** Over a field with $q$ elements, fix natural $m,s,t$
and set $u=\max\{q-1,0\}$. If $t<u$ and $r=su+t<mu$, some nonzero polynomial in $m$ variables
has total degree at most $r$, each individual degree below $q$, and exactly
$\max\{q-t,0\}q^{\max\{m-s-1,0\}}$ nonzero values on the grid of all inputs.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.4, tightness remark following Lemma 9.4.1, p. 178. -/
theorem exists_reduced_eval_at_bound {m s t : ℕ} (ht : t < Fintype.card F - 1)
    (hr : s * (Fintype.card F - 1) + t < m * (Fintype.card F - 1)) :
    ∃ f : MvPolynomial (Fin m) F, f ≠ 0 ∧ (∀ i, f.degreeOf i < Fintype.card F) ∧
      f.totalDegree ≤ s * (Fintype.card F - 1) + t ∧
        #{x | eval x f ≠ 0} = (Fintype.card F - t) * Fintype.card F ^ (m - s - 1) := by
  classical
  let q := Fintype.card F
  change s * (q - 1) + t < m * (q - 1) at hr
  change t < q - 1 at ht
  have hs := Nat.lt_of_mul_lt_mul_right (by omega : s * (q - 1) < m * (q - 1))
  obtain ⟨l, rfl⟩ : ∃ l, m = s + (l + 1) := ⟨m - s - 1, by omega⟩
  obtain ⟨U, _, hU⟩ := Finset.exists_subset_card_eq (s := (univ : Finset F))
    (n := t) (by rw [card_univ]; change t ≤ q; omega)
  let S : Fin (s + (l + 1)) → Finset F := Fin.addCases (fun _ ↦ univ.erase 0)
    (Fin.cons U fun _ ↦ ∅)
  have hq : 0 < q := Fintype.card_pos
  have hcard (i) : (S i).card < q := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa [S, q] using (Fintype.card_pos : 0 < Fintype.card F)
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · simpa [S, hU] using (by omega : t < q)
      · simpa [S] using hq
  obtain ⟨hdeg, hind, hnum⟩ := grid_factors S
  let f : MvPolynomial (Fin (s + (l + 1))) F := ∏ i, ∏ a ∈ S i, (X i - C a)
  have hdeg' : f.totalDegree ≤ s * (q - 1) + t := by
    apply hdeg.trans
    rw [Fin.sum_univ_add, Fin.sum_univ_succ]
    simp [S, q, hU]
  have hcount : #{x | eval x f ≠ 0} = (q - t) * q ^ l := by
    rw [hnum, Fin.prod_univ_add, Fin.prod_univ_succ]
    simp [S, q, hU, show q - (q - 1) = 1 by omega]
  refine ⟨f, ?_, fun i ↦ (hind i).trans_lt (hcard i), hdeg', ?_⟩
  · intro hf
    rw [hf] at hcount
    simp at hcount
    have := Nat.mul_pos (by omega : 0 < q - t) (pow_pos hq l)
    omega
  · simpa only [show s + (l + 1) - s - 1 = l by omega] using hcount

end Cslib.CodingTheory.ReedMuller
