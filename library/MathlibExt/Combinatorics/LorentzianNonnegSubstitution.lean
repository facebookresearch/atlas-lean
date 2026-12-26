/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LorentzianPolynomials
import MathlibExt.Combinatorics.LorentzianDirectionalDerivative
import MathlibExt.Combinatorics.StableLorentzian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nonnegative linear substitutions of Lorentzian polynomials

The proof of `mem_L_comp_nonneg` is by induction on the degree. Substitution keeps the coefficients
nonnegative. Up to degree two the substituted polynomial is stable: constants and linear forms
directly, quadratic forms by the discriminant criterion on complex lines, extended by continuity to
directions that the matrix sends to the boundary. In degree at least three the support of the
substituted polynomial is the image of an M-convex set of matrix entry multiplicities under a
projection, hence M-convex, and the `j`-th partial derivative is the substitution of the directional
derivative `∑ i, A i j • ∂ i f`, which is Lorentzian by `mem_L_directional_derivative`.
-/

public section

namespace MathlibExt.Combinatorics.LorentzianToolboxWanted

open MvPolynomial Finsupp
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

section Helpers

variable {n m d : ℕ}

private lemma coeff_nonneg_of_mem {f : H n d} (hf : f ∈ L n d) : NN f.1 := by
  match d with
  | 0 | 1 | 2 => exact hf.2
  | d + 3 => exact hf.1.2

private noncomputable def substitution (A : Matrix (Fin n) (Fin m) ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin m) ℝ :=
  aeval fun i => ∑ j, A i j • (X j : MvPolynomial (Fin m) ℝ)

private lemma coeff_comp_nonneg (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (p : MvPolynomial (Fin n) ℝ) (hp : NN p) : NN (substitution A p) := by
  classical
  have hrow (i : Fin n) : NN (∑ j, A i j • (X j : MvPolynomial (Fin m) ℝ)) := by
    intro a
    rw [coeff_sum]
    apply Finset.sum_nonneg
    intro j _
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_X]
    split_ifs <;> simp [hA]
  have hmul (p q : MvPolynomial (Fin m) ℝ) (hp : NN p) (hq : NN q) :
      NN (p * q) := by
    intro a
    rw [coeff_mul]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hp b.1) (hq b.2)
  intro a
  rw [p.as_sum, map_sum, coeff_sum]
  apply Finset.sum_nonneg
  intro b _
  rw [substitution, aeval_monomial]
  have hprod (s : Finset (Fin n)) :
      NN (∏ i ∈ s, (∑ j, A i j • (X j : MvPolynomial (Fin m) ℝ)) ^ b i) := by
    induction s using Finset.induction_on with
    | empty =>
      intro c
      simp only [Finset.prod_empty, coeff_one]
      split_ifs <;> norm_num
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      apply hmul _ _ _ ih
      induction b i with
      | zero =>
        intro c
        simp only [pow_zero, coeff_one]
        split_ifs <;> norm_num
      | succ k ih =>
        rw [pow_succ]
        exact hmul _ _ ih (hrow i)
  rw [algebraMap_eq, coeff_C_mul]
  exact mul_nonneg (hp b) (hprod b.support a)

private lemma pderiv_comp (A : Matrix (Fin n) (Fin m) ℝ)
    (p : MvPolynomial (Fin n) ℝ) (j : Fin m) :
    pderiv j (substitution A p) =
      substitution A (∑ i, A i j • pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [substitution]
  | add p q hp hq =>
    simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : pderiv j (substitution A (X i)) = C (A i j) := by
      simp [substitution, pderiv_X, Pi.single_apply, Algebra.smul_def]
    have hsum : (∑ k, A k j • pderiv k (p * X i)) =
        (∑ k, A k j • pderiv k p) * X i + C (A i j) * p := by
      simp only [pderiv_mul, smul_add, smul_mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      simp [pderiv_X, Pi.single_apply, mul_ite, Algebra.smul_def, mul_comm]
    rw [map_mul, pderiv_mul, hp, hX, hsum, map_add, map_mul, map_mul]
    rw [show substitution A (C (A i j)) = C (A i j) by simp [substitution]]
    ac_rfl

private lemma project_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (a : ι →₀ ℕ) (k : κ) :
    a.mapDomain f k = ∑ i : ι, if f i = k then a i else 0 := by
  rw [mapDomain_apply, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _]
  · simp [single_apply, eq_comm]
  · simp

private lemma project_exchange {ι κ : Type*} (f : ι → κ) (a : ι →₀ ℕ)
    {i j : ι} (hi : 0 < a i) :
    (a - single i 1 + single j 1).mapDomain f =
      a.mapDomain f - single (f i) 1 + single (f j) 1 := by
  classical
  have h : a - single i 1 + single i 1 = a :=
    tsub_add_cancel_of_le (single_le_iff.mpr hi)
  have hp := congrArg (mapDomain f) h
  rw [mapDomain_add, mapDomain_single] at hp
  rw [mapDomain_add, mapDomain_single, ← hp, add_tsub_cancel_right]

-- Move an excess unit between fibers until it reaches a deficient fiber. Each exchange
-- decreases the total coordinate excess of the current lift over the fixed target lift.
private lemma project_mconvex {ι κ : Type*} [Finite ι] (f : ι → κ)
    {J : Set (ι →₀ ℕ)} (hJ : MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex J) :
    MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex (mapDomain f '' J) := by
  classical
  let := Fintype.ofFinite ι
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ k hk
  let u : κ →₀ ℕ := a.mapDomain f
  let v : κ →₀ ℕ := b.mapDomain f
  have hku : single k 1 ≤ u := single_le_iff.mpr (by dsimp [u, v] at hk ⊢; omega)
  have hstep (r : κ) (hr : v r ≤ u r) :
      v r < ((u - single k 1 + single r 1 : κ →₀ ℕ)) r := by
    by_cases h : k = r
    · subst r
      rwa [tsub_add_cancel_of_le hku]
    · simp [Finsupp.add_apply, Finsupp.tsub_apply, h]
      omega
  let dist (c : ι →₀ ℕ) := ∑ t : ι, (c t - b t)
  have aux (l : ℕ) (c : ι →₀ ℕ) (r : κ) (hc : c ∈ J)
      (hcr : c.mapDomain f = u - single k 1 + single r 1) (hl : dist c = l) :
      ∃ s, u s < v s ∧ u - single k 1 + single s 1 ∈ mapDomain f '' J := by
    induction l using Nat.strong_induction_on generalizing c r with
    | ind l ih =>
      by_cases hr : u r < v r
      · exact ⟨r, hr, c, hc, hcr⟩
      have hsum : v r < c.mapDomain f r := hcr ▸ hstep r (le_of_not_gt hr)
      change b.mapDomain f r < c.mapDomain f r at hsum
      simp only [project_apply] at hsum
      have he : ∃ i : ι, f i = r ∧ b i < c i := by
        by_contra! h
        exact (not_lt_of_ge (Finset.sum_le_sum fun i _ => by
          by_cases hf : f i = r
          · simpa [hf] using h i hf
          · simp [hf])) hsum
      obtain ⟨i, hi, hic⟩ := he
      obtain ⟨j, hj, hc'⟩ := hJ c hc b hb i hic
      have hij : i ≠ j := by rintro rfl; omega
      let c' := c - single i 1 + single j 1
      have hproj : c'.mapDomain f = u - single k 1 + single (f j) 1 := by
        rw [project_exchange f c (by omega), hcr, hi, add_tsub_cancel_right]
      have hd : dist c' < dist c := by
        unfold dist
        refine Finset.sum_lt_sum (fun t _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · by_cases hti : i = t
          · subst t
            simp [c', Finsupp.add_apply, Finsupp.tsub_apply, Ne.symm hij]
            omega
          · by_cases htj : j = t
            · subst t
              simp [c', Finsupp.add_apply, Finsupp.tsub_apply, hij]
              omega
            · simp [c', Finsupp.add_apply, Finsupp.tsub_apply, hti, htj]
        · simp [c', Finsupp.add_apply, Finsupp.tsub_apply, Ne.symm hij]
          omega
      exact ih (dist c') (hd.trans_eq hl) c' (f j) hc' hproj rfl
  exact aux (dist a) a k ha (tsub_add_cancel_of_le hku).symm rfl

private lemma lift_mconvex {ι κ : Type*} [Finite ι] (f : ι → κ)
    {J : Set (κ →₀ ℕ)} (hJ : MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex J) :
    MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex (mapDomain f ⁻¹' J) := by
  classical
  let := Fintype.ofFinite ι
  intro a ha b hb i hi
  have find (k : κ) (hk : a.mapDomain f k ≤ b.mapDomain f k)
      (hstrict : (a.mapDomain f k < b.mapDomain f k) ∨ f i = k) :
      ∃ j, f j = k ∧ a j < b j := by
    by_contra! h
    simp only [project_apply] at hk hstrict
    have le : ∀ t : ι, (if f t = k then b t else 0) ≤ (if f t = k then a t else 0) := by
      intro t
      by_cases ht : f t = k
      · simpa [ht] using h t ht
      · simp [ht]
    rcases hstrict with hlt | heq
    · exact (not_lt_of_ge (Finset.sum_le_sum fun t _ => le t)) hlt
    · exact (not_lt_of_ge hk) (Finset.sum_lt_sum (fun t _ => le t)
        ⟨i, Finset.mem_univ i, by simpa [heq] using hi⟩)
  by_cases h : a.mapDomain f (f i) ≤ b.mapDomain f (f i)
  · obtain ⟨j, hj, hjlt⟩ := find (f i) h (Or.inr rfl)
    refine ⟨j, hjlt, ?_⟩
    change (a - single i 1 + single j 1).mapDomain f ∈ J
    rwa [project_exchange f a (by omega), hj, tsub_add_cancel_of_le]
    exact single_le_iff.mpr (by
      have hm := mapDomain_support_of_subsingletonAddUnits (f := f) (x := a)
      have ha' : i ∈ a.support := Finsupp.mem_support_iff.mpr (by omega)
      have hfi : f i ∈ (a.mapDomain f).support := by rw [hm]; exact Finset.mem_image_of_mem f ha'
      have := Finsupp.mem_support_iff.mp hfi
      omega)
  · obtain ⟨k, hk, hex⟩ := hJ _ ha _ hb (f i) (lt_of_not_ge h)
    obtain ⟨j, hj, hjlt⟩ := find k hk.le (Or.inl hk)
    refine ⟨j, hjlt, ?_⟩
    change (a - single i 1 + single j 1).mapDomain f ∈ J
    rwa [project_exchange f a (by omega), hj]

private lemma mem_support_pos {ι : Type*} {p : MvPolynomial ι ℝ}
    (h : ∀ a, 0 ≤ p.coeff a) (a : ι →₀ ℕ) :
    a ∈ p.support ↔ 0 < p.coeff a :=
  MvPolynomial.mem_support_iff.trans (h a).lt_iff_ne'.symm

private lemma support_mul {ι : Type*} (p q : MvPolynomial ι ℝ)
    (hp : ∀ a, 0 ≤ p.coeff a) (hq : ∀ a, 0 ≤ q.coeff a) (a : ι →₀ ℕ) :
    a ∈ (p * q).support ↔
      ∃ b ∈ p.support, ∃ c ∈ q.support, b + c = a := by
  classical
  have hnn (a : ι →₀ ℕ) : 0 ≤ (p * q).coeff a := by
    rw [coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)
  rw [mem_support_pos hnn, coeff_mul, Finset.sum_pos_iff_of_nonneg
    (fun x _ => mul_nonneg (hp x.1) (hq x.2))]
  constructor
  · rintro ⟨⟨b, c⟩, hbc, hpos⟩
    exact ⟨b, (mem_support_pos hp b).mpr (pos_of_mul_pos_left hpos (hq c)),
      c, (mem_support_pos hq c).mpr (pos_of_mul_pos_right hpos (hp b)),
      Finset.mem_antidiagonal.mp hbc⟩
  · rintro ⟨b, hb, c, hc, rfl⟩
    exact ⟨(b, c), Finset.mem_antidiagonal.mpr rfl,
      mul_pos ((mem_support_pos hp b).mp hb) ((mem_support_pos hq c).mp hc)⟩

private abbrev Edge {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :=
  {e : Fin n × Fin m // 0 < A e.1 e.2}

private lemma support_row (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (i : Fin n) (c : Fin m →₀ ℕ) :
    c ∈ (substitution A (X i)).support ↔ ∃ e : Edge A, e.1.1 = i ∧ c = single e.1.2 1 := by
  classical
  have hX : NN (X i : MvPolynomial (Fin n) ℝ) := by
    intro b
    rw [coeff_X]
    split_ifs <;> norm_num
  rw [mem_support_pos (coeff_comp_nonneg A hA _ hX)]
  simp only [substitution, aeval_X, coeff_sum, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_X]
  rw [Finset.sum_pos_iff_of_nonneg (fun j _ => mul_nonneg (hA i j) (by split_ifs <;> norm_num))]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    split_ifs at hj with h
    · exact ⟨⟨(i, j), by simpa using hj⟩, rfl, by simpa [eq_comm] using h⟩
    · simp at hj
  · rintro ⟨⟨⟨i', j⟩, hj⟩, rfl, rfl⟩
    exact ⟨j, by simpa using hj⟩

-- A term of the substituted monomial chooses one positive matrix entry for each factor.
-- Its input and output exponents are the two projections of those multiplicities.
private lemma support_substituted_monomial (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (b : Fin n →₀ ℕ) (c : Fin m →₀ ℕ) :
    c ∈ (substitution A (monomial b 1)).support ↔
      ∃ e : Edge A →₀ ℕ, e.mapDomain (fun t => t.1.1) = b ∧
        e.mapDomain (fun t => t.1.2) = c := by
  classical
  have hn (b : Fin n →₀ ℕ) : NN (substitution A (monomial b 1)) := by
    apply coeff_comp_nonneg A hA
    intro a
    rw [coeff_monomial]
    split_ifs <;> norm_num
  obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective b
  induction s using Multiset.induction_on generalizing c with
  | empty =>
    simp only [Multiset.toFinsupp_zero, ← C_apply, map_one, support_one, Finset.mem_singleton,
      mapDomain_apply_eq_zero_iff_of_subsingletonAddUnits]
    constructor
    · rintro rfl
      exact ⟨0, rfl, mapDomain_zero⟩
    · rintro ⟨_, rfl, h⟩
      simpa only [mapDomain_zero, eq_comm] using h
  | cons i s ih =>
    rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton, add_comm,
      monomial_add_single, pow_one, map_mul, support_mul _ _ (hn _) (by
        simpa [← X_pow_eq_monomial] using hn (single i 1))]
    constructor
    · rintro ⟨b, hb, c, hc, rfl⟩
      obtain ⟨e, he, he'⟩ := (ih _).1 hb
      obtain ⟨t, ht, rfl⟩ := (support_row A hA i c).1 hc
      exact ⟨e + single t 1, by simp [mapDomain_add, mapDomain_single, he, ht],
        by simp [mapDomain_add, mapDomain_single, he']⟩
    · rintro ⟨e, he, rfl⟩
      have hi : i ∈ (e.mapDomain (fun t => t.1.1)).support := by
        rw [he, Finsupp.mem_support_iff, Finsupp.add_apply, single_eq_same]
        omega
      rw [mapDomain_support_of_subsingletonAddUnits] at hi
      obtain ⟨t, ht, hti⟩ := Finset.mem_image.mp hi
      let r := e - single t 1
      have her : r + single t 1 = e := tsub_add_cancel_of_le (single_le_iff.mpr (by
        have := Finsupp.mem_support_iff.mp ht
        omega))
      have hrow : r.mapDomain (fun t => t.1.1) = s.toFinsupp := by
        have h := congrArg (mapDomain (fun t : Edge A => t.1.1)) her
        rw [mapDomain_add, mapDomain_single, hti, he] at h
        exact add_right_cancel h
      refine ⟨_, (ih _).2 ⟨r, hrow, rfl⟩, _, (support_row A hA i _).2 ⟨t, hti, rfl⟩, ?_⟩
      rw [← her, mapDomain_add, mapDomain_single]

private lemma support_comp (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (p : MvPolynomial (Fin n) ℝ) (hp : NN p) (c : Fin m →₀ ℕ) :
    c ∈ (substitution A p).support ↔
      ∃ e : Edge A →₀ ℕ, e.mapDomain (fun t => t.1.1) ∈ p.support ∧
        e.mapDomain (fun t => t.1.2) = c := by
  classical
  have hn (b : Fin n →₀ ℕ) : NN (substitution A (monomial b 1)) := by
    apply coeff_comp_nonneg A hA
    intro a
    rw [coeff_monomial]
    split_ifs <;> norm_num
  rw [mem_support_pos (coeff_comp_nonneg A hA _ hp)]
  conv_lhs => arg 2; arg 1; rw [p.as_sum]
  rw [map_sum, coeff_sum]
  have hm (b : Fin n →₀ ℕ) :
      (substitution A (monomial b (p.coeff b))).coeff c =
        p.coeff b * (substitution A (monomial b 1)).coeff c := by
    rw [show monomial b (p.coeff b) = p.coeff b • monomial b 1 by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  simp_rw [hm]
  rw [Finset.sum_pos_iff_of_nonneg (fun b _ => mul_nonneg (hp b) (hn b c))]
  constructor
  · rintro ⟨b, hb, hbpos⟩
    have hb' := (mem_support_pos (hn b) c).2 (pos_of_mul_pos_right hbpos (hp b))
    obtain ⟨e, he, hc⟩ := (support_substituted_monomial A hA b c).1 hb'
    exact ⟨e, he ▸ hb, hc⟩
  · rintro ⟨e, he, hc⟩
    let b := e.mapDomain (fun t => t.1.1)
    have hb : c ∈ (substitution A (monomial b 1)).support :=
      (support_substituted_monomial A hA b c).2 ⟨e, rfl, hc⟩
    exact ⟨b, he, mul_pos ((mem_support_pos hp b).1 he) ((mem_support_pos (hn b) c).1 hb)⟩

private lemma convex_comp (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (p : MvPolynomial (Fin n) ℝ) (hp : NN p)
    (hc : Matroid.MConvex.IsMConvex (p.support : Set (Fin n →₀ ℕ))) :
    Matroid.MConvex.IsMConvex ((substitution A p).support : Set (Fin m →₀ ℕ)) := by
  classical
  have he : ((substitution A p).support : Set (Fin m →₀ ℕ)) =
      mapDomain (fun t : Edge A => t.1.2) ''
        (mapDomain (fun t : Edge A => t.1.1) ⁻¹' (p.support : Set (Fin n →₀ ℕ))) :=
    Set.ext fun c => support_comp A hA p hp c
  rw [he]
  exact project_mconvex _ (lift_mconvex _ hc)

private lemma eval_comp {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (A : Matrix (Fin n) (Fin m) ℝ) (p : MvPolynomial (Fin n) ℝ) (z : Fin m → R) :
    aeval z (substitution A p) =
      aeval (fun i => ∑ j, algebraMap ℝ R (A i j) * z j) p := by
  have h : (aeval z).comp (substitution A) =
      aeval (fun i => ∑ j, algebraMap ℝ R (A i j) * z j) := by
    apply algHom_ext
    intro i
    simp [substitution, Algebra.smul_def]
  exact DFunLike.congr_fun h p

private lemma degree_toFinsupp (s : Multiset (Fin n)) : s.toFinsupp.degree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton, map_add,
      degree_single, ih, Multiset.card_add, Multiset.card_singleton]

private lemma weight_of_support {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d)
    {u : Fin n →₀ ℕ} (hu : u ∈ p.support) : u.degree = d := by
  simpa only [Pi.one_def, ← degree_eq_weight_one] using hp (MvPolynomial.mem_support_iff.mp hu)

private lemma aeval_real (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    aeval (fun i => (x i : ℂ)) p = (eval x p : ℂ) := by
  exact (eval₂_comp (algebraMap ℝ ℂ) x p).symm

private noncomputable abbrev cross (p : MvPolynomial (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ :=
  eval (x + y) p - eval x p - eval y p

private lemma eval_quad_line {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous 2)
    (x y : Fin n → ℝ) (t : ℂ) :
    aeval (fun i => (x i : ℂ) + (y i : ℂ) * t) p =
      (eval y p : ℂ) * t ^ 2 + (cross p x y : ℂ) * t + (eval x p : ℂ) := by
  classical
  let z (t : ℂ) (i : Fin n) : ℂ := (x i : ℂ) + (y i : ℂ) * t
  have ex : z 0 = fun i => (x i : ℂ) := by funext i; simp [z]
  have exy : z 1 = fun i => ((x + y) i : ℂ) := by funext i; simp [z]
  change aeval (z t) p = _
  rw [show (cross p x y : ℂ) =
    aeval (z 1) p - aeval (z 0) p - aeval (fun i => (y i : ℂ)) p by
      simp only [ex, exy, aeval_real, cross, Complex.ofReal_sub]]
  rw [← aeval_real p x, ← aeval_real p y, ← ex]
  have hf (u : Fin n →₀ ℕ) (hu : u ∈ p.support) :
      aeval (z t) (monomial u (p.coeff u)) =
      aeval (fun i => (y i : ℂ)) (monomial u (p.coeff u)) * t ^ 2 +
      (aeval (z 1) (monomial u (p.coeff u)) -
        aeval (z 0) (monomial u (p.coeff u)) -
        aeval (fun i => (y i : ℂ)) (monomial u (p.coeff u))) * t +
      aeval (z 0) (monomial u (p.coeff u)) := by
    have hu' := weight_of_support hp hu
    obtain ⟨a, ha⟩ := Multiset.toFinsupp.surjective u
    have hc : a.card = 2 := by rw [← degree_toFinsupp, ha, hu']
    obtain ⟨i, j, rfl⟩ := Multiset.card_eq_two.mp hc
    have hu'' : u = single i 1 + single j 1 := by
      rw [← ha, show ({i, j} : Multiset (Fin n)) = {i} + {j} by simp,
        map_add, Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton]
    generalize p.coeff u = c
    rw [hu'', monomial_add_single, pow_one]
    have hm : monomial (single i 1) c = C c * X i := by
      rw [← zero_add (single i 1), monomial_add_single, pow_one, ← C_apply]
    simp only [hm, map_mul, aeval_C, aeval_X, z, mul_one, mul_zero, add_zero]
    ring
  calc
    _ = ∑ u ∈ p.support, aeval (z t) (monomial u (p.coeff u)) := by
      rw [← map_sum, ← p.as_sum]
    _ = ∑ u ∈ p.support, (aeval (fun i => (y i : ℂ)) (monomial u (p.coeff u)) * t ^ 2 +
      (aeval (z 1) (monomial u (p.coeff u)) -
        aeval (z 0) (monomial u (p.coeff u)) -
        aeval (fun i => (y i : ℂ)) (monomial u (p.coeff u))) * t +
      aeval (z 0) (monomial u (p.coeff u))) := Finset.sum_congr rfl hf
    _ = _ := by
      rw [show aeval (fun i => (y i : ℂ)) p =
          ∑ u ∈ p.support, aeval (fun i => (y i : ℂ)) (monomial u (p.coeff u)) by
        rw [← map_sum, ← p.as_sum]]
      rw [show aeval (z 1) p = ∑ u ∈ p.support, aeval (z 1) (monomial u (p.coeff u)) by
        rw [← map_sum, ← p.as_sum]]
      rw [show aeval (z 0) p = ∑ u ∈ p.support, aeval (z 0) (monomial u (p.coeff u)) by
        rw [← map_sum, ← p.as_sum]]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib]

private lemma quadratic_discrim {A B C : ℝ} (hA : 0 < A) :
    (∀ t : ℂ, 0 < t.im → (A : ℂ) * t ^ 2 + (B : ℂ) * t + (C : ℂ) ≠ 0) ↔
      4 * A * C ≤ B ^ 2 := by
  constructor
  · intro h
    by_contra! hd
    let s := Real.sqrt (4 * A * C - B ^ 2)
    have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
    have hs2 : s ^ 2 = 4 * A * C - B ^ 2 := Real.sq_sqrt (by linarith)
    let t : ℂ := ⟨-B / (2 * A), s / (2 * A)⟩
    have ht : 0 < t.im := div_pos hs (by positivity)
    apply h t ht
    apply Complex.ext
    · simp only [t, pow_two, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, zero_mul, sub_zero,
        Complex.zero_re]
      field_simp
      nlinarith
    · simp only [t, pow_two, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im, zero_mul, Complex.zero_im, add_zero]
      field_simp
      ring
  · intro h t ht he
    have hi := congrArg Complex.im he
    have hr := congrArg Complex.re he
    simp only [pow_two, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, zero_mul,
      Complex.zero_im] at hi
    simp only [pow_two, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, zero_mul, sub_zero, Complex.zero_re] at hr
    have hb : 2 * A * t.re + B = 0 := by
      apply (mul_eq_zero.mp (show (2 * A * t.re + B) * t.im = 0 by
        linear_combination hi)).resolve_right ht.ne'
    rw [show B = -(2 * A * t.re) by linarith] at hr h
    nlinarith [mul_pos hA (sq_pos_of_ne_zero ht.ne'),
      mul_pos hA (mul_pos hA (sq_pos_of_ne_zero ht.ne'))]

private lemma stable_quad_iff {p : MvPolynomial (Fin n) ℝ} (hdeg : p.IsHomogeneous 2)
    (hn : NN p) :
    IsStable p ↔ ∀ (x y : Fin n → ℝ), (∀ i, 0 < y i) →
      4 * eval y p * eval x p ≤ (cross p x y) ^ 2 := by
  by_cases hp : p = 0
  · simp [hp, MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials.IsStable]
  constructor
  · intro hs x y hy
    apply (quadratic_discrim (eval_pos_strict hn hp hy)).1
    intro t ht
    rw [← eval_quad_line hdeg x y t]
    have him (i : Fin n) : 0 < ((x i : ℂ) + (y i : ℂ) * t).im := by
      simpa [Complex.add_im, Complex.mul_im] using mul_pos (hy i) ht
    exact hs.resolve_left hp (fun i => ⟨_, him i⟩)
  · intro hs
    right
    intro z
    let x (i : Fin n) := (z i : ℂ).re
    let y (i : Fin n) := (z i : ℂ).im
    have hy (i : Fin n) := (z i).im_pos
    have hz : ((↑) : UpperHalfPlane → ℂ) ∘ z =
        fun i => (x i : ℂ) + (y i : ℂ) * Complex.I := funext fun i => (Complex.re_add_im _).symm
    rw [hz, eval_quad_line hdeg x y Complex.I]
    exact (quadratic_discrim (eval_pos_strict hn hp hy)).2 (hs x y hy) _ (by simp)

private lemma eval_continuous_line (p : MvPolynomial (Fin n) ℝ)
    (u v : Fin n → ℝ) : Continuous (fun t : ℝ => eval (fun i => u i + t * v i) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (continuous_const : Continuous (fun _ : ℝ => c))
  | add p q hp hq =>
    simp only [map_add]
    fun_prop
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    fun_prop

-- A nonnegative matrix can send a positive imaginary part to the boundary. The quadratic
-- discriminant inequality extends there by continuity.
private lemma stable_comp_quadratic (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) {p : MvPolynomial (Fin n) ℝ}
    (hd : p.IsHomogeneous 2) (hs : IsStable p) (hn : NN p) :
    IsStable (substitution A p) := by
  by_cases hp : substitution A p = 0
  · exact Or.inl hp
  right
  intro z
  let x (j : Fin m) := (z j : ℂ).re
  let y (j : Fin m) := (z j : ℂ).im
  let u (i : Fin n) := ∑ j, A i j * x j
  let v (i : Fin n) := ∑ j, A i j * y j
  have hv (i : Fin n) : 0 ≤ v i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (z j).im_pos.le
  let v' (t : ℝ) (i : Fin n) := v i + t * 1
  have hc₁ : Continuous (fun t => eval (v' t) p) := eval_continuous_line p v 1
  have hc₂ : Continuous (fun t => eval (u + v' t) p) := by
    have he (t : ℝ) : u + v' t = fun i => (u + v) i + t * (1 : Fin n → ℝ) i := by
      funext i
      simp [v', Pi.add_apply, add_assoc]
    simpa only [he] using eval_continuous_line p (u + v) 1
  have hl : Continuous (fun t => 4 * eval (v' t) p * eval u p) := by fun_prop
  have hr : Continuous (fun t => cross p u (v' t) ^ 2) := by unfold cross; fun_prop
  have hd' : 4 * eval v p * eval u p ≤ cross p u v ^ 2 := by
    have he : v' 0 = v := by funext i; simp [v']
    rw [← he]
    apply le_of_tendsto_of_tendsto
      (hl.continuousAt.continuousWithinAt (s := Set.Ioi 0)).tendsto
      (hr.continuousAt.continuousWithinAt (s := Set.Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
    exact (stable_quad_iff hd hn).1 hs u (v' t) fun i =>
      add_pos_of_nonneg_of_pos (hv i) (by simpa using ht : 0 < t * 1)
  have hy : 0 < eval v p := by
    have he := eval_comp A p y
    change eval y (substitution A p) = eval v p at he
    rw [← he]
    exact eval_pos_strict (coeff_comp_nonneg A hA p hn) hp fun j => (z j).im_pos
  rw [eval_comp]
  have he (i : Fin n) :
      (∑ j, algebraMap ℝ ℂ (A i j) * (((↑) : UpperHalfPlane → ℂ) ∘ z) j) =
        (u i : ℂ) + (v i : ℂ) * Complex.I := by
    change (∑ j, (A i j : ℂ) * (z j : ℂ)) = _
    dsimp only [u, v]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    calc
      (A i j : ℂ) * (z j : ℂ) =
          (A i j : ℂ) * ((x j : ℂ) + (y j : ℂ) * Complex.I) :=
        congrArg ((A i j : ℂ) * ·) (Complex.re_add_im _).symm
      _ = _ := by ring
  simp only [he, eval_quad_line hd u v Complex.I]
  exact (quadratic_discrim hy).2 hd' _ (by simp)

private lemma stable_constant {p : MvPolynomial (Fin n) ℝ} (hd : p.IsHomogeneous 0) :
    IsStable p := by
  have he := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr hd)
  by_cases hc : p.coeff 0 = 0
  · exact Or.inl (by rw [he, hc, map_zero])
  · exact Or.inr fun z => by rw [he]; simpa using hc

private lemma linear_im_pos {p : MvPolynomial (Fin n) ℝ} (hdeg : p.IsHomogeneous 1)
    (hn : NN p) (hp : p ≠ 0) (z : Fin n → UpperHalfPlane) :
    0 < (aeval (((↑) : UpperHalfPlane → ℂ) ∘ z) p).im := by
  classical
  obtain ⟨a, ha⟩ := support_nonempty.mpr hp
  have he (b : Fin n →₀ ℕ) (hb : b ∈ p.support) :
      0 < (aeval (((↑) : UpperHalfPlane → ℂ) ∘ z) (monomial b (p.coeff b))).im := by
    have hpos := (mem_support_pos hn b).1 hb
    have hdim := weight_of_support hdeg hb
    obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective b
    rw [degree_toFinsupp] at hdim
    obtain ⟨j, rfl⟩ := Multiset.card_eq_one.mp hdim
    simp only [Multiset.toFinsupp_singleton]
    simp only [aeval_def, eval₂_monomial, Finsupp.prod_single_index, pow_one,
      pow_zero, Function.comp_apply, Complex.mul_im]
    simpa using mul_pos hpos (z j).im_pos
  rw [p.as_sum, map_sum, Complex.im_sum]
  exact Finset.sum_pos' (fun b hb => (he b hb).le) ⟨a, ha, he a ha⟩

end Helpers

/-- **Nonnegative linear changes of variables preserve Lorentzian polynomials** (Brändén and
Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020), Theorem 2.10). If `f(w)` lies in
`L n d` and `A` is an `n × m` matrix with nonnegative entries, then `f(Av)` lies in `L m d`,
where `(Av)_i = ∑_j A i j v_j`. -/
theorem mem_L_comp_nonneg {n m d : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (f : H n d) (hf : f ∈ L n d) (g : H m d)
    (hg : g.1 = aeval (fun i => ∑ j, A i j • (X j : MvPolynomial (Fin m) ℝ)) f.1) :
    g ∈ L m d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hcoeff : ∀ a, 0 ≤ g.1.coeff a := by
      rw [hg]
      exact coeff_comp_nonneg A hA f.1 (coeff_nonneg_of_mem hf)
    match d with
    | 0 => exact ⟨stable_constant g.2, hcoeff⟩
    | 1 =>
      refine ⟨?_, hcoeff⟩
      by_cases hz : g.1 = 0
      · exact Or.inl hz
      right
      intro z h
      have hp := linear_im_pos g.2 hcoeff hz z
      simp [h] at hp
    | 2 =>
      refine ⟨?_, hcoeff⟩
      rw [hg]
      exact stable_comp_quadratic A hA f.2 hf.1 hf.2
    | d + 3 =>
      refine ⟨⟨?_, hcoeff⟩, fun j => ?_⟩
      · rw [hg]
        exact convex_comp A hA f.1 hf.1.2 hf.1.1
      -- `∂ⱼ g` is the substitution of the directional derivative `∑ i, A i j • ∂ᵢ f`.
      let f' : H n (d + 2) := ⟨∑ i, A i j • pderiv i f.1,
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (A i j) f.2.pderiv⟩
      refine ih (d + 2) (by omega) f'
        (mem_L_directional_derivative (fun i => A i j) (fun i => hA i j) f hf f' rfl) _ ?_
      change pderiv j g.1 = substitution A f'.1
      rw [hg]
      exact pderiv_comp A f.1 j

end MathlibExt.Combinatorics.LorentzianToolboxWanted
