/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Monad
public import MathlibExt.Combinatorics.LorentzianPolynomials
import Mathlib.Algebra.BigOperators.Fin

/-! # Splitting a variable preserves M-convex supports

Substituting $w_n + w_{n+1}$ for the last variable $w_n$ maps the set $M^d_n$ of homogeneous
polynomials of degree $d$ with nonnegative coefficients and M-convex support into $M^d_{n+1}$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianPolynomialsWanted

namespace LorentzianPolynomials

section Helpers

open Finsupp MvPolynomial

private noncomputable def splitMap (m : ℕ) : Fin (m + 1) → MvPolynomial (Fin (m + 2)) ℝ :=
  fun i =>
    if i = Fin.last m then
      X (Fin.last m).castSucc + X (Fin.last (m + 1))
    else X i.castSucc

private def splitProj (m : ℕ) : Fin (m + 2) → Fin (m + 1) :=
  Fin.lastCases (Fin.last m) id

private lemma splitProj_last (m : ℕ) : splitProj m (Fin.last (m + 1)) = Fin.last m :=
  Fin.lastCases_last

private lemma splitProj_castSucc (m : ℕ) (i : Fin (m + 1)) :
    splitProj m i.castSucc = i :=
  Fin.lastCases_castSucc i

private lemma mapDomain_splitProj_apply {m : ℕ} (γ : Fin (m + 2) →₀ ℕ) :
    (γ.mapDomain (splitProj m)) (Fin.last m) =
        γ (Fin.last m).castSucc + γ (Fin.last (m + 1)) ∧
      ∀ i : Fin m, (γ.mapDomain (splitProj m)) i.castSucc = γ i.castSucc.castSucc := by
  classical
  have hApply : ∀ x : Fin (m + 1),
      γ.mapDomain (splitProj m) x =
        ∑ j : Fin (m + 2), if splitProj m j = x then γ j else 0 := fun x => by
    rw [Finsupp.mapDomain_apply, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _]
    · simp [Finsupp.single_apply]
    · simp
  constructor
  · rw [hApply, Fin.sum_univ_castSucc, splitProj_last, Fin.sum_univ_castSucc]
    simp only [splitProj_castSucc, ↓reduceIte]
    have hInit :
        ∑ i : Fin m, (if i.castSucc = Fin.last m then γ i.castSucc.castSucc else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [(Fin.castSucc_lt_last i).ne]
    rw [hInit, zero_add]
  · intro i₀
    rw [hApply, Fin.sum_univ_castSucc, splitProj_last, Fin.sum_univ_castSucc]
    simp only [splitProj_castSucc]
    have hNe₁ : Fin.last m ≠ i₀.castSucc := (Fin.castSucc_lt_last i₀).ne.symm
    simp only [hNe₁, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne
      simp [Fin.castSucc_inj.ne.mpr hne]
    · intro h
      exact absurd (Finset.mem_univ i₀) h

private noncomputable def splitVec (m : ℕ) (α : Fin (m + 1) →₀ ℕ) (k : ℕ) :
    Fin (m + 2) →₀ ℕ :=
  (∑ i : Fin m, Finsupp.single i.castSucc.castSucc (α i.castSucc)) +
    Finsupp.single (Fin.last (m + 1)) k +
    Finsupp.single (Fin.last m).castSucc (α (Fin.last m) - k)

private lemma splitVec_apply {m : ℕ} (α : Fin (m + 1) →₀ ℕ) (k : ℕ) :
    splitVec m α k (Fin.last (m + 1)) = k ∧
      splitVec m α k (Fin.last m).castSucc = α (Fin.last m) - k ∧
      ∀ i : Fin m, splitVec m α k i.castSucc.castSucc = α i.castSucc := by
  classical
  have hSum : ∀ (s : Finset (Fin m)) (j : Fin (m + 2)),
      (∑ i ∈ s, Finsupp.single i.castSucc.castSucc (α i.castSucc)) j =
        ∑ i ∈ s, Finsupp.single i.castSucc.castSucc (α i.castSucc) j := by
    intro s j
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
  refine ⟨?_, ?_, ?_⟩
  · simp only [splitVec, Finsupp.coe_add, Pi.add_apply, hSum Finset.univ]
    have h0 :
        ∑ i : Fin m, Finsupp.single i.castSucc.castSucc (α i.castSucc) (Fin.last (m + 1)) =
          0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      refine Finsupp.single_eq_of_ne ?_
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      omega
    have h1 :
        Finsupp.single (Fin.last m).castSucc (α (Fin.last m) - k) (Fin.last (m + 1)) = 0 :=
      Finsupp.single_eq_of_ne (by simp [Fin.ext_iff])
    rw [h0, h1]
    simp
  · simp only [splitVec, Finsupp.coe_add, Pi.add_apply, hSum Finset.univ]
    have h0 :
        ∑ i : Fin m, Finsupp.single i.castSucc.castSucc (α i.castSucc) (Fin.last m).castSucc =
          0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      refine Finsupp.single_eq_of_ne ?_
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      omega
    have h1 : Finsupp.single (Fin.last (m + 1)) k (Fin.last m).castSucc = 0 :=
      Finsupp.single_eq_of_ne (by simp [Fin.ext_iff])
    rw [h0, h1]
    simp
  · intro i₀
    simp only [splitVec, Finsupp.coe_add, Pi.add_apply, hSum Finset.univ]
    have h0 :
        ∑ i : Fin m, Finsupp.single i.castSucc.castSucc (α i.castSucc) i₀.castSucc.castSucc =
          α i₀.castSucc := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne
        refine Finsupp.single_eq_of_ne ?_
        simpa [Fin.ext_iff] using hne.symm
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    have h1 : Finsupp.single (Fin.last (m + 1)) k i₀.castSucc.castSucc = 0 := by
      refine Finsupp.single_eq_of_ne ?_
      simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
      omega
    have h2 :
        Finsupp.single (Fin.last m).castSucc (α (Fin.last m) - k) i₀.castSucc.castSucc = 0 := by
      refine Finsupp.single_eq_of_ne ?_
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      omega
    rw [h0, h1, h2]
    simp

private lemma splitVec_eq_iff {m : ℕ} {α : Fin (m + 1) →₀ ℕ} {k : ℕ}
    (hk : k ≤ α (Fin.last m)) {γ : Fin (m + 2) →₀ ℕ} :
    splitVec m α k = γ ↔ α = γ.mapDomain (splitProj m) ∧ k = γ (Fin.last (m + 1)) := by
  have ⟨hLast, hPenult, hInit⟩ := splitVec_apply α k
  constructor
  · rintro rfl
    refine ⟨?_, hLast.symm⟩
    ext i
    cases i using Fin.lastCases with
    | last =>
      rw [(mapDomain_splitProj_apply (splitVec m α k)).1, hPenult, hLast]
      omega
    | cast i₀ =>
      rw [(mapDomain_splitProj_apply (splitVec m α k)).2 i₀, hInit i₀]
  · rintro ⟨rfl, rfl⟩
    have hProj := mapDomain_splitProj_apply γ
    ext j
    cases j using Fin.lastCases with
    | last => exact hLast
    | cast i =>
      cases i using Fin.lastCases with
      | last =>
        rw [hPenult, hProj.1]
        omega
      | cast i₀ =>
        rw [hInit i₀, hProj.2 i₀]

private lemma prod_castSucc_X_pow (m : ℕ) (α : Fin (m + 1) →₀ ℕ) :
    (∏ i : Fin m, (X i.castSucc.castSucc : MvPolynomial (Fin (m + 2)) ℝ) ^ α i.castSucc) =
      monomial (∑ i : Fin m, Finsupp.single i.castSucc.castSucc (α i.castSucc)) 1 := by
  classical
  have hAux : ∀ s : Finset (Fin m),
      (∏ i ∈ s, (X i.castSucc.castSucc : MvPolynomial (Fin (m + 2)) ℝ) ^ α i.castSucc) =
        monomial (∑ i ∈ s, Finsupp.single i.castSucc.castSucc (α i.castSucc)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]
  exact hAux Finset.univ

private lemma bind₁_monomial_splitting (m : ℕ) (α : Fin (m + 1) →₀ ℕ) (c : ℝ) :
    bind₁ (splitMap m) (monomial α c) =
      ∑ k ∈ Finset.range (α (Fin.last m) + 1),
        monomial (splitVec m α k) (c * (Nat.choose (α (Fin.last m)) k : ℝ)) := by
  classical
  rw [bind₁_monomial]
  have hProd :
      (∏ i ∈ α.support, splitMap m i ^ α i) =
        ∏ i : Fin (m + 1), splitMap m i ^ α i := by
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hProd, Fin.prod_univ_castSucc]
  have hInit :
      (∏ i : Fin m, splitMap m i.castSucc ^ α i.castSucc) =
        monomial (∑ i : Fin m, Finsupp.single i.castSucc.castSucc (α i.castSucc)) 1 := by
    rw [← prod_castSucc_X_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [splitMap, (Fin.castSucc_lt_last i).ne]
  have hLast :
      splitMap m (Fin.last m) ^ α (Fin.last m) =
        ∑ k ∈ Finset.range (α (Fin.last m) + 1),
          monomial (Finsupp.single (Fin.last (m + 1)) k +
              Finsupp.single (Fin.last m).castSucc (α (Fin.last m) - k))
            (Nat.choose (α (Fin.last m)) k : ℝ) := by
    have hEq : splitMap m (Fin.last m) = X (Fin.last (m + 1)) + X (Fin.last m).castSucc := by
      simp [splitMap, add_comm]
    rw [hEq, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, ← map_natCast C,
      mul_comm _ (C _), C_mul_monomial, mul_one]
  rw [hInit, hLast, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [monomial_mul_monomial, one_mul, C_mul_monomial, ← add_assoc]
  rfl

private lemma coeff_splitting_monomial (m : ℕ) (α : Fin (m + 1) →₀ ℕ) (c : ℝ)
    (γ : Fin (m + 2) →₀ ℕ) :
    (bind₁ (splitMap m) (monomial α c)).coeff γ =
      (Nat.choose (γ (Fin.last m).castSucc + γ (Fin.last (m + 1)))
          (γ (Fin.last (m + 1))) : ℝ) *
        (monomial α c).coeff (γ.mapDomain (splitProj m)) := by
  classical
  rw [bind₁_monomial_splitting, coeff_sum]
  by_cases hα : α = γ.mapDomain (splitProj m)
  · subst hα
    have hProj := mapDomain_splitProj_apply γ
    have hLt : γ (Fin.last (m + 1)) < (γ.mapDomain (splitProj m)) (Fin.last m) + 1 := by
      rw [hProj.1]
      omega
    have hVec :
        splitVec m (γ.mapDomain (splitProj m)) (γ (Fin.last (m + 1))) = γ :=
      (splitVec_eq_iff (Nat.lt_succ_iff.mp hLt)).mpr ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single (γ (Fin.last (m + 1)))]
    · simp [hVec, hProj.1, mul_comm]
    · intro k hk hne
      have hkLe : k ≤ (γ.mapDomain (splitProj m)) (Fin.last m) :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hneVec : splitVec m (γ.mapDomain (splitProj m)) k ≠ γ :=
        fun hEq => hne ((splitVec_eq_iff hkLe).mp hEq).2
      simp [hneVec]
    · intro hMem
      exact absurd (Finset.mem_range.mpr hLt) hMem
  · simp only [coeff_monomial]
    rw [Finset.sum_eq_zero, ite_eq_right_iff.mpr fun h => False.elim (hα h), mul_zero]
    intro k hk
    have hkLe : k ≤ α (Fin.last m) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hneVec : splitVec m α k ≠ γ := fun hEq => hα ((splitVec_eq_iff hkLe).mp hEq).1
    exact ite_eq_right_iff.mpr fun h => False.elim (hneVec h)

private lemma coeff_splitting (m : ℕ) (p : MvPolynomial (Fin (m + 1)) ℝ)
    (γ : Fin (m + 2) →₀ ℕ) :
    (bind₁ (splitMap m) p).coeff γ =
      (Nat.choose (γ (Fin.last m).castSucc + γ (Fin.last (m + 1)))
          (γ (Fin.last (m + 1))) : ℝ) *
        p.coeff (γ.mapDomain (splitProj m)) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  simp_rw [coeff_splitting_monomial]
  rw [← Finset.mul_sum, ← coeff_sum, ← p.as_sum]

private lemma mapDomain_apply_splitProj {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (a : ι →₀ ℕ) (k : κ) :
    a.mapDomain f k = ∑ i : ι, if f i = k then a i else 0 := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _]
  · simp [Finsupp.single_apply]
  · simp

private lemma mapDomain_exchange {ι κ : Type*} (f : ι → κ) (a : ι →₀ ℕ)
    {i j : ι} (hi : 0 < a i) :
    (a - Finsupp.single i 1 + Finsupp.single j 1).mapDomain f =
      a.mapDomain f - Finsupp.single (f i) 1 + Finsupp.single (f j) 1 := by
  classical
  have h : a - Finsupp.single i 1 + Finsupp.single i 1 = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
  have hp := congrArg (Finsupp.mapDomain f) h
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single] at hp
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← hp, add_tsub_cancel_right]

private lemma isMConvex_preimage_mapDomain {ι κ : Type*} [Finite ι] (f : ι → κ)
    {J : Set (κ →₀ ℕ)} (hJ : MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex J) :
    MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex (Finsupp.mapDomain f ⁻¹' J) := by
  classical
  let := Fintype.ofFinite ι
  intro a ha b hb i hi
  have find (k : κ) (hk : a.mapDomain f k ≤ b.mapDomain f k)
      (hstrict : a.mapDomain f k < b.mapDomain f k ∨ f i = k) :
      ∃ j, f j = k ∧ a j < b j := by
    by_contra! h
    simp only [mapDomain_apply_splitProj] at hk hstrict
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
    have hLe : Finsupp.single (f i) 1 ≤ a.mapDomain f := Finsupp.single_le_iff.mpr (by
      have hm := Finsupp.mapDomain_support_of_subsingletonAddUnits (f := f) (x := a)
      have ha' : i ∈ a.support := Finsupp.mem_support_iff.mpr (by omega)
      have hfi : f i ∈ (a.mapDomain f).support := by
        rw [hm]
        exact Finset.mem_image_of_mem f ha'
      have := Finsupp.mem_support_iff.mp hfi
      omega)
    change (a - Finsupp.single i 1 + Finsupp.single j 1).mapDomain f ∈ J
    rw [mapDomain_exchange f a (by omega), hj, tsub_add_cancel_of_le hLe]
    exact ha
  · obtain ⟨k, hk, hex⟩ := hJ _ ha _ hb (f i) (lt_of_not_ge h)
    obtain ⟨j, hj, hjlt⟩ := find k hk.le (Or.inl hk)
    refine ⟨j, hjlt, ?_⟩
    change (a - Finsupp.single i 1 + Finsupp.single j 1).mapDomain f ∈ J
    rwa [mapDomain_exchange f a (by omega), hj]

end Helpers

/-- **Splitting a variable preserves M-convex supports.** Let $n \ge 1$ and $d$ be natural
numbers. If $f(w_1, \dots, w_n)$ lies in $M^d_n$, the set of homogeneous polynomials of degree $d$
with nonnegative coefficients and M-convex support, then the polynomial
$f(w_1, \dots, w_{n-1}, w_n + w_{n+1})$ in $n + 1$ variables lies in $M^d_{n+1}$. Here $n = m + 1$,
and the conclusion says that some element of $H^d_{n+1}$ is this polynomial and lies in
$M^d_{n+1}$.

Source: P. Brändén and J. Huh, *Lorentzian polynomials*, arXiv:1902.03719v8, the proofs of
Lemma 2.8 (p. 10) and Theorem 2.10 (p. 12), which derive it from Y. Kobayashi, K. Murota and
K. Tanaka, *Operations on M-convex functions on jump systems*, SIAM J. Discrete Math. 21 (2007),
107–129, Lemma 6 (not read; unverified). -/
public theorem splitting_mem_M {m d : ℕ} (f : H (m + 1) d) (hf : f ∈ M (m + 1) d) :
    ∃ g : H (m + 2) d,
      g.1 = MvPolynomial.bind₁ (fun i : Fin (m + 1) =>
          if i = Fin.last m then
            MvPolynomial.X (Fin.last m).castSucc + MvPolynomial.X (Fin.last (m + 1))
          else MvPolynomial.X i.castSucc) f.1 ∧
        g ∈ M (m + 2) d := by
  have hHom : (MvPolynomial.bind₁ (splitMap m) f.1).IsHomogeneous d := by
    intro γ hγ
    rw [coeff_splitting] at hγ
    have hCoeff : f.1.coeff (γ.mapDomain (splitProj m)) ≠ 0 := right_ne_zero_of_mul hγ
    have hDeg : Finsupp.weight (fun _ : Fin (m + 1) => 1) (γ.mapDomain (splitProj m)) = d :=
      f.2 hCoeff
    change Finsupp.weight (fun _ : Fin (m + 2) => 1) γ = d
    rw [← Finsupp.degree_eq_weight_one] at hDeg ⊢
    rw [Finsupp.degree_mapDomain] at hDeg
    exact hDeg
  let g : H (m + 2) d := ⟨MvPolynomial.bind₁ (splitMap m) f.1, hHom⟩
  refine ⟨g, rfl, ?_, fun γ => ?_⟩
  · have hSupp :
        (g.1.support : Set (Fin (m + 2) →₀ ℕ)) =
          Finsupp.mapDomain (splitProj m) ⁻¹' (f.1.support : Set (Fin (m + 1) →₀ ℕ)) := by
      ext γ
      simp only [Finset.mem_coe, MvPolynomial.mem_support_iff, Set.mem_preimage, g]
      rw [coeff_splitting]
      have hPos :
          0 < Nat.choose (γ (Fin.last m).castSucc + γ (Fin.last (m + 1)))
              (γ (Fin.last (m + 1))) :=
        Nat.choose_pos (Nat.le_add_left _ _)
      have hNe :
          (Nat.choose (γ (Fin.last m).castSucc + γ (Fin.last (m + 1)))
              (γ (Fin.last (m + 1))) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hPos.ne'
      simp [hNe]
    rw [hSupp]
    exact isMConvex_preimage_mapDomain (splitProj m) hf.1
  · change 0 ≤ (MvPolynomial.bind₁ (splitMap m) f.1).coeff γ
    rw [coeff_splitting]
    exact mul_nonneg (Nat.cast_nonneg _) (hf.2 _)

end LorentzianPolynomials

end MathlibExt.Combinatorics.LorentzianPolynomialsWanted
