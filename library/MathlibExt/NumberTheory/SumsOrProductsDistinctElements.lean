/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sums or products of distinct elements (Erdős Problem 53)

Erdős Problem 53 (Erdős and Szemerédi): for every `k`, if `A ⊆ ℤ` is finite and `|A|` is large in
terms of `k`, are at least `|A| ^ k` integers sums or products of distinct elements of `A`?
`sumsOrProductsPolynomialGrowth_holds` proves that they are.

Source: T. F. Bloom, Erdős Problems, Problem #53, https://www.erdosproblems.com/53 (status PROVED
(LEAN)). UnsolvedMath record UM-30006699 (`EP-53`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Sums and products are over nonempty subsets of `A`. Compared with the formal-conjectures statement
`ErdosProblems/53.lean` (equivalent; no code imported).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SumsOrProductsDistinctElementsErdosProblem53Wanted

/-- The integers that are the sum or the product of one or more distinct elements of `A`. -/
def sumsAndProducts (A : Finset ℤ) : Finset ℤ :=
  (A.powerset.erase ∅).image (fun B => ∑ b ∈ B, b) ∪
    (A.powerset.erase ∅).image (fun B => ∏ b ∈ B, b)

/-- Erdős Problem 53 (Erdős and Szemerédi): for every `k`, every finite `A ⊆ ℤ` with `|A|` large in
terms of `k` has at least `|A| ^ k` integers that are sums or products of distinct elements of
`A`. -/
def sumsOrProductsPolynomialGrowth : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset ℤ, N ≤ A.card → A.card ^ k ≤ (sumsAndProducts A).card

open Finset Submodule

/-- The subset sums of a family with one more member `i` are the old ones together with their
translates by the new vector. -/
private theorem image_sum_powerset_insert {ι W : Type*} [DecidableEq ι] [DecidableEq W]
    [AddCommMonoid W] (v : ι → W) {i : ι} {s : Finset ι} (hi : i ∉ s) :
    (insert i s).powerset.image (fun B => ∑ j ∈ B, v j) =
      s.powerset.image (fun B => ∑ j ∈ B, v j) ∪
        (s.powerset.image fun B => ∑ j ∈ B, v j).image (v i + ·) := by
  rw [powerset_insert, image_union, image_image, image_image]
  exact congrArg _ (image_congr fun B hB => sum_insert fun h => hi (mem_powerset.mp hB h))

/-- If a linear map `φ` vanishes at a nonzero vector `w`, then a finite set `X` and its translate by
`w` have together at least `#(X.image φ)` members more than `X`. -/
private theorem card_add_card_image_le {I : Type*} [DecidableEq (I → ℚ)]
    (φ : (I → ℚ) →ₗ[ℚ] (I → ℚ)) {w : I → ℚ} {p : I} (hp : w p ≠ 0) (hφ : φ w = 0)
    (X : Finset (I → ℚ)) : #X + #(X.image φ) ≤ #(X ∪ X.image (w + ·)) := by
  have hsub : X.image φ ⊆ (X.image (w + ·) \ X).image φ := fun c hc => by
    obtain ⟨x, hx, hmax⟩ := exists_max_image {x ∈ X | φ x = c} (fun x => w p * x p)
      (by simpa [Finset.Nonempty] using hc)
    obtain ⟨hxX, hxc⟩ := mem_filter.mp hx
    have hφx : φ (w + x) = c := by simp [hφ, hxc]
    refine mem_image.mpr ⟨w + x, mem_sdiff.mpr ⟨mem_image_of_mem _ hxX, fun hwx => ?_⟩, hφx⟩
    have hle : w p * (w p + x p) ≤ w p * x p := hmax (w + x) (mem_filter.mpr ⟨hwx, hφx⟩)
    linarith [mul_self_pos.mpr hp]
  calc #X + #(X.image φ) ≤ #X + #(X.image (w + ·) \ X) :=
        Nat.add_le_add_left ((card_le_card hsub).trans card_image_le) _
    _ = #(X ∪ X.image (w + ·)) := by
        rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]

open Classical in
/-- If every span of fewer than `d` vectors misses at least `m` members of a finite family, then the
family has at least `m.choose d` subset sums. -/
private theorem choose_le_card_image_sum {ι I : Type*} :
    ∀ (m d : ℕ) (v : ι → I → ℚ) (s : Finset ι),
      (∀ t : Finset (I → ℚ), #t < d → m ≤ #{i ∈ s | v i ∉ span ℚ (t : Set (I → ℚ))}) →
        m.choose d ≤ #(s.powerset.image fun B => ∑ i ∈ B, v i)
  | _, 0, v, s, _ => by
    rw [Nat.choose_zero_right]
    exact card_pos.mpr ((powerset_nonempty s).image _)
  | 0, d + 1, _, _, _ => by simp
  | m + 1, d + 1, v, s, h => by
    obtain ⟨i, hi⟩ := card_pos.mp ((Nat.succ_pos m).trans_le (h ∅ (by simp)))
    obtain ⟨his, hvi⟩ : i ∈ s ∧ v i ≠ 0 := by simpa using hi
    obtain ⟨p, hp⟩ : ∃ p, v i p ≠ 0 := Function.ne_iff.mp hvi
    let φ : (I → ℚ) →ₗ[ℚ] (I → ℚ) :=
      LinearMap.id - (LinearMap.proj p).smulRight ((v i p)⁻¹ • v i)
    have hφ (x : I → ℚ) : x = φ x + (x p * (v i p)⁻¹) • v i := by simp [φ, smul_smul]
    have h₁ := choose_le_card_image_sum m (d + 1) v (s.erase i) fun t ht => by
      rw [filter_erase]
      exact (Nat.le_sub_one_of_lt (h t ht)).trans pred_card_le_card_erase
    have h₂ := choose_le_card_image_sum m d (fun j => φ (v j)) (s.erase i) fun t ht => by
      have hvi' : v i ∈ span ℚ (insert (v i) (t : Set (I → ℚ))) :=
        subset_span (Set.mem_insert _ _)
      refine (Nat.le_succ m).trans ((h (insert (v i) t) ((card_insert_le _ _).trans_lt
        (Nat.succ_lt_succ ht))).trans (card_le_card fun j hj => ?_))
      obtain ⟨hjs, hj⟩ := mem_filter.mp hj
      rw [coe_insert] at hj
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun hji => hj (hji ▸ hvi'), hjs⟩, fun hjt => hj ?_⟩
      rw [hφ (v j)]
      exact add_mem (span_mono (Set.subset_insert _ _) hjt) (smul_mem _ _ hvi')
    rw [← insert_erase his, image_sum_powerset_insert v (notMem_erase i s), Nat.choose_succ_succ,
      add_comm]
    refine (add_le_add h₁ ?_).trans (card_add_card_image_le φ hp (by simp [φ, smul_smul, hp]) _)
    simpa [image_image, Function.comp_def, map_sum] using h₂

open Classical in
/-- Let the differences of the members of a finite family of rational vectors lie in a
finite-dimensional space `U`. If each coordinate takes at most `M ≥ 1` values on the family and each
vector occurs at most `c` times, then the family has at most `c * M ^ dim U` members. -/
private theorem card_le_mul_pow_finrank {ι I : Type*} {c M : ℕ} (hM : 1 ≤ M) (v : ι → I → ℚ)
    (s : Finset ι) (hv : ∀ p, #(s.image (v · p)) ≤ M) (hc : ∀ i ∈ s, #{j ∈ s | v j = v i} ≤ c)
    (U : Submodule ℚ (I → ℚ)) [FiniteDimensional ℚ U] (hU : ∀ i ∈ s, ∀ j ∈ s, v i - v j ∈ U) :
    #s ≤ c * M ^ Module.finrank ℚ U := by
  obtain rfl | ⟨i, hi⟩ := s.eq_empty_or_nonempty
  · simp
  by_cases h0 : U = ⊥
  · have hs : s ⊆ {j ∈ s | v j = v i} := fun j hj =>
      mem_filter.mpr ⟨hj, sub_eq_zero.mp (by simpa [h0] using hU j hj i hi)⟩
    exact ((card_le_card hs).trans (hc i hi)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hM))
  obtain ⟨u, huU, hu⟩ := exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hu
  let U' := U ⊓ LinearMap.ker (LinearMap.proj p : (I → ℚ) →ₗ[ℚ] ℚ)
  have hlt : U' < U := inf_lt_left.mpr fun h => hp (h huU)
  have hr : Module.finrank ℚ U' < Module.finrank ℚ U := finrank_lt_finrank_of_lt hlt
  have : FiniteDimensional ℚ U' := finiteDimensional_of_le hlt.le
  calc #s ≤ c * M ^ Module.finrank ℚ U' * #(s.image (v · p)) := by
        refine card_le_mul_card_image s _ fun q _ => ?_
        have hs : {i ∈ s | v i p = q} ⊆ s := filter_subset _ _
        refine card_le_mul_pow_finrank hM v _ (fun p' => ?_) (fun i hi => ?_) U' fun i hi j hj => ?_
        · exact (card_le_card (image_mono _ hs)).trans (hv p')
        · exact (card_le_card (filter_subset_filter _ hs)).trans (hc i (hs hi))
        · exact ⟨hU i (hs hi) j (hs hj), by simp [(mem_filter.mp hi).2, (mem_filter.mp hj).2]⟩
    _ ≤ c * M ^ Module.finrank ℚ U' * M := Nat.mul_le_mul_left _ (hv p)
    _ = c * M ^ (Module.finrank ℚ U' + 1) := by rw [pow_succ, mul_assoc]
    _ ≤ c * M ^ Module.finrank ℚ U := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM hr)
termination_by Module.finrank ℚ U

/-- Nonzero integers with distinct `p`-adic valuations have distinct subset sums, so a set `D` of
them has at least `2 ^ #D`. -/
private theorem two_pow_card_le_card_image_sum {p : ℕ} (hp : p.Prime) (D : Finset ℤ) (h0 : 0 ∉ D)
    (hinj : Set.InjOn (fun a : ℤ => a.natAbs.factorization p) D) :
    2 ^ #D ≤ #(D.powerset.image fun B => ∑ b ∈ B, b) := by
  induction D using Finset.induction_on_min_value (fun a : ℤ => a.natAbs.factorization p) with
  | empty => simp
  | insert a D ha hmin ih =>
    have ih := ih (fun h => h0 (mem_insert_of_mem h)) (hinj.mono (by simp))
    have hdvd : ∀ x ∈ D.powerset.image (fun B => ∑ b ∈ B, b),
        ((p ^ (a.natAbs.factorization p + 1) : ℕ) : ℤ) ∣ x := by
      intro x hx
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hx
      refine dvd_sum fun b hb => Int.natCast_dvd.mpr ?_
      have hbD := mem_powerset.mp hB hb
      have hb0 : b ≠ 0 := fun h => h0 (mem_insert_of_mem (h ▸ hbD))
      rw [hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hb0)]
      refine lt_of_le_of_ne (hmin b hbD) fun h => ha ?_
      rwa [hinj (mem_insert_self a D) (mem_insert_of_mem hbD) h]
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ mem_insert_self a D)
    rw [image_sum_powerset_insert (fun b => b) ha, card_union_of_disjoint,
      card_image_of_injective _ (add_right_injective a), card_insert_of_notMem ha]
    · omega
    · refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.mpr ha0) hp
        (Int.natCast_dvd.mp ((dvd_add_left (hdvd y hy)).mp (hdvd _ hx)))

/-- The exponents of the primes in the factorization of `|a|`, as a rational vector, which is zero
for `a = 0`. -/
private def exponents (a : ℤ) (p : ℕ) : ℚ := a.natAbs.factorization p

/-- If the exponent of `p` takes more than `M ≥ 1` values on the nonzero members of `A`, then at
least `2 ^ (M + 1) - 1` integers are sums or products of distinct members of `A`. -/
private theorem two_pow_le_card_sumsAndProducts {A : Finset ℤ} {M p : ℕ} (hM : 1 ≤ M)
    (h : M < #((A.erase 0).image (exponents · p))) : 2 ^ (M + 1) ≤ #(sumsAndProducts A) + 1 := by
  have hp : p.Prime := by
    by_contra hp
    have h0 : (A.erase 0).image (exponents · p) ⊆ {0} := image_subset_iff.mpr fun a _ => by
      simp [exponents, Nat.factorization_eq_zero_of_not_prime _ hp]
    exact (h.trans_le (card_le_card h0)).not_ge hM
  obtain ⟨D, hDA, hinj, hD⟩ := exists_subset_injOn_image_eq_of_surjOn (A.erase 0)
    ((A.erase 0).image (exponents · p)) (by rw [coe_image]; exact Set.surjOn_image _ _)
  calc 2 ^ (M + 1) ≤ 2 ^ #D := by
        refine Nat.pow_le_pow_right two_pos ?_
        rwa [← card_image_of_injOn hinj, hD]
    _ ≤ #(D.powerset.image fun B => ∑ b ∈ B, b) :=
        two_pow_card_le_card_image_sum hp D (fun h => (mem_erase.mp (hDA h)).1 rfl)
          fun a ha b hb hab => hinj ha hb (congrArg Nat.cast hab)
    _ ≤ #(insert 0 (sumsAndProducts A)) := by
        refine card_le_card (image_subset_iff.mpr fun B hB => ?_)
        obtain rfl | hB0 := eq_or_ne B ∅
        · simp
        · have hBA := (mem_powerset.mp hB).trans (hDA.trans (erase_subset _ _))
          exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (by simp [hB0, hBA])))
    _ ≤ #(sumsAndProducts A) + 1 := card_insert_le _ _

/-- If the exponent of each `p` takes at most `M ≥ 1` values on the nonzero members of `A`, then at
least `(#A - 1 - 2 * M ^ k).choose (k + 1) - 1` integers are sums or products of distinct members of
`A`. -/
private theorem choose_le_card_sumsAndProducts {A : Finset ℤ} {M : ℕ} (hM : 1 ≤ M)
    (h : ∀ p, #((A.erase 0).image (exponents · p)) ≤ M) (k : ℕ) :
    (#A - 1 - 2 * M ^ k).choose (k + 1) ≤ #(sumsAndProducts A) + 1 := by
  classical
  calc (#A - 1 - 2 * M ^ k).choose (k + 1)
      ≤ #((A.erase 0).powerset.image fun B => ∑ b ∈ B, exponents b) := by
        refine choose_le_card_image_sum _ _ exponents _ fun t ht => ?_
        set F := {a ∈ A.erase 0 | exponents a ∈ span ℚ (t : Set (ℕ → ℚ))}
        have h0 {a : ℤ} (ha : a ∈ F) : a.natAbs ≠ 0 :=
          Int.natAbs_ne_zero.mpr (mem_erase.mp (mem_filter.mp ha).1).1
        have hF : #F ≤ 2 * M ^ k := by
          refine (card_le_mul_pow_finrank hM exponents F (fun p => ?_) (fun a ha => ?_) (span ℚ t)
            fun a ha b hb => sub_mem (mem_filter.mp ha).2 (mem_filter.mp hb).2).trans
              (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hM
                ((finrank_span_finset_le_card t).trans (Nat.le_of_lt_succ ht))))
          · exact (card_le_card (image_mono _ (filter_subset _ _))).trans (h p)
          · refine (card_le_card (t := {a, -a}) fun b hb => ?_).trans card_le_two
            obtain ⟨hb, hba⟩ := mem_filter.mp hb
            simpa using Int.natAbs_eq_natAbs_iff.mp (Nat.eq_of_factorization_eq (h0 hb) (h0 ha)
              fun p => Nat.cast_injective (congrFun hba p))
        have hFc : #F + #{a ∈ A.erase 0 | exponents a ∉ span ℚ (t : Set (ℕ → ℚ))} = #(A.erase 0) :=
          card_filter_add_card_filter_not _
        have := pred_card_le_card_erase (s := A) (a := 0)
        omega
    _ ≤ #((insert 1 (sumsAndProducts A)).image exponents) := by
        refine card_le_card (image_subset_iff.mpr fun B hB => mem_image.mpr ⟨∏ b ∈ B, b, ?_, ?_⟩)
        · obtain rfl | hB0 := eq_or_ne B ∅
          · simp
          · have hBA := (mem_powerset.mp hB).trans (erase_subset _ _)
            exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (by simp [hB0, hBA])))
        · have hB0 : ∀ b ∈ B, b.natAbs ≠ 0 := fun b hb =>
            Int.natAbs_ne_zero.mpr (mem_erase.mp (mem_powerset.mp hB hb)).1
          funext p
          simp [exponents, Int.natAbs_prod, Nat.factorization_prod hB0, Finset.sum_apply]
    _ ≤ #(insert 1 (sumsAndProducts A)) := card_image_le
    _ ≤ #(sumsAndProducts A) + 1 := card_insert_le _ _

/-- For `n` large in terms of `k`, some `M ≥ 1` makes both `2 ^ (M + 1)` and
`(n - 1 - 2 * M ^ k).choose (k + 1)` exceed `n ^ k`. -/
private theorem exists_forall_pow_lt (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ M ≥ 1, n ^ k < 2 ^ (M + 1) ∧
      n ^ k < (n - 1 - 2 * M ^ k).choose (k + 1) := by
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ℕ, ∀ l ≥ l₀, l ^ k * (16 * (k + 1) ^ k) ≤ 2 ^ l := by
    obtain ⟨l₀, hl₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_const_div_const_pow_of_one_lt k (one_lt_two : (1 : ℝ) < 2)).eventually_le_const
        (show 0 < 1 / (16 * (k + 1 : ℝ) ^ k) by positivity))
    refine ⟨l₀, fun l hl => ?_⟩
    have := hl₀ l hl
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at this
    exact_mod_cast this
  let c := 4 ^ (k + 1) * (k + 1).factorial
  have hc : 0 < c := Nat.mul_pos (Nat.pow_pos four_pos) (Nat.factorial_pos _)
  refine ⟨2 ^ l₀ + 4 * k + 2 * c, fun n hn => ?_⟩
  have hl₀' : 0 < 2 ^ l₀ := Nat.two_pow_pos l₀
  obtain ⟨l, hnl, hln⟩ : ∃ l, n < 2 ^ l ∧ 2 ^ l ≤ 2 * n :=
    ⟨Nat.log 2 n + 1, Nat.lt_pow_succ_log_self one_lt_two n, by
      rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  have hl : l₀ < l := (Nat.pow_lt_pow_iff_right one_lt_two).mp (by omega)
  have hM : 8 * (l * (k + 1)) ^ k ≤ n := by
    rw [mul_pow]
    linarith [hl₀ l hl.le]
  refine ⟨l * (k + 1), Nat.mul_pos (by omega) (Nat.succ_pos k), ?_, ?_⟩
  · calc n ^ k ≤ (2 ^ l) ^ (k + 1) :=
          (Nat.pow_le_pow_left hnl.le k).trans (Nat.pow_le_pow_right (by positivity) k.le_succ)
      _ = 2 ^ (l * (k + 1)) := (pow_mul _ _ _).symm
      _ < 2 ^ (l * (k + 1) + 1) := Nat.pow_lt_pow_succ one_lt_two
  · set m := n - 1 - 2 * (l * (k + 1)) ^ k
    have hnm : n ≤ 4 * (m + 1 - (k + 1)) := by omega
    refine Nat.lt_of_mul_lt_mul_left (a := c) ?_
    calc c * n ^ k < n * n ^ k := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      _ = n ^ (k + 1) := (pow_succ' n k).symm
      _ ≤ (4 * (m + 1 - (k + 1))) ^ (k + 1) := Nat.pow_le_pow_left hnm _
      _ = 4 ^ (k + 1) * (m + 1 - (k + 1)) ^ (k + 1) := mul_pow _ _ _
      _ ≤ 4 ^ (k + 1) * m.descFactorial (k + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial m (k + 1))
      _ = c * m.choose (k + 1) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]

/--
Resolved true: erdosproblems.com/53 records that Chang solved the problem in this form. Source: T.
F. Bloom, Erdős Problems, Problem #53, https://www.erdosproblems.com/53 (status PROVED (LEAN));
resolution: M.-C. Chang, The Erdős-Szemerédi problem on sum set and product set, Annals of Math.
(2003), 939-957, erdosproblems.com/53: solved in this form by Chang,
https://www.erdosproblems.com/53.
-/
theorem sumsOrProductsPolynomialGrowth_holds : sumsOrProductsPolynomialGrowth := by
  intro k
  obtain ⟨N, hN⟩ := exists_forall_pow_lt k
  refine ⟨N, fun A hA => ?_⟩
  obtain ⟨M, hM, hsum, hprod⟩ := hN _ hA
  by_cases h : ∀ p, #((A.erase 0).image (exponents · p)) ≤ M
  · exact Nat.le_of_lt_succ (hprod.trans_le (choose_le_card_sumsAndProducts hM h k))
  · obtain ⟨p, hp⟩ := not_forall.mp h
    exact Nat.le_of_lt_succ (hsum.trans_le (two_pow_le_card_sumsAndProducts hM (not_le.mp hp)))

end MathlibExt.NumberTheory.SumsOrProductsDistinctElementsErdosProblem53Wanted
