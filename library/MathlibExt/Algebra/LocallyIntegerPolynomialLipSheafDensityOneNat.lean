/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial
import MathlibExt.Algebra.LocallyIntegerPolynomialCircuitCoeffDen

/-!
# Locally integer polynomial functions on density-one sets of integers

Two sets of integers of natural density one (density measured on `[1, x]`) meet each
nonconstant integer arithmetic progression infinitely often. The two-set gluing theorem then
glues finitely many density-one neighborhoods to prove the local-to-global characterization.
Borisov's Corollary 4 is the special case of sets of positive integers.

## References

* Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
  Article A41 (arXiv `2401.17955`, TeX source read), Corollary 4.
-/

open Polynomial Filter Topology

namespace MetaMathlibExt

private theorem densityOne_nat_few_missing {W : Set ℤ}
    (hW : Tendsto (fun x : ℕ => ((W ∩ Set.Icc 1 (x : ℤ)).ncard : ℝ) / x)
      atTop (𝓝 1)) {K : ℕ} :
    ∀ᶠ n : ℕ in atTop, 4 * (Set.Icc 1 ((K * n : ℕ) : ℤ) \ W).ncard ≤ n := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine Eventually.of_forall fun n => ?_
    simp
  have hk : (0 : ℝ) < 4 * K := by positivity
  obtain ⟨N, hN⟩ :=
    (hW.eventually_const_lt (sub_lt_self 1 (one_div_pos.mpr hk))).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn0
  let x := K * n
  let I := Set.Icc 1 (x : ℤ)
  have hx : N ≤ x := hn.trans (Nat.le_mul_of_pos_left n hK)
  have hx0 : (0 : ℝ) < x := by positivity
  have hlt := (lt_div_iff₀ hx0).mp (hN x hx)
  have hcard : I.ncard = x := by
    change (Set.Icc 1 (x : ℤ)).ncard = x
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  have hsum : ((W ∩ I).ncard : ℝ) + (I \ W).ncard = x := by
    exact_mod_cast (Set.inter_comm W I ▸ Set.ncard_inter_add_ncard_sdiff_eq_ncard I W
      (Set.finite_Icc ..)).trans hcard
  change (1 - 1 / (4 * (K : ℝ))) * (x : ℝ) < ((W ∩ I).ncard : ℝ) at hlt
  have hmiss : (4 * K : ℝ) * (I \ W).ncard < x := by
    rw [mul_comm]
    apply (lt_div_iff₀ hk).mp
    rw [sub_mul, one_mul, one_div_mul_eq_div] at hlt
    linarith
  have hnat : 4 * K * (I \ W).ncard ≤ K * n := by
    exact_mod_cast hmiss.le
  change 4 * (I \ W).ncard ≤ n
  apply Nat.le_of_mul_le_mul_left (c := K) _ hK
  convert hnat using 1; ring

private theorem infinite_densityOne_nat_inter_progression {A B : Set ℤ}
    (hA : Tendsto (fun x : ℕ => ((A ∩ Set.Icc 1 (x : ℤ)).ncard : ℝ) / x)
      atTop (𝓝 1))
    (hB : Tendsto (fun x : ℕ => ((B ∩ Set.Icc 1 (x : ℤ)).ncard : ℝ) / x)
      atTop (𝓝 1)) (a d : ℤ) (hd : d ≠ 0) :
    (A ∩ B ∩ {z | ∃ m : ℤ, z = a + d * m}).Infinite := by
  suffices key : ∀ a : ℤ, 0 < a → (A ∩ B ∩ {z | ∃ m : ℤ, z = a + d * m}).Infinite by
    let a' := a + d * (d * (|a| + 1))
    have hdd : 0 < d * d := mul_self_pos.mpr hd
    have ha' : 0 < a' := by
      have : d * (d * (|a| + 1)) = d * d * (|a| + 1) := by ring
      simp only [a', this]
      nlinarith [neg_abs_le a, abs_nonneg a]
    have hset : {z : ℤ | ∃ m : ℤ, z = a' + d * m} = {z | ∃ m : ℤ, z = a + d * m} := by
      ext z
      constructor
      · rintro ⟨m, rfl⟩; exact ⟨d * (|a| + 1) + m, by simp only [a']; ring⟩
      · rintro ⟨m, rfl⟩; exact ⟨m - d * (|a| + 1), by simp only [a']; ring⟩
    simpa only [hset] using key a' ha'
  intro a ha hfin
  let F := A ∩ B ∩ {z | ∃ m : ℤ, z = a + d * m}
  let K := a.natAbs + d.natAbs + 1
  obtain ⟨n, hA', hB', hn⟩ := ((densityOne_nat_few_missing hA (K := K)).and
    ((densityOne_nat_few_missing hB (K := K)).and
      (eventually_gt_atTop (2 * F.ncard + 1)))).exists
  let I := Set.Icc 1 ((K * n : ℕ) : ℤ)
  have hI : I.Finite := Set.finite_Icc ..
  have inside (i : ℕ) (hi : i < n) : a + |d| * i ∈ I := by
    constructor
    · have := mul_nonneg (abs_nonneg d) (Int.natCast_nonneg i)
      omega
    · calc a + |d| * (i : ℤ) ≤ |a| + |d| * i := by linarith [le_abs_self a]
           _ ≤ ((K * n : ℕ) : ℤ) := by
              simp only [K, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Int.natCast_natAbs]
              nlinarith [mul_nonneg (abs_nonneg a) (show (0 : ℤ) ≤ n - 1 by omega),
                mul_nonneg (abs_nonneg d) (show (0 : ℤ) ≤ n - i by omega)]
  have progression (i : ℕ) : ∃ m : ℤ, a + |d| * i = a + d * m := by
    by_cases h : 0 ≤ d
    · exact ⟨i, by rw [abs_of_nonneg h]⟩
    · exact ⟨-(i : ℤ), by rw [abs_of_neg (lt_of_not_ge h)]; ring⟩
  have cover : n ≤ (F ∪ ((I \ A) ∪ (I \ B))).ncard := by
    apply Set.le_ncard_of_inj_on_range (fun i : ℕ ↦ a + |d| * i) _ _
      (hfin.union (hI.sdiff.union hI.sdiff))
    · intro i hi
      by_cases h₁ : a + |d| * i ∈ A
      · by_cases h₂ : a + |d| * i ∈ B
        · exact Or.inl ⟨⟨h₁, h₂⟩, progression i⟩
        · exact Or.inr (.inr ⟨inside i hi, h₂⟩)
      · exact Or.inr (.inl ⟨inside i hi, h₁⟩)
    · intro i _ j _ hij
      exact_mod_cast mul_left_cancel₀ (abs_pos.mpr hd).ne' (add_left_cancel hij)
  have hbound := cover.trans ((Set.ncard_union_le ..).trans
    (Nat.add_le_add_left (Set.ncard_union_le ..) _))
  change 4 * (I \ A).ncard ≤ n at hA'
  change 4 * (I \ B).ncard ≤ n at hB'
  omega

@[expose] public section

/-- **Locally integer polynomial functions on density one sets of integers.** Say that a set
$S \subseteq \mathbb{Z}$ has natural density one if $\#(S \cap [1, x]) / x \to 1$ as the
natural number $x$ tends to infinity, and write $\mathrm{LIP}(S)$ for the ring of locally
integer polynomial (LIP) functions $S \to \mathbb{Z}$. Let $U \subseteq \mathbb{Z}$ have natural
density one and let $f : \mathbb{Z} \to \mathbb{Z}$. Then the restriction of $f$ to $U$ lies in
$\mathrm{LIP}(U)$ if and only if every $a \in U$ lies in some $W \subseteq U$ of natural density
one such that the restriction of $f$ to $W$ lies in $\mathrm{LIP}(W)$. The set $U$ need not
consist of positive integers: only its points in $[1, x]$ enter the density condition.

The special case where $U$ is a set of positive integers is Borisov's Corollary 4. In the
density one topology on the positive integers the nonempty open sets are the sets of natural
density one, so there this says that a function which is LIP on an open neighbourhood of each
point of a nonempty open set $U$ is LIP on $U$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Corollary 4 (`integers-2025-A41-cor-4`), stated there for sets of positive
integers. -/
public theorem lip_sheaf_densityOne_nat (U : Set ℤ)
    (hU : Tendsto (fun x : ℕ => ((U ∩ Set.Icc 1 (x : ℤ)).ncard : ℝ) / x) atTop (𝓝 1))
    (f : ℤ → ℤ) :
    (∀ a ∈ U, ∃ W ⊆ U, a ∈ W ∧
      Tendsto (fun x : ℕ => ((W ∩ Set.Icc 1 (x : ℤ)).ncard : ℝ) / x) atTop (𝓝 1) ∧
      W.domRestrict f ∈ lipSubring W) ↔ U.domRestrict f ∈ lipSubring U
    := by
  constructor
  · intro hlocal
    classical
    apply mem_lipSubring_iff.mpr
    intro S
    obtain hS | ⟨s, _⟩ := S.eq_empty_or_nonempty
    · subst S
      exact ⟨0, by simp⟩
    obtain ⟨A, hAU, _, hA, hfA⟩ := hlocal s s.property
    have cover (T : Finset U) : ∃ V : Set ℤ, A ⊆ V ∧ V ⊆ U ∧
        (∀ t ∈ T, (t : ℤ) ∈ V) ∧ V.domRestrict f ∈ lipSubring V := by
      induction T using Finset.induction_on with
      | empty => exact ⟨A, Set.Subset.rfl, hAU, by simp, hfA⟩
      | @insert b T _ ih =>
        obtain ⟨V, hAV, hVU, hT, hfV⟩ := ih
        obtain ⟨B, hBU, hb, hB, hfB⟩ := hlocal b b.property
        refine ⟨V ∪ B, hAV.trans Set.subset_union_left, Set.union_subset hVU hBU, ?_,
          lip_union_of_infinite_progression_intersections f hfV hfB ?_⟩
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact Or.inr hb
          · exact Or.inl (hT t ht)
        · intro a _ b _ hab
          have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
          have hinf := infinite_densityOne_nat_inter_progression hA hB a (b - a) hd
          exact hinf.mono (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left _ hAV))
    obtain ⟨V, _, _, hSV, hfV⟩ := cover S
    let lift (t : S) : V := ⟨(t.val : ℤ), hSV t.val t.property⟩
    obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hfV (S.attach.image lift)
    exact ⟨p, fun t ht ↦ hp (lift ⟨t, ht⟩) (Finset.mem_image_of_mem _ (S.mem_attach _))⟩
  · intro hf a ha
    exact ⟨U, Set.Subset.rfl, ha, hU, hf⟩

end

end MetaMathlibExt
