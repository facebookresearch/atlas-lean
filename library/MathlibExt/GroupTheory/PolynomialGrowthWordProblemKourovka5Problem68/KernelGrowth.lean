/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.Balls

/-!
# Degree drop for kernels of infinite cyclic quotients

The first `n` conjugates of a finite set cannot keep generating strictly larger subgroups:
otherwise their binary subproducts give exponentially many elements of quadratic length.
Apply this in both directions to the kernel letters. Counting disjoint translates of a kernel
ball by powers of a lift of the cyclic generator then lowers the growth bound by one degree.
-/

noncomputable section

namespace MathlibExt.GroupTheory.PolynomialGrowth

open Filter Topology

variable {G : Type} [Group G] {m : ℕ} (P : Group.Generators G (Fin m))

private def block (t : G) (A : Finset G) (n : ℕ) : Set G :=
  {x | ∃ i : ℕ, i < n ∧ ∃ b ∈ A, x = t ^ i * b * (t ^ i)⁻¹}

private lemma block_finite (t : G) (A : Finset G) (n : ℕ) : (block t A n).Finite := by
  refine (((Set.finite_Iio n).prod A.finite_toSet).image
    (fun p : ℕ × G => t ^ p.1 * p.2 * (t ^ p.1)⁻¹)).subset ?_
  rintro _ ⟨i, hi, b, hb, rfl⟩
  exact ⟨(i, b), ⟨hi, hb⟩, rfl⟩

private theorem no_quadratic_exponential (hp : P.HasPolynomialGrowth) (M : ℕ)
    (h : ∀ n : ℕ, 2 ^ n ≤ P.growth (M * n ^ 2)) : False := by
  obtain ⟨_, C, d, hg⟩ := hp
  let B : ℝ := C * ((M : ℝ) + 1) ^ d
  have hlim : Tendsto (fun n : ℕ => B * ((n : ℝ) ^ (2 * d) / 2 ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt (2 * d)
      (by norm_num : (1 : ℝ) < 2)).const_mul B
  obtain ⟨n, hn, hn'⟩ := ((hlim.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop 1)).exists
  have hl : 2 ^ n ≤ C * (M + 1) ^ d * n ^ (2 * d) := by
    rw [pow_mul, mul_assoc C, ← mul_pow]
    refine (h n).trans ((hg _).trans ?_)
    have hsq : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn'
    rw [add_mul, one_mul]
    gcongr
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hn
  unfold B at hn
  exact hn.not_ge (by exact_mod_cast hl)

private theorem finite_shifts (hp : P.HasPolynomialGrowth) (t : G) (A : Finset G) :
    ∃ n : ℕ, ∀ a ∈ A, t ^ n * a * (t ^ n)⁻¹ ∈ Subgroup.closure (block t A n) := by
  classical
  by_contra! h
  let M := P.wordLength t + A.sup P.wordLength
  let K (n : ℕ) := Subgroup.closure (block t A n)
  have aux (n : ℕ) : ∃ s : Finset G, s.card = 2 ^ n ∧
      ∀ g ∈ s, g ∈ K n ∧ P.wordLength g ≤ M * n ^ 2 := by
    induction n with
    | zero => exact ⟨{1}, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨s, hs, hs'⟩ := ih
      obtain ⟨a, ha, he⟩ := h n
      let b := t ^ n * a * (t ^ n)⁻¹
      have hb : b ∈ K (n + 1) := Subgroup.subset_closure ⟨n, by omega, a, ha, rfl⟩
      have hm : K n ≤ K (n + 1) := by
        apply Subgroup.closure_mono
        rintro x ⟨i, hi, hi'⟩
        exact ⟨i, by omega, hi'⟩
      have hl : M * n ^ 2 + P.wordLength b ≤ M * (n + 1) ^ 2 := by
        have h₁ := P.wordLength_mul_le (t ^ n * a) (t ^ n)⁻¹
        rw [P.wordLength_inv] at h₁
        unfold b M
        nlinarith [P.wordLength_mul_le (t ^ n) a, power_length P t n,
          (Finset.le_sup (f := P.wordLength) ha)]
      have hd : Disjoint s (s.image (· * b)) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
        exact he (((K n).mul_mem_cancel_left (hs' _ hy).1).mp (hs' _ hx).1)
      refine ⟨s ∪ s.image (· * b), ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _
          (show Function.Injective (fun x => x * b) from (Equiv.mulRight b).injective),
          hs, pow_succ, mul_two]
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact ⟨hm (hs' x hx).1, (hs' x hx).2.trans ((Nat.le_add_right _ _).trans hl)⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨(K _).mul_mem (hm (hs' _ hy).1) hb, (P.wordLength_mul_le _ _).trans
          ((add_le_add (hs' _ hy).2 le_rfl).trans hl)⟩
  apply no_quadratic_exponential P hp M
  intro n
  obtain ⟨s, hs, hs'⟩ := aux n
  rw [← hs, ← card_ball]
  exact Finset.card_le_card fun g hg => (mem_ball P).mpr (hs' g hg).2

private lemma forward (hp : P.HasPolynomialGrowth) (t : G) (A : Finset G) :
    ∃ n : ℕ, ∀ i : ℕ, ∀ a ∈ A, t ^ i * a * (t ^ i)⁻¹ ∈ Subgroup.closure (block t A n) := by
  obtain ⟨n, hn⟩ := finite_shifts P hp t A
  let K := Subgroup.closure (block t A n)
  have hle (i : ℕ) (hi : i ≤ n) (a : G) (ha : a ∈ A) : t ^ i * a * (t ^ i)⁻¹ ∈ K := by
    rcases hi.eq_or_lt with rfl | h
    · exact hn a ha
    exact Subgroup.subset_closure ⟨i, h, a, ha, rfl⟩
  have hstep (i : ℕ) (a : G) : MulAut.conj t (t ^ i * a * (t ^ i)⁻¹) =
      t ^ (i + 1) * a * (t ^ (i + 1))⁻¹ := by
    simp [MulAut.conj_apply, pow_succ', mul_assoc]
  have hinv : K ≤ K.comap (MulAut.conj t).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, hi, a, ha, rfl⟩
    change MulAut.conj t _ ∈ K
    rw [hstep]
    exact hle _ hi a ha
  refine ⟨n, fun i a ha => ?_⟩
  induction i with
  | zero => exact hle _ (Nat.zero_le _) a ha
  | succ i ih => rw [← hstep]; exact hinv ih

variable (f : G →* Multiplicative ℤ) (hf : Function.Surjective f)

include hf

private theorem kernel_fg (hp : P.HasPolynomialGrowth) : Group.FG f.ker := by
  classical
  obtain ⟨t, ht⟩ := hf (Multiplicative.ofAdd 1)
  let h (s : G) := (f s).toAdd
  let A := (ball P 1).image fun s => s * (t ^ h s)⁻¹
  obtain ⟨p, hp'⟩ := forward P hp t A
  obtain ⟨q, hq'⟩ := forward P hp t⁻¹ A
  let B := block t A p ∪ block t⁻¹ A q
  let K := Subgroup.closure B
  have height (z : ℤ) : f (t ^ z) = Multiplicative.ofAdd z := by
    rw [map_zpow, ht, ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]
  have sub (g : G) (n : ℕ) : block g A n ⊆ (f.ker : Set G) := by
    rintro _ ⟨i, hi, a, ha, rfl⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, height]
    change f (g ^ i) * (f s * (f s)⁻¹) * (f (g ^ i))⁻¹ = 1
    simp
  have hK : K ≤ f.ker := (Subgroup.closure_le _).mpr (Set.union_subset (sub _ _) (sub _ _))
  have all (i : ℤ) (a : G) (ha : a ∈ A) : t ^ i * a * (t ^ i)⁻¹ ∈ K := by
    rcases le_total 0 i with hi | hi
    · have hh : t ^ i = t ^ i.toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg hi]
      rw [hh]
      exact Subgroup.closure_mono Set.subset_union_left (hp' _ _ ha)
    · have hh : t ^ i = t⁻¹ ^ (-i).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_zpow, inv_inv]
      rw [hh]
      exact Subgroup.closure_mono Set.subset_union_right (hq' _ _ ha)
  have collect (l : List (Fin m × Bool)) (i : ℤ) :
      ∃ j : ℤ, t ^ i * P.wordProd l * (t ^ j)⁻¹ ∈ K := by
    induction l generalizing i with
    | nil => exact ⟨i, by simp⟩
    | cons a l ih =>
      obtain ⟨k, b⟩ := a
      let s := cond b (P.val k) (P.val k)⁻¹
      obtain ⟨j, hj⟩ := ih (i + h s)
      have hs := all i _ (Finset.mem_image.mpr ⟨s, letter_mem P k b, rfl⟩)
      refine ⟨j, ?_⟩
      rw [P.wordProd_cons]
      have he := K.mul_mem hs hj
      rw [zpow_add] at he
      simpa [mul_assoc, s] using he
  rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
  refine ⟨B, le_antisymm hK ?_, (block_finite _ _ _).union (block_finite _ _ _)⟩
  intro x hx
  obtain ⟨l, rfl⟩ := P.wordProd_surjective x
  obtain ⟨j, hj⟩ := collect l 0
  rw [zpow_zero, one_mul] at hj
  have he := MonoidHom.mem_ker.mp (hK hj)
  rw [map_mul, MonoidHom.mem_ker.mp hx, one_mul, map_inv, inv_eq_one, height] at he
  have hj0 : j = 0 := congrArg Multiplicative.toAdd he
  simpa [hj0] using hj

/-- Passing to the kernel of a surjection onto the infinite cyclic group preserves finite
generation and lowers a positive polynomial growth bound by one degree. -/
public theorem kernel_growth {d C : ℕ} (hg : ∀ r, P.growth r ≤ C * (r + 1) ^ (d + 1)) :
    ∃ (n : ℕ) (Q : Group.Generators f.ker (Fin n)) (C' : ℕ),
      ∀ r, Q.growth r ≤ C' * (r + 1) ^ d := by
  have hfg := kernel_fg P f hf ⟨P.finite_wordLength_le, C, d + 1, hg⟩
  obtain ⟨n, ⟨Q⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp hfg
  obtain ⟨t, ht⟩ := hf (Multiplicative.ofAdd 1)
  obtain ⟨K, hK⟩ := P.exists_wordLength_le_mul_of_monoidHom Q f.ker.subtype
  let M := K + P.wordLength t
  refine ⟨n, Q, C * (M + 1) ^ (d + 1), fun r => ?_⟩
  let D := {g : f.ker // Q.wordLength g ≤ r}
  have := Q.finite_wordLength_le r
  have := P.finite_wordLength_le (M * r)
  let F (p : D × Fin (r + 1)) : {g : G // P.wordLength g ≤ M * r} :=
    ⟨p.1.val.val * t ^ p.2.val, by
      apply (P.wordLength_mul_le _ _).trans
      unfold M
      rw [add_mul, mul_comm (P.wordLength t)]
      exact Nat.add_le_add ((hK _).trans (Nat.mul_le_mul_left _ p.1.property))
        ((power_length P _ _).trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ p.2.isLt)))⟩
  have hv (p : D × Fin (r + 1)) : (f (F p).val).toAdd = (p.2.val : ℤ) := by
    change (f (p.1.val.val * t ^ p.2.val)).toAdd = _
    rw [map_mul, MonoidHom.mem_ker.mp p.1.val.property, one_mul, map_pow, ht, toAdd_pow,
      toAdd_ofAdd, nsmul_eq_mul, mul_one]
  have hi : Function.Injective F := by
    rintro ⟨a, i⟩ ⟨b, j⟩ he
    have hij : (i.val : ℤ) = j.val := (hv (a, i)).symm.trans (he ▸ hv (b, j))
    obtain rfl := Fin.ext (by exact_mod_cast hij : i.val = j.val)
    have he' : a.val.val * t ^ i.val = b.val.val * t ^ i.val := congrArg Subtype.val he
    exact Prod.ext (Subtype.ext (Subtype.ext (mul_right_cancel he'))) rfl
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
  calc
    Q.growth r * (r + 1) = Nat.card (D × Fin (r + 1)) := by rw [Nat.card_prod, Nat.card_fin]; rfl
    _ ≤ P.growth (M * r) := Nat.card_le_card_of_injective F hi
    _ ≤ C * (M * r + 1) ^ (d + 1) := hg _
    _ ≤ C * ((M + 1) * (r + 1)) ^ (d + 1) := by gcongr; nlinarith
    _ = _ := by rw [mul_pow, pow_succ (r + 1), ← mul_assoc, ← mul_assoc]

end MathlibExt.GroupTheory.PolynomialGrowth
