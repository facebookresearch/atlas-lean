/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.UnbalProof
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.RobustProof

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

open MvPolynomial Filter Real

namespace Core

variable (d n : ℕ)

open Classical in
/-- For `3 ≤ d ≤ n`, `n ≥ 4` and every `ε > 0`, there is a cutoff `w` such that for all sufficiently
large `A`, at most `ε A^N` integer coefficient vectors of length at most `A` give forms soluble over
`ℝ` and at every prime `p ≤ w` but with no nonzero rational zero. Here `N` is the number of
monomials. -/
private theorem sparse_core (hd : 3 ≤ d) (h₁ : d ≤ n) (hn : 4 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℕ, ∀ᶠ A : ℝ in atTop,
      (((forms d n A).filter fun a => SmallLocal n w (form d n a) ∧
        ¬ HasSolutionsIn (form d n a) ℚ).card : ℝ) ≤ ε * A ^ Fintype.card (Mon d n) := by
  obtain ⟨c₀, hc₀, τ₀, hτ₀, hR⟩ := robust_proof hd h₁ hn (ε / 3) (by positivity)
  obtain ⟨Q, hQ, hU⟩ := unbalanced_proof hd h₁ hn (ε / 3) c₀ (by positivity) hc₀
  obtain ⟨w, k, hk, τ, hτ, hττ₀, hV⟩ :=
    variance_proof d n hd h₁ hn Q (ε * c₀ ^ 2 / 12) τ₀ hQ (by positivity) hτ₀
  have hM : 1 ≤ modulus w k := by
    unfold modulus
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero)
  refine ⟨w, ?_⟩
  filter_upwards [hR w k hk τ hτ hττ₀, hU (modulus w k) hM τ hτ, hV, eventually_gt_atTop 0]
    with A hRA hUA hVA hA
  set S := size d n A
  have hS : 0 < S := size_pos d n hA
  set X := pts n (scale d n A)
  set Xb := balPts n (scale d n A) (Q * scale d n A ^ ((1 : ℝ) / n))
  set M := modulus w k
  set T := τ * A * scale d n A ^ d
  set F := forms d n A
  set E := F.filter fun a => SmallLocal n w (form d n a) ∧ ¬ HasSolutionsIn (form d n a) ℚ
  have hXb : ∀ x ∈ Xb, x ≠ 0 := fun x hx =>
    prim_ne n ((mem_pts n).mp (Finset.mem_filter.mp hx).1).1
  set E₁ := F.filter fun a => SmallLocal n w (form d n a) ∧ near d n X M T a < c₀ * S
  set E₂ := F.filter fun a => c₀ / 2 * S ≤ near d n X M T a - near d n Xb M T a
  set E₃ := F.filter fun a => c₀ / 2 * S ≤ |zeros d n Xb a - near d n Xb M T a|
  have hsub : E ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro a ha
    obtain ⟨haF, hsl, hq⟩ := Finset.mem_filter.mp ha
    by_cases h1 : near d n X M T a < c₀ * S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haF, hsl, h1⟩))
    by_cases h2 : c₀ / 2 * S ≤ near d n X M T a - near d n Xb M T a
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haF, h2⟩))
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haF, ?_⟩)
    rw [zeros_eq_zero d n hXb hq, zero_sub, abs_neg]
    push Not at h1 h2
    exact (by linarith : c₀ / 2 * S ≤ near d n Xb M T a).trans (le_abs_self _)
  have h3 : (E₃.card : ℝ) ≤ ε / 3 * A ^ Fintype.card (Mon d n) := by
    have hc := card_filter_mul_le F (fun a => (zeros d n Xb a - near d n Xb M T a) ^ 2)
      (fun _ _ => sq_nonneg _) ((c₀ / 2 * S) ^ 2)
      (fun a => c₀ / 2 * S ≤ |zeros d n Xb a - near d n Xb M T a|) (fun a _ h => by
        rw [← sq_abs (zeros d n Xb a - near d n Xb M T a)]
        exact pow_le_pow_left₀ (by positivity) h 2)
    have hpos : 0 < (c₀ / 2 * S) ^ 2 := by positivity
    have := hc.trans hVA
    rw [← le_div_iff₀ hpos] at this
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  calc (E.card : ℝ) ≤ ((E₁ ∪ E₂ ∪ E₃).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ E₁.card + E₂.card + E₃.card := by
        exact_mod_cast (Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ ε / 3 * A ^ Fintype.card (Mon d n) + ε / 3 * A ^ Fintype.card (Mon d n) +
        ε / 3 * A ^ Fintype.card (Mon d n) := by gcongr
    _ = ε * A ^ Fintype.card (Mon d n) := by ring

open Classical in
/-- For `3 ≤ d ≤ n`, `(d,n) ≠ (3,3)` and every `ε > 0`, some cutoff `w` makes the primitive lattice
proportion passing `SmallLocal n w` but lacking a nonzero rational zero eventually at most `ε`. -/
lemma core_of_sparse (hd : 3 ≤ d) (h₁ : d ≤ n) (h₂ : (d, n) ≠ (3, 3)) :
    ∀ ε : ℝ, 0 < ε → ∃ w : ℕ, ∀ᶠ A : ℝ in atTop,
      latticeRatio d n (fun f => SmallLocal n w f ∧ ¬ HasSolutionsIn f ℚ) A ≤ ε := by
  intro ε hε
  have hn : 4 ≤ n := by
    by_contra h
    exact h₂ (Prod.ext (by dsimp; omega) (by dsimp; omega))
  obtain ⟨c, hc, hlow⟩ := lattice_lower d n (by omega) h₁
  obtain ⟨w, hw⟩ := sparse_core d n hd h₁ hn (ε / c) (by positivity)
  refine ⟨w, ?_⟩
  filter_upwards [hw, hlow, eventually_gt_atTop 0] with A hA hl hA0
  have hsub : lattice d n (fun f => SmallLocal n w f ∧ ¬ HasSolutionsIn f ℚ) A ⊆
      ↑((forms d n A).filter fun a => SmallLocal n w (form d n a) ∧
        ¬ HasSolutionsIn (form d n a) ℚ) := by
    intro a ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, forms, Set.Finite.mem_toFinset]
    exact ⟨ha.2.1, ha.2.2⟩
  have hnum := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hnum
  have hN : 0 < A ^ Fintype.card (Mon d n) := by positivity
  have hden : 0 < ((lattice d n (fun _ => True) A).ncard : ℝ) := by
    have : 0 < c * (lattice d n (fun _ => True) A).ncard := hN.trans_le hl
    exact pos_of_mul_pos_right this hc.le
  unfold latticeRatio
  rw [div_le_iff₀ hden]
  calc ((lattice d n (fun f => SmallLocal n w f ∧ ¬ HasSolutionsIn f ℚ) A).ncard : ℝ)
      ≤ ε / c * A ^ Fintype.card (Mon d n) := by
        refine le_trans ?_ hA
        exact_mod_cast hnum
    _ ≤ ε / c * (c * (lattice d n (fun _ => True) A).ncard) := by gcongr
    _ = ε * (lattice d n (fun _ => True) A).ncard := by field_simp

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
