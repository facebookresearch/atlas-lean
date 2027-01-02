/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.OneRelatorCoherence.Subword

/-!
# The support of a Fox derivative along a simple loop
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

open MathlibExt.GroupTheory.FoxCalculus renaming deriv → fox

open MonoidAlgebra

variable {X G Q : Type} [DecidableEq X] [Group G] [Group Q] {K : Type} [Field K]

private def EdgeAt (x : X) (A B : List (X × Bool)) : Prop :=
  (∃ C, B = (x, true) :: C) ∨ (∃ C, A = C ++ [(x, false)])

private theorem edge_of_fox (φ : FreeGroup X →* G) (x : X) (L : List (X × Bool)) (g : G)
    (hg : g ∈ (fox K φ x (FreeGroup.mk L)).coeff.support) :
    ∃ A B, L = A ++ B ∧ EdgeAt x A B ∧ φ (FreeGroup.mk A) = g := by
  classical
  induction L generalizing g with
  | nil => simp [← FreeGroup.one_eq_mk, fox_one] at hg
  | cons a L ih =>
    rw [← List.singleton_append, ← FreeGroup.mul_mk, fox_mul, coeff_add] at hg
    rcases Finset.mem_union.mp (Finsupp.support_add hg) with h | h
    · obtain ⟨y, b⟩ := a
      by_cases hy : y = x
      · subst y
        cases b with
        | true =>
          change g ∈ (fox K φ x (FreeGroup.of x)).coeff.support at h
          rw [fox_of, ite_eq_left rfl, one_def, coeff_single] at h
          have hg' := Finsupp.support_single_subset h
          rw [Finset.mem_singleton] at hg'
          exact ⟨[], _, rfl, .inl ⟨L, rfl⟩, by rw [← FreeGroup.one_eq_mk, map_one, hg']⟩
        | false =>
          change g ∈ (fox K φ x (FreeGroup.of x)⁻¹).coeff.support at h
          rw [fox_inv, fox_of, ite_eq_left rfl, mul_one, coeff_neg, Finsupp.support_neg,
            coeff_single] at h
          have hg' := Finsupp.support_single_subset h
          rw [Finset.mem_singleton] at hg'
          refine ⟨[(x, false)], L, rfl, .inr ⟨[], rfl⟩, ?_⟩
          change φ (FreeGroup.of x)⁻¹ = g
          rw [map_inv, hg']
      · cases b with
        | true =>
          change g ∈ (fox K φ x (FreeGroup.of y)).coeff.support at h
          simp [fox_of, hy] at h
        | false =>
          change g ∈ (fox K φ x (FreeGroup.of y)⁻¹).coeff.support at h
          simp [fox_inv, fox_of, hy] at h
    · rw [Finsupp.mem_support_iff, coeff_single_mul_apply, one_mul] at h
      obtain ⟨A, B, he, ha, hp⟩ := ih _ (Finsupp.mem_support_iff.mpr h)
      refine ⟨a :: A, B, by rw [he, List.cons_append], ?_, ?_⟩
      · rcases ha with h | ⟨C, hc⟩
        · exact .inl h
        exact .inr ⟨a :: C, by rw [hc, List.cons_append]⟩
      · rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, hp, mul_inv_cancel_left]

omit [DecidableEq X] in
private theorem prefix_collision (φ : FreeGroup X →* Q) (L A B C D : List (X × Bool))
    (hL : Simple L φ) (hab : L = A ++ B) (hcd : L = C ++ D)
    (he : φ (FreeGroup.mk A) = φ (FreeGroup.mk C)) (hl : A.length ≤ C.length) :
    A = C ∨ (A = [] ∧ D = []) := by
  have hp : A <+: C := by
    have h : A = C.take A.length := by
      calc A = L.take A.length := by rw [hab, List.take_left]
           _ = C.take A.length := by rw [hcd, List.take_append_of_le_length hl]
    exact h ▸ List.take_prefix _ _
  obtain ⟨U, rfl⟩ := hp
  by_cases hu : U = []
  · exact .inl (by rw [hu, List.append_nil])
  right
  have h0 : φ (FreeGroup.mk U) = 1 := by
    rw [← FreeGroup.mul_mk, map_mul] at he
    exact mul_left_cancel ((he.symm).trans (mul_one _).symm)
  have hlen : ¬ U.length < L.length := fun h => hL A U D hcd hu h h0
  rw [hcd, List.length_append, List.length_append] at hlen
  exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩

omit [DecidableEq X] in
private theorem edge_endpoints (L A B C D : List (X × Bool)) (x : X)
    (hr : FreeGroup.IsCyclicallyReduced L) (hab : L = A ++ B) (hcd : L = C ++ D)
    (ha : EdgeAt x A B) (hc : EdgeAt x C D) (h : A = [] ∧ D = []) : False := by
  obtain ⟨rfl, rfl⟩ := h
  rcases ha with ⟨U, rfl⟩ | ⟨U, h⟩
  · rcases hc with ⟨V, h⟩ | ⟨V, rfl⟩
    · contradiction
    have he := hr.2 (x, false) (by simp [hcd]) (x, true) (by simp [hab]) rfl
    contradiction
  · simp at h

-- The support maps injectively under a projection for which the cyclically reduced loop is
-- simple.
theorem fox_support_inj (φ : FreeGroup X →* G) (π : G →* Q) (L : List (X × Bool))
    (hL : Simple L (π.comp φ)) (hr : FreeGroup.IsCyclicallyReduced L) (x : X) :
    Set.InjOn π ((fox K φ x (FreeGroup.mk L)).coeff.support : Set G) := by
  intro g hg h hh he
  obtain ⟨A, B, hab, ha, rfl⟩ := edge_of_fox (K := K) φ x L g hg
  obtain ⟨C, D, hcd, hc, rfl⟩ := edge_of_fox (K := K) φ x L h hh
  rcases le_total A.length C.length with hl | hl
  · rcases prefix_collision _ _ _ _ _ _ hL hab hcd he hl with rfl | ht
    · rfl
    exact False.elim (edge_endpoints _ _ _ _ _ _ hr hab hcd ha hc ht)
  · rcases prefix_collision _ _ _ _ _ _ hL hcd hab he.symm hl with rfl | ht
    · rfl
    exact False.elim (edge_endpoints _ _ _ _ _ _ hr hcd hab hc ha ht)

private theorem fox_head_ne (K : Type) [Field K] (φ : FreeGroup X →* G) (x : X) (b : Bool)
    (L : List (X × Bool)) (hL : Simple ((x, b) :: L) φ)
    (hr : FreeGroup.IsCyclicallyReduced ((x, b) :: L)) :
    fox K φ x (FreeGroup.mk ((x, b) :: L)) ≠ 0 := by
  classical
  intro h
  rw [← List.singleton_append, ← FreeGroup.mul_mk, fox_mul] at h
  cases b with
  | true =>
    change fox K φ x (FreeGroup.of x) + single (φ (FreeGroup.of x)) 1 *
      fox K φ x (FreeGroup.mk L) = 0 at h
    rw [fox_of, ite_eq_left rfl] at h
    have h₁ := congrArg (fun z : MonoidAlgebra K G => z.coeff 1) h
    simp only [coeff_add, Finsupp.add_apply, coeff_single_mul_apply, one_mul, mul_one,
      coeff_zero, Finsupp.zero_apply, one_def, coeff_single, Finsupp.single_eq_same] at h₁
    have hne : (φ (FreeGroup.of x))⁻¹ ∈ (fox K φ x (FreeGroup.mk L)).coeff.support := by
      apply Finsupp.mem_support_iff.mpr
      intro h0
      rw [h0, add_zero] at h₁
      exact one_ne_zero h₁
    obtain ⟨A, B, he, ha, hp⟩ := edge_of_fox (K := K) φ x L _ hne
    have h0 : φ (FreeGroup.mk ((x, true) :: A)) = 1 := by
      rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, hp]
      exact mul_inv_cancel _
    have hb : B = [] := by
      by_contra hb
      have := List.length_pos_iff.mpr hb
      apply hL [] ((x, true) :: A) B (by simp [he]) (by simp) _ h0
      rw [he, List.length_cons, List.length_cons, List.length_append]
      omega
    subst B
    rcases ha with ⟨_, e⟩ | ⟨C, hA⟩
    · contradiction
    have h₀ : ((x, true) :: L) = [] ++ ((x, true) :: L) := rfl
    exact edge_endpoints _ [] _ (((x, true) :: C) ++ [(x, false)]) [] x hr h₀
      (by simp [he, hA]) (.inl ⟨L, rfl⟩) (.inr ⟨_, rfl⟩) ⟨rfl, rfl⟩
  | false =>
    change fox K φ x (FreeGroup.of x)⁻¹ + single (φ (FreeGroup.of x)⁻¹) 1 *
      fox K φ x (FreeGroup.mk L) = 0 at h
    rw [fox_inv, fox_of, ite_eq_left rfl, mul_one, map_inv] at h
    have h₁ := congrArg (fun z : MonoidAlgebra K G => z.coeff (φ (FreeGroup.of x))⁻¹) h
    simp only [coeff_add, Finsupp.add_apply, coeff_single_mul_apply, one_mul, inv_mul_cancel,
      coeff_zero, Finsupp.zero_apply, coeff_neg, Finsupp.neg_apply, coeff_single,
      Finsupp.single_eq_same] at h₁
    have hne : 1 ∈ (fox K φ x (FreeGroup.mk L)).coeff.support := by
      apply Finsupp.mem_support_iff.mpr
      intro h0
      rw [h0, add_zero, neg_eq_zero] at h₁
      exact one_ne_zero h₁
    obtain ⟨A, B, he, ha, hp⟩ := edge_of_fox (K := K) φ x L _ hne
    have hA : A = [] := by
      by_contra hA
      apply hL [(x, false)] A B (by simp [he]) hA _ hp
      rw [he, List.length_cons, List.length_append]; omega
    subst A
    rcases ha with ⟨C, hB⟩ | ⟨_, h⟩
    · have hred := hr.isReduced
      rw [FreeGroup.IsReduced, List.isChain_cons] at hred
      have := hred.1 (x, true) (by simp [he, hB]) rfl
      contradiction
    · simp at h

-- Some Fox derivative of the nonempty cyclically reduced simple loop is nonzero.
theorem simple_fox_exists (K : Type) [Field K] (φ : FreeGroup X →* G) (r : FreeGroup X)
    (hr : FreeGroup.IsCyclicallyReduced r.toWord) (hne : r ≠ 1) (hs : Simple r.toWord φ) :
    ∃ x, fox K φ x r ≠ 0 := by
  have hn : r.toWord ≠ [] := fun h => hne (FreeGroup.toWord_eq_nil_iff.mp h)
  obtain ⟨⟨x, b⟩, L, he⟩ := List.exists_cons_of_ne_nil hn
  refine ⟨x, ?_⟩
  rw [he] at hs hr
  have h := fox_head_ne K φ x b L hs hr
  rwa [← he, FreeGroup.mk_toWord] at h

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal
