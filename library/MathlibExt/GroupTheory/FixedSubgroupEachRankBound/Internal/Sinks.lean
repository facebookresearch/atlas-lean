/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.TreeSize
import Mathlib.Data.Set.Finite.Lemmas
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.EdgeOrder
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Runs

/-!
# Runs along a nearly preserved path

Let a path have disjoint initial and final parts `A` and `B`, both nonempty. Suppose that no edge of
the path outside `A` and `B` separates an end of the path from the image of this end, and that no
edge of the path except perhaps the first and the last one lies on its own image. A run is a
sequence of edges of the path, each on the image of the previous one. Then there are a run from `A`
and a run from `B` whose last edges are different and have a common vertex.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

namespace Tree

variable {G : Type} [Group G] {V J : Type} [MulAction G V] {T : Tree G V J}

private theorem pth_antisymm {s a b : G × J} (h : a ∈ T.pth s b) (h' : b ∈ T.pth s a) : a = b := by
  by_contra hne
  obtain ⟨p, hp⟩ := mid_nonempty (T := T) hne
  rw [mem_mid] at hp
  rcases dirE_of_mem_pth h p with h1 | h1
  · rcases dirE_of_mem_pth h' p with h2 | h2
    · exact hp (h1.trans h2.symm)
    · exact hp h2.symm
  · exact hp h1

private theorem ncard_pth_lt {s a b : G × J} (h : a ∈ T.pth s b) (hne : a ≠ b) :
    (T.pth s a).ncard < (T.pth s b).ncard := by
  refine Set.ncard_lt_ncard ⟨fun e he => (pth_trans h he).1, fun hsub => ?_⟩ (T.pth_finite _ _)
  exact hne (pth_antisymm h (hsub (right_mem_pth _ _)))

-- A set of edges of a path with a member has a first member.
private theorem exists_first_mem {s t : G × J} {A : Set (G × J)} (hA : A ⊆ T.pth s t)
    (hne : A.Nonempty) : ∃ a ∈ A, ∀ d ∈ A, a ∈ T.pth s d := by
  obtain ⟨a, ha, ha'⟩ := Set.exists_min_image A (fun d => (T.pth s d).ncard)
    ((T.pth_finite s t).subset hA) hne
  refine ⟨a, ha, fun d hd => ?_⟩
  rcases pth_total (hA ha) (hA hd) with h | h
  · exact h
  · by_contra hcon
    have hne : d ≠ a := by rintro rfl; exact hcon (right_mem_pth _ _)
    have := ncard_pth_lt h hne
    have := ha' d hd
    omega

end Tree

namespace Rep

variable {G : Type} [Group G] {α : G ≃* G} {J : Type} {r : Rep α J}

-- The edge `c` is the first edge of the path from `s` to `t` whose image contains `e`.
private def FH (r : Rep α J) (s t e c : G × J) : Prop :=
  c ∈ r.T.pth s t ∧ e ∈ r.im c ∧ ∀ c' ∈ r.T.pth s t, e ∈ r.im c' → c ∈ r.T.pth s c'

/-- The path from `x` to `y` has the first edge `s`, the last edge `t`, an initial part `A` and a
disjoint final part `B`. No edge of it outside `A` and `B` separates an end of the path from the
image of this end, and no edge of it except perhaps `s` and `t` lies on its own image. -/
public structure Ends (r : Rep α J) (s t : G × J) (x y : r.V) (A B : Set (G × J)) : Prop where
  dx : r.T.Dir x y s
  dy : r.T.Dir y x t
  sA : s ∈ A
  tB : t ∈ B
  A_sub : A ⊆ r.T.pth s t
  B_sub : B ⊆ r.T.pth s t
  A_down : ∀ e ∈ A, ∀ c ∈ r.T.pth s e, c ∈ A
  B_up : ∀ e ∈ B, ∀ c ∈ r.T.pth e t, c ∈ B
  disj : ∀ e ∈ A, e ∉ B
  sdx : ∀ e ∈ r.T.pth s t, e ∉ A → e ∉ B → r.T.sd e (r.f x) = r.T.sd e x
  sdy : ∀ e ∈ r.T.pth s t, e ∉ A → e ∉ B → r.T.sd e (r.f y) = r.T.sd e y
  no_fix : ∀ e ∈ r.T.pth s t, e ≠ s → e ≠ t → e ∉ r.im e

namespace Ends

-- In this namespace the path from `x` to `y` satisfies `Ends`.
variable {s t : G × J} {x y : r.V} {A B : Set (G × J)} (H : r.Ends s t x y A B)
include H

private theorem exists_FH {e : G × J} (he : e ∈ r.T.pth s t) (hA : e ∉ A) (hB : e ∉ B) :
    ∃ c, FH r s t e c := by
  have hP := Tree.pth_eq H.dx H.dy
  have h1 : e ∈ r.T.sep (r.f x) (r.f y) := by
    rw [Tree.mem_sep, H.sdx e he hA hB, H.sdy e he hA hB]
    rw [hP] at he; exact he
  obtain ⟨c, hc, hec⟩ := exists_im h1
  rw [← hP] at hc
  obtain ⟨c₀, ⟨hc₀, hec₀⟩, h2⟩ := Tree.exists_first_mem (T := r.T) (s := s) (t := t)
    (A := {c | c ∈ r.T.pth s t ∧ e ∈ r.im c}) (fun c hc => hc.1) ⟨c, hc, hec⟩
  exact ⟨c₀, hc₀, hec₀, fun c' hc' hec' => h2 c' ⟨hc', hec'⟩⟩

private theorem FH_mono {e e₁ c c₁ : G × J} (he : e ∈ r.T.pth s t) (hA : e ∉ A) (hB : e ∉ B)
    (hee : e ∈ r.T.pth s e₁) (he₁ : e₁ ∈ r.T.pth s t)
    (hc : FH r s t e c) (hc₁ : FH r s t e₁ c₁) (hA₁ : e₁ ∉ A) (hB₁ : e₁ ∉ B) :
    c ∈ r.T.pth s c₁ := by
  have hP := Tree.pth_eq H.dx H.dy
  obtain ⟨h1, h2, h3⟩ := hc₁
  have h1' : c₁ ∈ r.T.sep x y := by rw [← hP]; exact h1
  obtain ⟨u, hj, hu1, hu2, hu3, hu4⟩ := Tree.ends_far h1'
  set v := r.T.far x c₁ with hv
  have hPc : r.T.pth s c₁ = r.T.sep x v :=
    Tree.pth_eq (H.dx.of_btw hu2 (Tree.far_ne x c₁))
      ⟨r.T.at_far x c₁, by rw [r.T.sep_comm]; exact r.T.mem_sep_far x c₁⟩
  -- the image of `x → v` passes `e₁`
  have h4 : e₁ ∈ r.T.sep (r.f x) (r.f v) := by
    by_contra h5
    have h6 : e₁ ∈ r.T.sep (r.f x) (r.f u) := by
      rw [im_eq hj, Tree.mem_sep] at h2
      rw [Tree.mem_sep, not_not] at h5
      rw [Tree.mem_sep, h5]; exact h2.symm
    obtain ⟨c', hc', hec'⟩ := exists_im h6
    have h7 : c' ∈ r.T.pth s t := by rw [hP]; exact hu3 hc'
    have h8 := h3 c' h7 hec'
    have h9 : c' ∈ r.T.pth s c₁ := by rw [hPc]; exact hu1 hc'
    have h10 := Tree.pth_antisymm h9 h8
    subst h10
    refine Set.disjoint_left.1 hu1.disjoint hc' ?_
    rw [hj.sep]; rfl
  have h5 : e ∈ r.T.sep (r.f x) (r.f v) := by
    rcases eq_or_ne e e₁ with rfl | hne
    · exact h4
    have h6 := btw_of_at h4 (Or.inl rfl : r.T.At e₁ (r.T.src e₁))
    refine h6 ?_
    rw [Tree.mem_sep, H.sdx e he hA hB]
    have hes : e ≠ s := by rintro rfl; exact hA H.sA
    have h7 := (hee.resolve_left hes).resolve_left hne
    rwa [Tree.sd_at H.dx.1 (Ne.symm hes)]
  obtain ⟨c', hc', hec'⟩ := exists_im h5
  rw [← hPc] at hc'
  have h6 : c' ∈ r.T.pth s t := (Tree.pth_trans h1 hc').1
  exact (Tree.pth_trans hc' (hc.2.2 c' h6 hec')).1

-- The edge `e` lies in `A`, or it lies outside `A` and `B`, and the first edge of the path whose
-- image contains `e` lies between `s` and `e`.
private def Left (r : Rep α J) (s t : G × J) (A B : Set (G × J)) (e : G × J) : Prop :=
  e ∈ A ∨ (e ∉ A ∧ e ∉ B ∧ ∃ c, FH r s t e c ∧ c ∈ r.T.pth s e)

-- The edge `e` lies in `B`, or it lies outside `A` and `B`, and it lies between `s` and the first
-- edge of the path whose image contains `e`.
private def Right (r : Rep α J) (s t : G × J) (A B : Set (G × J)) (e : G × J) : Prop :=
  e ∈ B ∨ (e ∉ A ∧ e ∉ B ∧ ∃ c, FH r s t e c ∧ e ∈ r.T.pth s c)

private theorem left_or_right {e : G × J} (he : e ∈ r.T.pth s t) : Left r s t A B e ∨ Right r s t A
    B e := by
  by_cases hA : e ∈ A
  · exact Or.inl (Or.inl hA)
  by_cases hB : e ∈ B
  · exact Or.inr (Or.inl hB)
  obtain ⟨c, hc⟩ := H.exists_FH he hA hB
  rcases Tree.pth_total hc.1 he with h | h
  · exact Or.inl (Or.inr ⟨hA, hB, c, hc, h⟩)
  · exact Or.inr (Or.inr ⟨hA, hB, c, hc, h⟩)

private theorem ne_of_FH {e c : G × J} (he : e ∈ r.T.pth s t) (hA : e ∉ A) (hB : e ∉ B)
    (hc : FH r s t e c) : c ≠ e := by
  rintro rfl
  exact H.no_fix c he (by rintro rfl; exact hA H.sA) (by rintro rfl; exact hB H.tB) hc.2.1

private theorem left_run (k : ℕ) : ∀ e ∈ r.T.pth s t, (r.T.pth s e).ncard ≤ k → e ∉ B →
    Left r s t A B e → ∃ (m : ℕ) (a : ℕ → G × J), a m = e ∧ a 0 ∈ A ∧
      (∀ i < m, a (i + 1) ∈ r.im (a i)) ∧ (∀ i ≤ m, a i ∈ r.T.pth s t) ∧
      ∀ i, i + 1 = m → a i ∈ r.T.pth s e := by
  induction k with
  | zero =>
    intro e _ hk
    have := (Set.ncard_pos (r.T.pth_finite s e)).2 ⟨s, Tree.left_mem_pth _ _⟩
    omega
  | succ k ih =>
    intro e he hk hB hL
    rcases hL with hA | ⟨hA, -, c, hc, hce⟩
    · exact ⟨0, fun _ => e, rfl, hA, by simp, fun _ _ => he, by omega⟩
    · have hne := H.ne_of_FH he hA hB hc
      have h1 : c ∉ B := fun h => hB (H.B_up c h e (Tree.pth_trans he hce).2)
      have h2 := Tree.ncard_pth_lt hce hne
      have h3 : Left r s t A B c := by
        by_cases hcA : c ∈ A
        · exact Or.inl hcA
        · obtain ⟨c₂, hc₂⟩ := H.exists_FH hc.1 hcA h1
          exact Or.inr ⟨hcA, h1, c₂, hc₂, H.FH_mono hc.1 hcA h1 hce he hc₂ hc hA hB⟩
      obtain ⟨m, a, h4, h5, h6, h7, -⟩ := ih c hc.1 (by omega) h1 h3
      refine ⟨m + 1, fun i => if i ≤ m then a i else e, by simp, by simpa using h5, ?_, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_or_ge i m with h8 | h8
        · simpa [show i ≤ m by omega, show i + 1 ≤ m by omega] using h6 i h8
        · have h9 : i = m := by omega
          subst h9
          simpa [h4] using hc.2.1
      · intro i hi
        by_cases h8 : i ≤ m
        · simpa [h8] using h7 i h8
        · simpa [h8] using he
      · intro i hi
        have h9 : i = m := by omega
        subst h9
        simpa [h4] using hce

private theorem right_run (k : ℕ) : ∀ e ∈ r.T.pth s t, (r.T.pth t e).ncard ≤ k → e ∉ A →
    Right r s t A B e → ∃ (m : ℕ) (a : ℕ → G × J), a m = e ∧ a 0 ∈ B ∧
      (∀ i < m, a (i + 1) ∈ r.im (a i)) ∧ (∀ i ≤ m, a i ∈ r.T.pth s t) ∧
      ∀ i, i + 1 = m → a i ∈ r.T.pth e t := by
  induction k with
  | zero =>
    intro e _ hk
    have := (Set.ncard_pos (r.T.pth_finite t e)).2 ⟨t, Tree.left_mem_pth _ _⟩
    omega
  | succ k ih =>
    intro e he hk hA hR
    rcases hR with hB | ⟨-, hB, c, hc, hce⟩
    · exact ⟨0, fun _ => e, rfl, hB, by simp, fun _ _ => he, by omega⟩
    · have hne := H.ne_of_FH he hA hB hc
      have h1 : c ∉ A := fun h => hA (H.A_down c h e hce)
      have h0 : c ∈ r.T.pth e t := (Tree.pth_trans hc.1 hce).2
      have h2 := Tree.ncard_pth_lt (T := r.T) (s := t) (by rwa [Tree.pth_comm]) hne
      have h3 : Right r s t A B c := by
        by_cases hcB : c ∈ B
        · exact Or.inl hcB
        · obtain ⟨c₂, hc₂⟩ := H.exists_FH hc.1 h1 hcB
          exact Or.inr ⟨h1, hcB, c₂, hc₂, H.FH_mono he hA hB hce hc.1 hc hc₂ h1 hcB⟩
      obtain ⟨m, a, h4, h5, h6, h7, -⟩ := ih c hc.1 (by omega) h1 h3
      refine ⟨m + 1, fun i => if i ≤ m then a i else e, by simp, by simpa using h5, ?_, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_or_ge i m with h8 | h8
        · simpa [show i ≤ m by omega, show i + 1 ≤ m by omega] using h6 i h8
        · have h9 : i = m := by omega
          subst h9
          simpa [h4] using hc.2.1
      · intro i hi
        by_cases h8 : i ≤ m
        · simpa [h8] using h7 i h8
        · simpa [h8] using he
      · intro i hi
        have h9 : i = m := by omega
        subst h9
        simpa [h4] using h0

-- Some vertex `z` sees the ends `s` and `t` of the path in different directions `e` and `e'`, such
-- that a run on the path that starts in `A` ends with `e`, and one that starts in `B` ends with
-- `e'`. The penultimate edges, when present, lie between `s` and `e`, and between `e'` and `t`,
-- respectively.
public theorem exists_sink : ∃ (z : r.V) (e e' : G × J), r.T.At e z ∧ r.T.At e' z ∧ e ≠ e' ∧
    r.T.dirE z s = e ∧ r.T.dirE z t = e' ∧ e ∈ r.T.pth s t ∧ e' ∈ r.T.pth s t ∧
    (∃ (m : ℕ) (a : ℕ → G × J), a m = e ∧ a 0 ∈ A ∧ (∀ i < m, a (i + 1) ∈ r.im (a i)) ∧
      (∀ i ≤ m, a i ∈ r.T.pth s t) ∧ ∀ i, i + 1 = m → a i ∈ r.T.pth s e) ∧
    ∃ (m : ℕ) (a : ℕ → G × J), a m = e' ∧ a 0 ∈ B ∧ (∀ i < m, a (i + 1) ∈ r.im (a i)) ∧
      (∀ i ≤ m, a i ∈ r.T.pth s t) ∧ ∀ i, i + 1 = m → a i ∈ r.T.pth e' t := by
  obtain ⟨e', ⟨he', hR⟩, hmin⟩ := Tree.exists_first_mem (T := r.T) (s := s) (t := t)
    (A := {e | e ∈ r.T.pth s t ∧ Right r s t A B e}) (fun e he => he.1)
    ⟨t, Tree.right_mem_pth _ _, Or.inl H.tB⟩
  have hes : s ≠ e' := by
    rintro rfl
    rcases hR with h | h
    · exact H.disj s H.sA h
    · exact h.1 H.sA
  -- the end of `e'` towards `s`
  obtain ⟨x', y', w1, w2⟩ := r.T.exists_window s e'
  have hj := w2.1.joins_far
  set z := r.T.far y' e'
  have hz : z ∈ r.T.mid s e' := by
    refine (Tree.mid_iff w1 w2).2 (Tree.Inner.symm ⟨hj.btw_of_dir w2, hj.ne.symm, ?_⟩)
    intro hpy
    have h3 := hj.sep
    rw [hpy, r.T.sep_comm] at h3
    have h4 : s ∈ r.T.sep x' y' := w1.2
    rw [h3] at h4
    exact hes h4
  have hz' : r.T.At e' z := hj.symm.at_left
  set e := r.T.dirE z s with he
  have h1 : e ∈ r.T.pth s e' := Tree.dirE_mem_pth hz
  have h2 : e ≠ e' := by
    have := hz
    rw [Tree.mem_mid, Tree.dirE_self hz'] at this
    exact this
  have h3 : e ∈ r.T.pth s t := (Tree.pth_trans he' h1).1
  have h4 : ¬ Right r s t A B e := fun h =>
    h2 (Tree.pth_antisymm h1 (hmin e ⟨h3, h⟩))
  have h5 : Left r s t A B e := (H.left_or_right h3).resolve_right h4
  have h6 : e ∉ B := fun h => h4 (Or.inl h)
  have h7 : e' ∉ A := by
    intro h
    exact h4 (hR.elim (fun h' => (H.disj e' h h').elim) fun h' => (h'.1 h).elim)
  have h8 : r.T.dirE z t = e' := by
    rcases Tree.dirE_of_mem_pth he' z with h9 | h9
    · exact (hz h9.symm).elim
    · rw [← h9, Tree.dirE_self hz']
  exact ⟨z, e, e', r.T.dirE_at z s, hz', h2, rfl, h8, h3, he',
    H.left_run _ e h3 le_rfl h6 h5, H.right_run _ e' he' le_rfl h7 hR⟩

end Ends

end Rep

end MetaMathlibExt.FreeSplitting.Internal
