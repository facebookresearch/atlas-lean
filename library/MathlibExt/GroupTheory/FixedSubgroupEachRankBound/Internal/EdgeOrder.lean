/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.TreeSize

/-!
# The order of the edges of a path

Of two edges on the path between two edges, one lies between the start of the path and the other.
The numbers of vertices between an edge of the path and its two ends add up to at most the number of
vertices between these ends.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

namespace Tree

variable {G : Type} [Group G] {V J : Type} [MulAction G V] {T : Tree G V J}

private theorem sd_far_eq {v : V} {a s : G × J} (h : a ≠ s) :
    T.sd a (T.far v s) = T.sd a (T.src s) := by
  unfold far; split_ifs
  · rfl
  · exact (T.sd_eq (Ne.symm h)).symm

-- An edge which every vertex sees in the direction of one of the ends of a path lies on it.
private theorem mem_pth_of_dirE {s t a : G × J}
    (h : ∀ v, T.dirE v a = T.dirE v s ∨ T.dirE v a = T.dirE v t) : a ∈ T.pth s t := by
  by_contra hcon
  simp only [pth, Set.mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  obtain ⟨v, hv, hv'⟩ : ∃ v, T.At a v ∧ T.sd a v = T.sd a (T.src s) := by
    cases hs : T.sd a (T.src s)
    · exact ⟨T.src a, Or.inl rfl, T.sd_src a⟩
    · exact ⟨T.tgt a, Or.inr rfl, T.sd_tgt a⟩
  have key : ∀ b : G × J, a ≠ b → T.sd a (T.src b) = T.sd a (T.src s) → a ≠ T.dirE v b := by
    intro b hb hbs hab
    have := (dir_far (T := T) v b).2
    rw [← hab, T.mem_sep, sd_far_eq hb, hbs, hv'] at this
    exact this rfl
  rcases h v with h4 | h4
  · rw [dirE_self hv] at h4; exact key s h1 rfl h4
  · rw [dirE_self hv] at h4; exact key t h2 h3.symm h4

-- An edge of a path is seen from every vertex in the direction of one of its ends.
public theorem dirE_of_mem_pth {s t a : G × J} (ha : a ∈ T.pth s t) (v : V) :
    T.dirE v a = T.dirE v s ∨ T.dirE v a = T.dirE v t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have key : ∀ b : G × J, T.dirE v a ≠ T.dirE v b → a ∉ T.sep v (T.src b) := by
    intro b hb hmem
    have hne : v ≠ T.src b := by
      rintro rfl; rw [T.sep_self] at hmem; exact hmem
    exact hb (dirE_of_mem hmem (dir_of_at hne (Or.inl rfl)))
  rcases ha with rfl | rfl | h
  · exact h1 rfl
  · exact h2 rfl
  · have h3 := key s h1
    have h4 := key t h2
    rw [T.mem_sep, not_not] at h3 h4
    exact h (h3.symm.trans h4)

-- There is a vertex between two different edges.
public theorem mid_nonempty {a b : G × J} (h : a ≠ b) : (T.mid a b).Nonempty := by
  obtain ⟨x, y, h1, h2⟩ := T.exists_window a b
  obtain ⟨p, hp⟩ := h1.1.exists_joins
  refine ⟨p, (mid_iff h1 h2).2 ⟨hp.btw_of_dir h1, hp.ne.symm, ?_⟩⟩
  rintro rfl
  have h3 := hp.sep
  have h4 : b ∈ T.sep x p := by rw [T.sep_comm]; exact h2.2
  rw [h3] at h4
  exact h h4.symm

-- Of two edges on the path from `s` to `t`, one lies on the path from `s` to the other.
public theorem pth_total {s t a e : G × J} (ha : a ∈ T.pth s t) (he : e ∈ T.pth s t) :
    a ∈ T.pth s e ∨ e ∈ T.pth s a := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hae : a ≠ e := by rintro rfl; exact h1 (right_mem_pth _ _)
  obtain ⟨v, hv⟩ := mid_nonempty (T := T) hae
  obtain ⟨x, y, w1, w2⟩ := T.exists_window s t
  rw [pth_eq w1 w2] at ha he
  -- compare the far ends
  have ha1 := (ends_far ha).choose_spec
  have he1 := (ends_far he).choose_spec
  have key : ∀ {c c' : G × J}, c ∈ T.sep x y → c' ∈ T.sep x y →
      T.Btw x (T.far x c) (T.far x c') → c ∈ T.pth s c' := by
    intro c c' hc hc' hb
    have h3 : c ∈ T.sep x (T.far x c') := hb (T.mem_sep_far x c)
    have h4 : T.Dir x (T.far x c') s :=
      w1.of_btw (ends_far hc').choose_spec.2.2.1 (far_ne x c')
    have h5 : T.Dir (T.far x c') x c' :=
      ⟨T.at_far x c', by rw [T.sep_comm]; exact T.mem_sep_far x c'⟩
    rw [pth_eq h4 h5]; exact h3
  rcases btw_total ha1.2.2.1 he1.2.2.1 with h | h
  · exact h1 (key ha he h)
  · exact h2 (key he ha h)

-- An edge before an edge `a` of a path is on the path, and `a` lies between it and the end.
public theorem pth_trans {s t a b : G × J} (ha : a ∈ T.pth s t) (hb : b ∈ T.pth s a) :
    b ∈ T.pth s t ∧ a ∈ T.pth b t := by
  have key : ∀ v, T.dirE v b = T.dirE v s ∨ T.dirE v b = T.dirE v t := by
    intro v
    rcases dirE_of_mem_pth hb v with h | h
    · exact Or.inl h
    · rw [h]; exact dirE_of_mem_pth ha v
  have key2 : ∀ v, T.dirE v a = T.dirE v b ∨ T.dirE v a = T.dirE v t := by
    intro v
    rcases dirE_of_mem_pth ha v with h | h
    · rcases dirE_of_mem_pth hb v with h' | h'
      · exact Or.inl (h.trans h'.symm)
      · exact Or.inl h'.symm
    · exact Or.inr h
  exact ⟨mem_pth_of_dirE key, mem_pth_of_dirE key2⟩

-- The numbers of vertices between an edge of a path and the two ends of the path add up to at most
-- the number of vertices between these ends.
public theorem ncard_mid_add {s e a : G × J} (ha : a ∈ T.pth s e) :
    (T.mid s a).ncard + (T.mid a e).ncard ≤ (T.mid s e).ncard := by
  have hd := dirE_of_mem_pth ha
  rw [← Set.ncard_union_eq ?_ (T.mid_finite s a) (T.mid_finite a e)]
  · refine Set.ncard_le_ncard ?_ (T.mid_finite s e)
    rintro v (h1 | h1)
    · have h3 := (hd v).resolve_left (Ne.symm h1)
      rw [mem_mid] at h1 ⊢; rw [← h3]; exact h1
    · have h3 := (hd v).resolve_right h1
      rw [mem_mid] at h1 ⊢; rw [← h3]; exact h1
  · rw [Set.disjoint_left]
    rintro v h1 h2
    rcases hd v with h3 | h3
    · exact h1 h3.symm
    · exact h2 h3

end Tree

end MetaMathlibExt.FreeSplitting.Internal
