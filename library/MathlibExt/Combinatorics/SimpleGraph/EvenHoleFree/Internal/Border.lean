/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Gaps
public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Leaves

/-!
# Neighbours of the apex on the border of a region

Let `z` be apart from a hole through `p` and `q` in a set `W` (`IsHoleField`), and let `x`, `y`,
`y'` be pairwise nonadjacent neighbours of `z` with `x` adjacent to `p` or `q`. `IsHoleField.join`
gives conditions under which the neighbours of `y` and of `y'` in `W` are joined in `W` avoiding the
neighbours of `x`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {W Y : Set V} {z p q : V} {A B : List V}

/- The vertex `s` is adjacent to `p` and `q`, or to one of them and to inner vertices of both
paths. -/
def BlocksArcs (G : SimpleGraph V) (p q : V) (A B : List V) (s : V) : Prop :=
  (G.Adj s p ∧ G.Adj s q) ∨
    ((G.Adj s p ∨ G.Adj s q) ∧ (∃ v ∈ A, G.Adj s v) ∧ ∃ v ∈ B, G.Adj s v)

open Classical in
/- The rank of a vertex `s`: twice the number of inner vertices of the two paths plus one if `s` is
adjacent to `p` and `q`, and otherwise the number of inner vertices up to the last neighbour of `s`
on each path, counted from `p` if `s` is adjacent to `p` and from `q` if not. -/
noncomputable def contactRank (G : SimpleGraph V) (p q : V) (A B : List V) (s : V) : ℕ :=
  if G.Adj s p ∧ G.Adj s q then 2 * (A.length + B.length) + 1
  else if G.Adj s p then (A.length + B.length) -
    (A.reverse.findIdx (fun v ↦ G.Adj s v) + B.reverse.findIdx (fun v ↦ G.Adj s v))
  else (A.length + B.length) - (A.findIdx (fun v ↦ G.Adj s v) + B.findIdx (fun v ↦ G.Adj s v))

private theorem BlocksArcs.symm {s : V} (h : G.BlocksArcs p q A B s) :
    G.BlocksArcs q p A.reverse B.reverse s := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact .inl h.symm
  · exact .inr ⟨h1.symm, by simpa using h2, by simpa using h3⟩

private theorem contactRank_symm {s : V} (h : G.Adj s p ∨ G.Adj s q) :
    G.contactRank q p A.reverse B.reverse s = G.contactRank p q A B s := by
  unfold contactRank
  by_cases h1 : G.Adj s p <;> by_cases h2 : G.Adj s q
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd h (by tauto)

open Classical in
private theorem List.findIdx_reverse_eq {α : Type*} {P : α → Prop} {A₁ A₂ : List α} {m : α}
    (hm : P m) (h : ∀ a ∈ A₂, ¬ P a) : (A₁ ++ m :: A₂).reverse.findIdx P = A₂.length := by
  have e : (A₁ ++ m :: A₂).reverse = A₂.reverse ++ m :: A₁.reverse := by simp
  have h1 : A₂.reverse.findIdx P = A₂.reverse.length := by
    rw [List.findIdx_eq_length]; intro a ha; simpa using h a (List.mem_reverse.1 ha)
  rw [e, List.findIdx_append, ite_eq_right (by rw [h1]; omega), List.findIdx_cons]
  simp [hm]

open Classical in
private theorem List.lt_findIdx_reverse {α : Type*} {P : α → Prop} {A₁ A₂ : List α} {m : α}
    (h : ∀ a ∈ m :: A₂, ¬ P a) : A₂.length < (A₁ ++ m :: A₂).reverse.findIdx P := by
  have e : (A₁ ++ m :: A₂).reverse = (m :: A₂).reverse ++ A₁.reverse := by simp
  have h1 : (m :: A₂).reverse.findIdx P = (m :: A₂).reverse.length := by
    rw [List.findIdx_eq_length]; intro a ha; simpa using h a (List.mem_reverse.1 ha)
  rw [e, List.findIdx_append, ite_eq_right (by rw [h1]; omega)]
  simp only [List.length_reverse, List.length_cons]; omega

/-- If `s` has rank at least that of `x`, both being adjacent to `p` only, then `s` is adjacent to
the last neighbour of `x` on one of the two paths, or to a later vertex. -/
private theorem exists_of_contactRank {x s m m' : V} {A₁ A₂ B₁ B₂ : List V} (hA : A = A₁ ++ m :: A₂)
    (hB : B = B₁ ++ m' :: B₂) (xp : G.Adj x p) (xq : ¬ G.Adj x q) (sp : G.Adj s p)
    (sq : ¬ G.Adj s q) (xm : G.Adj x m) (xm' : G.Adj x m') (hA₂ : ∀ a ∈ A₂, ¬ G.Adj x a)
    (hB₂ : ∀ b ∈ B₂, ¬ G.Adj x b) (h : G.contactRank p q A B x ≤ G.contactRank p q A B s) :
    (∃ v ∈ m :: A₂, G.Adj s v) ∨ ∃ v ∈ m' :: B₂, G.Adj s v := by
  by_contra! hc
  have a1 := List.findIdx_reverse_eq (A₁ := A₁) (P := fun v ↦ G.Adj x v) xm hA₂
  have a2 := List.findIdx_reverse_eq (A₁ := B₁) (P := fun v ↦ G.Adj x v) xm' hB₂
  have a3 := List.lt_findIdx_reverse (A₁ := A₁) (P := fun v ↦ G.Adj s v) hc.1
  have a4 := List.lt_findIdx_reverse (A₁ := B₁) (P := fun v ↦ G.Adj s v) hc.2
  unfold contactRank at h
  rw [ite_eq_right (fun h ↦ xq h.2), ite_eq_left xp, ite_eq_right (fun h ↦ sq h.2), ite_eq_left sp,
    hA, hB, a1, a2] at h
  simp only [List.length_append, List.length_cons] at h
  omega

private theorem contactRank_top {x s : V} (xp : G.Adj x p) (xq : G.Adj x q)
    (h : G.contactRank p q A B x ≤ G.contactRank p q A B s) : G.Adj s p ∧ G.Adj s q := by
  by_contra hc
  unfold contactRank at h
  rw [ite_eq_left ⟨xp, xq⟩, ite_eq_right hc] at h
  split_ifs at h <;> omega

namespace IsArcPair

/- Let `z` be apart from the hole, and let the only neighbour on the hole of a neighbour `w` of `z`
be the neighbour `μ` of `p` on the first path. A neighbour `x` of `z` which is apart from `w`, off
the hole and adjacent to `p` is adjacent neither to `q` nor to another inner vertex of this path. -/
theorem no_touch_near (hG : G.EvenHoleFree) {μ : V} {A' : List V} (K : G.IsArcPair p q (μ :: A') B)
    {x w : V} (zx : G.Adj z x) (zw : G.Adj z w) (xw : G.Apart [x] [w])
    (hz : G.Apart [z] (p :: q :: (μ :: A' ++ B))) (hx : ∀ v ∈ p :: q :: (μ :: A' ++ B), v ≠ x)
    (hw : ∀ v ∈ p :: q :: (μ :: A' ++ B), v ≠ w) (hwμ : G.Adj w μ)
    (hw' : ∀ v ∈ p :: q :: (μ :: A' ++ B), G.Adj w v → v = μ) (xp : G.Adj x p)
    (hxA : ∃ v ∈ A' ++ [q], G.Adj x v) : False := by
  have hxμ : ¬ G.Adj x μ := fun h ↦ hG.not_adj_two zx zw xw (hz.mono (fun _ h ↦ h) (by simp)) h.symm
    hwμ.symm
  obtain ⟨E₁, c, E₂, hE, hxc, hE₁⟩ := List.exists_first hxA
  have m : ∀ v ∈ μ :: (E₁ ++ [c]), v ∈ p :: q :: (μ :: A' ++ B) := by
    intro v hv
    have : v ∈ μ :: (A' ++ [q]) := by
      rw [hE]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
  have i : G.IndList (p :: μ :: (E₁ ++ [c])) := by
    have : p :: (μ :: A' ++ [q]) = (p :: μ :: (E₁ ++ [c])) ++ E₂ := by
      have : p :: (μ :: A' ++ [q]) = p :: μ :: (A' ++ [q]) := by simp
      rw [this, hE]; simp
    exact (this ▸ K.iA).left
  obtain ⟨pμ, pE, i'⟩ := IndList.cons_cons.1 i
  have cx : G.PathLink (μ :: (E₁ ++ [c])) [x] := by
    refine ⟨μ :: E₁, c, x, [], by simp, rfl, hxc.symm, fun v hv y hy ↦ ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hy
    have hv' : v ∈ μ :: (E₁ ++ [c]) := by
      rcases List.mem_cons.1 hv with rfl | h <;> simp [*]
    refine ⟨hx v (m v hv'), fun h ↦ ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    exacts [hxμ h.symm, hE₁ v hv h.symm]
  have o1 := hG.odd_cycle (A := [x]) trivial (B := [p]) trivial i'
    (PathLink.singleton_iff.2 ⟨xp, by simp⟩) (PathLink.singleton_iff.2 ⟨pμ, pE⟩) cx
  have o2 := hG.odd_cycle (A := [z] ++ [w]) ⟨zw, by simp, trivial⟩ i' (C := [x]) trivial
    (PathLink.append_left (PathLink.singleton_iff.2 ⟨hwμ, fun a ha v hv ↦ by
      obtain rfl := List.mem_singleton.1 ha
      have hv' := m v (List.mem_cons_of_mem _ hv)
      refine ⟨(hw v hv').symm, fun h ↦ ?_⟩
      have := hw' v hv' h
      exact IndList.head_notMem i' (this ▸ hv)⟩) (hz.mono (fun _ h ↦ h) m)) cx
    (PathLink.append_right (PathLink.singleton_iff.2 ⟨zx.symm, by simp⟩) xw)
  rw [Nat.odd_iff] at o1 o2
  simp only [List.length_append, List.length_cons, List.length_nil] at o1 o2
  omega

/- Let `z` be apart from the hole, and let the only neighbour on the hole of a neighbour `w` of `z`
be the neighbour `μ` of `q` on the first path. A neighbour `x` of `z` which is apart from `w`, off
the hole and not adjacent to `q` is not adjacent both to an inner vertex of the first path other
than `μ` and to one of the second path. -/
theorem no_touch_far (hG : G.EvenHoleFree) {μ : V} {A' : List V} (K : G.IsArcPair p q (A' ++ [μ]) B)
    {x w : V} (zx : G.Adj z x) (zw : G.Adj z w) (xw : G.Apart [x] [w])
    (hz : G.Apart [z] (p :: q :: (A' ++ [μ] ++ B))) (hx : ∀ v ∈ p :: q :: (A' ++ [μ] ++ B), v ≠ x)
    (hw : ∀ v ∈ p :: q :: (A' ++ [μ] ++ B), v ≠ w) (hwμ : G.Adj w μ)
    (hw' : ∀ v ∈ p :: q :: (A' ++ [μ] ++ B), G.Adj w v → v = μ) (xq : ¬ G.Adj x q)
    (hxA : ∃ v ∈ A', G.Adj x v) (hxB : ∃ v ∈ B, G.Adj x v) : False := by
  have hxμ : ¬ G.Adj x μ := fun h ↦ hG.not_adj_two zx zw xw (hz.mono (fun _ h ↦ h) (by simp)) h.symm
    hwμ.symm
  obtain ⟨E₂, m, E₁, rfl, hxm, hE₁⟩ := List.exists_last hxA
  obtain ⟨B₁, m', B₂, rfl, hxm', hB₂⟩ := List.exists_last hxB
  have mem₁ : ∀ v ∈ m :: E₁ ++ [μ, q], v ∈ p :: q ::
      (E₂ ++ m :: E₁ ++ [μ] ++ (B₁ ++ m' :: B₂)) := by
    intro v hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto
  have mem₂ : ∀ v ∈ m' :: B₂, v ∈ p :: q :: (E₂ ++ m :: E₁ ++ [μ] ++ (B₁ ++ m' :: B₂)) := by
    intro v hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto
  have i₁ : G.IndList (m :: E₁ ++ [μ, q]) := by
    have : p :: (E₂ ++ m :: E₁ ++ [μ] ++ [q]) = (p :: E₂) ++ (m :: E₁ ++ [μ, q]) := by simp
    exact (this ▸ K.iA).right
  have i₂ : G.IndList (q :: (m' :: B₂).reverse) := by
    have : p :: (B₁ ++ m' :: B₂ ++ [q]) = (p :: B₁) ++ (m' :: B₂ ++ [q]) := by simp
    have := (this ▸ K.iB).right.reverse
    simpa using this
  have qB : G.PathLink [q] (m' :: B₂).reverse :=
    PathLink.of_append (A := [q]) i₂ (by simp) (by simp)
  have ap : G.Apart (m :: E₁ ++ [μ]) (m' :: B₂) := K.AB.mono
    (fun v hv ↦ by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto)
    (fun v hv ↦ List.mem_append_right _ hv)
  have i₁' : G.IndList (m :: E₁ ++ [μ]) := by
    have : m :: E₁ ++ [μ, q] = (m :: E₁ ++ [μ]) ++ [q] := by simp
    exact (this ▸ i₁).left
  have xm₁ : G.PathLink [x] (m :: (E₁ ++ [μ])) := PathLink.singleton_iff.2 ⟨hxm, fun a ha v hv ↦ by
    obtain rfl := List.mem_singleton.1 ha
    refine ⟨(hx v (mem₁ v (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
      tauto))).symm, ?_⟩
    rcases List.mem_append.1 hv with h | h
    exacts [hE₁ v h, List.mem_singleton.1 h ▸ hxμ]⟩
  have xm₂ : G.PathLink [x] (m' :: B₂) := PathLink.singleton_iff.2 ⟨hxm', fun a ha v hv ↦ by
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨(hx v (mem₂ v (by simp [hv]))).symm, hB₂ v hv⟩⟩
  have xq' : G.Apart [x] [q] := apart_singleton.2 ⟨(hx q (by simp)).symm, xq⟩
  have wn : ∀ v ∈ p :: q :: (E₂ ++ m :: E₁ ++ [μ] ++ (B₁ ++ m' :: B₂)), v ≠ μ → G.Apart [w] [v] :=
    fun v hv h ↦ apart_singleton.2 ⟨(hw v hv).symm, fun h' ↦ h (hw' v hv h')⟩
  have μE : ∀ v ∈ m :: E₁, v ≠ μ := fun v hv ↦ IndList.ne_of_mem_left (l₂ := []) i₁' hv
  have qμ : q ≠ μ := by
    have : G.IndList ((m :: E₁) ++ μ :: [q]) := by simpa using i₁
    exact this.apart_of_append.2.2.ne.symm
  have wμ : G.PathLink [w] (m :: E₁ ++ [μ]).reverse := by
    rw [List.reverse_append]
    refine PathLink.singleton_iff.2 ⟨hwμ, Apart.reverse_right.2 fun a ha v hv ↦ ?_⟩
    exact wn v (mem₁ v (List.mem_append_left _ hv)) (μE v hv) a ha v (by simp)
  have zR : ∀ X : List V, (∀ v ∈ X, v ∈ p :: q :: (E₂ ++ m :: E₁ ++ [μ] ++ (B₁ ++ m' :: B₂))) →
      G.Apart [z] X := fun X h ↦ hz.mono (fun _ h ↦ h) h
  have o1 := hG.odd_cycle (A := [z] ++ [w]) ⟨zw, by simp, trivial⟩ i₁'.reverse (C := [x]) trivial
    (PathLink.append_left wμ (Apart.reverse_right.2 (zR _ fun v hv ↦ mem₁ v (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto))))
    (by simpa using xm₁.reverse)
    (PathLink.append_right (PathLink.singleton_iff.2 ⟨zx.symm, by simp⟩) xw)
  have μqB : G.IndList ([μ] ++ (q :: (m' :: B₂).reverse)) := by
    have : G.PathLink [μ] [q] := by
      have : G.IndList ((m :: E₁) ++ μ :: [q]) := by simpa using i₁
      exact PathLink.singleton_iff.2 ⟨this.apart_of_append.2.2, by simp⟩
    exact (this.append_right (Apart.reverse_right.2 (ap.mono (by simp) fun _ h ↦ h))).glue trivial
      i₂
  have o2 := hG.odd_cycle (A := [z] ++ [w]) ⟨zw, by simp, trivial⟩ μqB (C := [x]) trivial
    (PathLink.append_left (PathLink.singleton_iff.2 ⟨hwμ, fun a ha v hv ↦ by
      have hv' : v ∈ p :: q :: (E₂ ++ m :: E₁ ++ [μ] ++ (B₁ ++ m' :: B₂)) ∧ v ≠ μ := by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨by simp, qμ⟩
        · have hv := List.mem_reverse.1 hv
          exact ⟨mem₂ v hv, ((ap μ (by simp) v hv).1).symm⟩
      exact wn v hv'.1 hv'.2 a ha v (by simp)⟩) (zR _ fun v hv ↦ by
        rcases List.mem_append.1 hv with h | h
        · exact mem₁ v (by simp [List.mem_singleton.1 h])
        · rcases List.mem_cons.1 h with rfl | h
          exacts [by simp, mem₂ v (List.mem_reverse.1 h)]))
    (by
      have h1 : G.PathLink (q :: (m' :: B₂).reverse) [x] :=
        PathLink.append_left (A := [q]) (by simpa using xm₂.reverse) xq'.symm
      exact PathLink.append_left (A := [μ]) h1
        (apart_singleton.2 ⟨hx μ (by simp), fun h ↦ hxμ h.symm⟩))
    (PathLink.append_right (PathLink.singleton_iff.2 ⟨zx.symm, by simp⟩) xw)
  have o3 := hG.odd_cycle (A := [x]) trivial i₁ (C := (m' :: B₂).reverse) i₂.tail (by
      have : m :: E₁ ++ [μ, q] = (m :: (E₁ ++ [μ])) ++ [q] := by simp
      rw [this]; exact xm₁.append_right xq')
    (by
      have : m :: E₁ ++ [μ, q] = (m :: E₁ ++ [μ]) ++ [q] := by simp
      rw [this]; exact PathLink.append_left qB (Apart.reverse_right.2 ap))
    (by simpa using xm₂.reverse)
  rw [Nat.odd_iff] at o1 o2 o3
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at o1 o2 o3
  omega

/-- Let `m` and `m'` be the neighbours of `p` on the two paths, let `x` be adjacent to `m` and `m'`
and to no other inner vertex of the paths, and let `s` be adjacent to inner vertices of both paths
and not to `p`, with `x` and `s` off the hole. There is no induced path `x`, `z`, `w`, `s` with `z`
and `w` apart from the hole. -/
private theorem no_twin (hG : G.EvenHoleFree) {m m' : V} {A₂ B₂ : List V}
    (K : G.IsArcPair p q (m :: A₂) (m' :: B₂)) {x w s : V} (zx : G.Adj z x) (zw : G.Adj z w)
    (ws : G.Adj w s) (xw : G.Apart [x] [w]) (zs : G.Apart [z] [s]) (xs : G.Apart [x] [s])
    (hz : G.Apart [z] (p :: q :: (m :: A₂ ++ m' :: B₂)))
    (hw : G.Apart [w] (p :: q :: (m :: A₂ ++ m' :: B₂)))
    (hx : ∀ v ∈ p :: q :: (m :: A₂ ++ m' :: B₂), v ≠ x)
    (hs : ∀ v ∈ p :: q :: (m :: A₂ ++ m' :: B₂), v ≠ s) (xm : G.Adj x m) (xm' : G.Adj x m')
    (hA : ∀ a ∈ A₂, ¬ G.Adj x a) (hB : ∀ b ∈ B₂, ¬ G.Adj x b) (sp : ¬ G.Adj s p)
    (sA : ∃ v ∈ m :: A₂, G.Adj s v) (sB : ∃ v ∈ m' :: B₂, G.Adj s v) : False := by
  -- the part of a path up to the first neighbour of `s`
  have arm : ∀ (m : V) (A : List V),
    (∀ v ∈ m :: A, v ≠ x ∧ v ≠ s ∧ G.Apart [z] [v] ∧ G.Apart [w] [v]) →
      G.IndList (p :: (m :: A ++ [q])) → G.Adj x m → (∀ a ∈ A, ¬ G.Adj x a) →
      (∃ v ∈ m :: A, G.Adj s v) → ∃ C, G.IndList (p :: C) ∧ (∀ v ∈ C, v ∈ m :: A) ∧
        G.PathLink [p] C ∧ G.PathLink C [s] ∧ Odd (C.length + 4) := by
    intro m A hn i xm hA hsA
    obtain ⟨C₁, c, C₂, hC, hc, hC₁⟩ := List.exists_first hsA
    have e : m :: A = (C₁ ++ [c]) ++ C₂ := by rw [hC]; simp
    have mem : ∀ v ∈ C₁ ++ [c], v ∈ m :: A := fun v hv ↦ by rw [e]; exact List.mem_append_left _ hv
    have iC : G.IndList (p :: (C₁ ++ [c])) := by
      have : p :: (m :: A ++ [q]) = (p :: (C₁ ++ [c])) ++ (C₂ ++ [q]) := by rw [e]; simp
      exact (this ▸ i).left
    have Cs : G.PathLink (C₁ ++ [c]) [s] := by
      refine ⟨C₁, c, s, [], rfl, rfl, hc.symm, fun v hv y hy ↦ ?_, by simp⟩
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨(hn v (mem v (List.mem_append_left _ hv))).2.1, fun h ↦ hC₁ v hv h.symm⟩
    refine ⟨C₁ ++ [c], iC, mem, PathLink.of_append (A := [p]) iC (by simp) (by simp), Cs, ?_⟩
    have xC : G.PathLink [x] (C₁ ++ [c]) := by
      obtain ⟨f, T, hf⟩ := List.exists_cons_of_ne_nil (l := C₁ ++ [c]) (by simp)
      rw [hf, List.cons_append, List.cons_eq_cons] at e
      rw [hf, PathLink.singleton_iff]
      refine ⟨e.1 ▸ xm, fun a ha v hv ↦ ?_⟩
      obtain rfl := List.mem_singleton.1 ha
      have hvA : v ∈ A := by rw [e.2]; exact List.mem_append_left _ hv
      exact ⟨(hn v (List.mem_cons_of_mem _ hvA)).1.symm, hA v hvA⟩
    have := hG.odd_cycle (A := [z] ++ [x]) ⟨zx, by simp, trivial⟩ iC.tail (C := [s] ++ [w])
      ⟨ws.symm, by simp, trivial⟩
      (PathLink.append_left xC fun a ha v hv ↦ (hn v (mem v hv)).2.2.1 a ha v (by simp))
      (PathLink.append_right Cs fun v hv a ha ↦ by
        have := (hn v (mem v hv)).2.2.2 a ha v (by simp)
        exact ⟨this.1.symm, fun h ↦ this.2 h.symm⟩)
      (PathLink.append_right
        (PathLink.append_left (A := [s]) (PathLink.singleton_iff.2 ⟨zw.symm, by simp⟩) zs.symm)
        (Apart.append_left.2 ⟨xs.symm, xw.symm⟩))
    rw [Nat.odd_iff] at this ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
    omega
  have hn : ∀ v ∈ p :: q :: (m :: A₂ ++ m' :: B₂), v ≠ x ∧ v ≠ s ∧ G.Apart [z] [v] ∧
      G.Apart [w] [v] :=
    fun v hv ↦ ⟨hx v hv, hs v hv, hz.mono (fun _ h ↦ h) (by simpa using hv),
      hw.mono (fun _ h ↦ h) (by simpa using hv)⟩
  obtain ⟨C, iC, mC, pC, Cs, oC⟩ := arm m A₂ (fun v hv ↦ hn v (by
    simp only [List.mem_cons, List.mem_append] at hv ⊢; tauto)) K.iA xm hA sA
  obtain ⟨D, iD, mD, pD, Ds, oD⟩ := arm m' B₂ (fun v hv ↦ hn v (by
    simp only [List.mem_cons, List.mem_append] at hv ⊢; tauto)) K.iB xm' hB sB
  have ps : G.Apart [p] [s] := apart_singleton.2 ⟨hs p (by simp), fun h ↦ sp h.symm⟩
  have := hG.odd_cycle (A := [s]) trivial iC.tail.reverse (C := [p] ++ D) iD
    (by simpa using Cs.reverse) (PathLink.append_right (by simpa using pC.reverse)
      (Apart.reverse_left.2 (K.AB.mono mC mD))) (PathLink.append_left Ds ps)
  rw [Nat.odd_iff] at this oC oD
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at this
  omega

end IsArcPair

/- A hole through `p` and `q` in a set `W` apart from `z`. From every vertex of `W` off the hole and
nonadjacent to a neighbour `x` of `z` one can go in `W` to a neighbour of `p` or `q`, avoiding the
neighbours of `x`. The neighbours of `z` in `Y` touch the hole only in neighbours of `p` or `q`. -/
structure IsHoleField (G : SimpleGraph V) (W Y : Set V) (z p q : V) (A B : List V) : Prop where
  loop : G.IsArcPair p q A B
  hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w
  ringW : ∀ v ∈ p :: q :: (A ++ B), v ∈ W
  near : ∀ x, G.Adj z x → ∀ u ∈ W, ¬ G.Adj u x → u ∉ p :: q :: (A ++ B) →
    ∃ w, (G.Adj w p ∨ G.Adj w q) ∧ G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w
  touch : ∀ y ∈ Y, G.Adj z y → ∀ v ∈ p :: q :: (A ++ B), G.Adj y v → G.Adj v p ∨ G.Adj v q

namespace IsHoleField

variable {x y y' u u' : V}

private theorem symm (K : G.IsHoleField W Y z p q A B) :
    G.IsHoleField W Y z q p A.reverse B.reverse := by
  have h : ∀ v, v ∈ q :: p :: (A.reverse ++ B.reverse) ↔ v ∈ p :: q :: (A ++ B) := by
    intro v; simp only [List.mem_cons, List.mem_append, List.mem_reverse]; tauto
  exact ⟨K.loop.symm, K.hzW, fun v hv ↦ K.ringW v ((h v).1 hv), fun x hx u hu hux hn ↦ by
    obtain ⟨w, hw, h'⟩ := K.near x hx u hu hux fun h' ↦ hn ((h u).2 h')
    exact ⟨w, hw.symm, h'⟩, fun y hy hzy v hv hyv ↦ (K.touch y hy hzy v ((h v).1 hv) hyv).symm⟩

private theorem apart_z (K : G.IsHoleField W Y z p q A B) : G.Apart [z] (p :: q :: (A ++ B)) :=
  apart_of_subset K.hzW K.ringW

/-- If no vertex from `v` to `q` on one of the two paths is a neighbour of `x`, then one can go from
`v` to `q` in `W` avoiding the neighbours of `x`. -/
private theorem reach_q (K : G.IsHoleField W Y z p q A B) (xq : ¬ G.Adj x q) {L R : List V} {v : V}
    (hA : A = L ++ v :: R ∨ B = L ++ v :: R) (hv : ¬ G.Adj x v) (hR : ∀ a ∈ R, ¬ G.Adj x a) :
    G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} v q := by
  have key : ∀ X : List V, G.IndList (p :: (X ++ [q])) → (∀ a ∈ X, a ∈ W) → X = L ++ v :: R →
      G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} v q := by
    intro X i hW hX
    have e : p :: (X ++ [q]) = (p :: L) ++ (v :: R ++ [q]) := by rw [hX]; simp
    refine ((e ▸ i).right.connOn v (by simp) q (by simp)).mono fun a ha ↦ ?_
    have ha : a ∈ v :: R ++ [q] := ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | ha) | rfl
    · exact ⟨hW a (by rw [hX]; simp), fun h ↦ hv h.symm⟩
    · exact ⟨hW a (by rw [hX]; simp [ha]), fun h ↦ hR a ha h.symm⟩
    · exact ⟨K.ringW a (by simp), fun h ↦ xq h.symm⟩
  rcases hA with hA | hA
  · exact key A K.loop.iA (fun a ha ↦ K.ringW a (by simp [ha])) hA
  · exact key B K.loop.iB (fun a ha ↦ K.ringW a (by simp [ha])) hA

/-- Let `x` and `y` be nonadjacent neighbours of `z`, where `x` is adjacent to `p` and not to `q`,
and `y` lies in `Y` or is adjacent to `q` and not to `p`. From a neighbour `u` of `y` in `W` not
adjacent to `x`, one can go in `W` to a neighbour of `p` or to `q`, avoiding the neighbours of
`x`. -/
private theorem step (hG : G.EvenHoleFree) (K : G.IsHoleField W Y z p q A B) (zx : G.Adj z x)
    (zy : G.Adj z y) (xy : G.Apart [x] [y]) (xp : G.Adj x p) (xq : ¬ G.Adj x q)
    (hy : y ∈ Y ∨ G.Adj y q ∧ ¬ G.Adj y p) (hu : u ∈ {w | w ∈ W ∧ ¬ G.Adj w x}) (hyu : G.Adj y u) :
    (∃ w, G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w ∧ G.Adj w p) ∨
      G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u q := by
  have hqN : q ∈ {w | w ∈ W ∧ ¬ G.Adj w x} := ⟨K.ringW q (by simp), fun h ↦ xq h.symm⟩
  have fin : ∀ w, (G.Adj w p ∨ G.Adj w q) → G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w →
      (∃ w, G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w ∧ G.Adj w p) ∨
        G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u q := by
    rintro w (h | h) hr
    exacts [.inl ⟨w, hr, h⟩, .inr (.tail hr ⟨h, hqN⟩)]
  by_cases hur : u ∈ p :: q :: (A ++ B)
  swap
  · obtain ⟨w, hw, hr⟩ := K.near x zx u hu.1 hu.2 hur
    exact fin w hw hr
  rcases hy with hy | ⟨yq, yp⟩
  · exact fin u (K.touch y hy zy u hur hyu) .refl
  have hne : ∀ x, G.Adj z x → ∀ v ∈ p :: q :: (A ++ B), v ≠ x := by
    rintro x hx v hv rfl; exact (K.hzW _ (K.ringW _ hv)).2 hx
  have hxu : ¬ G.Adj x u := fun h ↦ hu.2 h.symm
  rcases K.loop.simple_or hG xp yq zx zy xy K.apart_z (hne x zx) (hne y zy) with h | h
  · -- the leaf `x` sees only `p` and perhaps a neighbour of `p`
    right
    simp only [List.mem_cons, List.mem_append] at hur
    rcases hur with rfl | rfl | hur | hur
    · exact absurd xp hxu
    · exact .refl
    · obtain ⟨L, R, hA⟩ := List.append_of_mem hur
      refine K.reach_q xq (.inl hA) hxu fun a ha ↦ ?_
      rcases h with h | h
      · refine h a (List.mem_append_left _ ?_)
        rw [hA]; cases L <;> simp [ha]
      · exact h a (List.mem_append_left _ (by rw [hA]; simp [ha]))
    · obtain ⟨L, R, hB⟩ := List.append_of_mem hur
      refine K.reach_q xq (.inr hB) hxu fun a ha ↦ ?_
      rcases h with h | h
      · exact h a (List.mem_append_right _ (by rw [hB]; simp [ha]))
      · refine h a (List.mem_append_right _ (List.mem_cons_of_mem _ ?_))
        rw [hB]; cases L <;> simp [ha]
  · -- the leaf `y` sees only `q` and perhaps a neighbour of `q`
    have last : ∀ X : List V, G.IndList (p :: (X ++ [q])) → u ∈ X → u ∉ X.reverse.tail →
        G.Adj u q := by
      intro X i hX hX'
      obtain ⟨T, e, rfl⟩ := List.exists_snoc (List.ne_nil_of_mem hX)
      have : u = e := by
        rcases List.mem_append.1 hX with h | h
        · exact absurd (by simpa using h) hX'
        · exact List.mem_singleton.1 h
      have i' : G.IndList ((p :: T) ++ e :: q :: []) := by simpa using i
      exact this ▸ i'.apart_of_append.2.2
    simp only [List.mem_cons, List.mem_append] at hur
    rcases hur with rfl | rfl | hur | hur
    · exact absurd hyu yp
    · exact .inr .refl
    · refine fin u (.inr (last A K.loop.iA hur fun h' ↦ ?_)) .refl
      rcases h with h | h
      · exact h u (List.mem_append_left _ h') hyu
      · exact h u (List.mem_append_left _ (List.mem_reverse.2 hur)) hyu
    · refine fin u (.inr (last B K.loop.iB hur fun h' ↦ ?_)) .refl
      rcases h with h | h
      · exact h u (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.2 hur))) hyu
      · exact h u (List.mem_append_right _ (List.mem_cons_of_mem _ h')) hyu

/-- Let `x` and `y` be nonadjacent neighbours of `z`, with `x` adjacent to `p` and to `c ∈ W`, and
`y` not adjacent to `p`. Let `F` and `F'` be connected sets in `W` apart from each other, avoiding
the neighbours of `x` and next to `y`. If `F` is next to `c` and not to `p`, and `F'` next to `p`
and not to `c`, then `c` and `p` are adjacent. -/
private theorem adj_p (hG : G.EvenHoleFree) (K : G.IsHoleField W Y z p q A B) (zx : G.Adj z x)
    (zy : G.Adj z y) (xy : G.Apart [x] [y]) (xp : G.Adj x p) (yp : ¬ G.Adj y p) {c : V} (hc : c ∈ W)
    (xc : G.Adj x c) {F F' : Set V} (hF : G.ConnOn F) (hF' : G.ConnOn F')
    (sF : ∀ w ∈ F, w ∈ W ∧ ¬ G.Adj w x) (sF' : ∀ w ∈ F', w ∈ W ∧ ¬ G.Adj w x)
    (FF : ∀ w ∈ F, ∀ v ∈ F', w ≠ v ∧ ¬ G.Adj w v) (h₁ : G.Attached F c) (h₂ : G.Attached F y)
    (h₃ : G.Attached F' p) (h₄ : G.Attached F' y) (h₅ : ¬ G.Attached F p) (h₆ : ¬ G.Attached F' c) :
    G.Adj c p := by
  by_contra hcp
  have hp : p ∈ W := K.ringW p (by simp)
  have ne : ∀ v ∈ W, v ≠ y ∧ v ≠ x := fun v hv ↦
    ⟨by rintro rfl; exact (K.hzW _ hv).2 zy, by rintro rfl; exact (K.hzW _ hv).2 zx⟩
  have zW : ∀ l : List V, (∀ v ∈ l, v ∈ W) → G.Apart l [z] :=
    fun l h ↦ (apart_of_subset K.hzW h).symm
  have hcy : ¬ G.Adj c y := hG.not_adj_two zx zy xy (zW [c] (by simpa using hc)).symm xc.symm
  obtain ⟨l, il, -, hl⟩ := exists_indList hF (ne c hc).1 hcy h₁ h₂
  obtain ⟨m, im, -, hm⟩ := exists_indList hF' (ne p hp).1 (fun h ↦ yp h.symm) h₃ h₄
  have link : ∀ (c : V) (l : List V), G.Adj x c → (∀ v ∈ l, v ∈ W ∧ ¬ G.Adj v x) →
      G.PathLink [x] (c :: l ++ [y]) := by
    intro c l hc hl
    refine PathLink.singleton_iff.2 ⟨hc, Apart.append_right.2 ⟨fun a ha v hv ↦ ?_, xy⟩⟩
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨((ne v (hl v hv).1).2).symm, fun h ↦ (hl v hv).2 h.symm⟩
  refine hG.no_three_arms (y := x) (a := y) (B₁ := c :: l) (B₂ := p :: m) (B₃ := [z]) il im
    ⟨zy, by simp, trivial⟩ (link c l xc fun v hv ↦ sF v (hl v hv))
    (link p m xp fun v hv ↦ sF' v (hm v hv))
    (PathLink.singleton_iff.2 ⟨zx.symm, xy⟩) (by simp) (by simp)
    (.cons_cons (apart_singleton.2 ⟨by rintro rfl; exact h₅ h₁, hcp⟩) ?_ ?_ ?_) (zW _ ?_) (zW _ ?_)
  · intro a ha v hv
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨by rintro rfl; exact (sF' _ (hm _ hv)).2 xc.symm, fun h ↦ h₆ ⟨v, hm v hv, h⟩⟩
  · intro v hv a ha
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨by rintro rfl; exact (sF _ (hl _ hv)).2 xp.symm, fun h ↦ h₅ ⟨v, hl v hv, h.symm⟩⟩
  · exact fun v hv w hw ↦ FF v (hl v hv) w (hm w hw)
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    exacts [hc, (sF v (hl v hv)).1]
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    exacts [hp, (sF' v (hm v hv)).1]

/-- Suppose that one can go in `W` from `u` to `q`, but not from `q` to a neighbour of `p`, avoiding
the neighbours of `x`. Then `x` is adjacent to an inner vertex of each of the two paths. The last
such vertex `m` of a path is next to the set of vertices reached from `u`, and the later inner
vertices of this path are reached from `q`. -/
private theorem exists_last_adj (K : G.IsHoleField W Y z p q A B) (xq : ¬ G.Adj x q)
    (hF : ∀ w, G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} q w → ¬ G.Adj w p)
    (hq : G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u q) {X : List V} (hX : X = A ∨ X = B)
    (iX : G.IndList (p :: (X ++ [q]))) (hne : X ≠ []) :
    ∃ X₁ m X₂, X = X₁ ++ m :: X₂ ∧ G.Adj x m ∧ (∀ a ∈ X₂, ¬ G.Adj x a) ∧
      G.Attached {w | G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w} m ∧
      ∀ a ∈ X₂, G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} q a := by
  have hqN : q ∈ {w | w ∈ W ∧ ¬ G.Adj w x} := ⟨K.ringW q (by simp), fun h ↦ xq h.symm⟩
  have reach : ∀ L v R, X = L ++ v :: R → ¬ G.Adj x v → (∀ a ∈ R, ¬ G.Adj x a) →
      G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} q v := by
    intro L v R h hv hR
    have hvW : v ∈ W := K.ringW v (by
      have : v ∈ X := by rw [h]; simp
      rcases hX with rfl | rfl <;> simp [this])
    exact ReachIn.symm (K.reach_q xq (hX.imp (fun h' ↦ h' ▸ h) (fun h' ↦ h' ▸ h)) hv hR)
      ⟨hvW, fun h ↦ hv h.symm⟩
  have hex : ∃ v ∈ X, G.Adj x v := by
    by_contra! hc
    obtain ⟨a, X', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact hF a (reach [] a X' rfl (hc a (by simp)) fun b hb ↦ hc b (by simp [hb])) iX.1.symm
  obtain ⟨X₁, m, X₂, hm, hxm, hX₂⟩ := List.exists_last hex
  have hX₂' : ∀ a ∈ X₂, G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} q a := by
    intro a ha
    obtain ⟨L, R, hLR⟩ := List.append_of_mem ha
    refine reach (X₁ ++ m :: L) a R (by rw [hm, hLR]; simp) (hX₂ a ha) fun b hb ↦ hX₂ b ?_
    rw [hLR]; simp [hb]
  refine ⟨X₁, m, X₂, hm, hxm, hX₂, ?_, hX₂'⟩
  have i : G.IndList ((p :: X₁) ++ (m :: (X₂ ++ [q]))) := by
    have : p :: (X ++ [q]) = (p :: X₁) ++ (m :: (X₂ ++ [q])) := by rw [hm]; simp
    exact this ▸ iX
  cases X₂ with
  | nil => exact ⟨q, hq, i.right.1⟩
  | cons f X₂ => exact ⟨f, hq.trans (hX₂' f (by simp)), i.right.1⟩

/-- The main case of `join_p`: avoiding the neighbours of `x`, `u` reaches `q`, `u'` reaches a
neighbour of `p`, and `q` reaches no neighbour of `p`. -/
private theorem core (hG : G.EvenHoleFree) (K : G.IsHoleField W Y z p q A B) (zx : G.Adj z x)
    (zy : G.Adj z y) (zy' : G.Adj z y') (xy : G.Apart [x] [y]) (xy' : G.Apart [x] [y'])
    (yy' : G.Apart [y] [y']) (xp : G.Adj x p) (xq : ¬ G.Adj x q) (hy : y ∈ Y ∨ y' ∈ Y)
    (hy' : y' ∈ Y ∨ G.Adj y' q ∧ ¬ G.Adj y' p)
    (hw : ∀ w ∈ Y, G.Adj z w → ¬ G.Adj w x → G.BlocksArcs p q A B x →
      ∀ v ∈ p :: q :: (A ++ B), ¬ G.Adj w v)
    (hmin : G.BlocksArcs p q A B x → ∀ w ∈ Y, G.Adj z w → ¬ G.Adj w x →
      ∃ s ∈ W, G.Adj w s ∧ G.BlocksArcs p q A B s ∧ s ∉ p :: q :: (A ++ B) ∧
        G.contactRank p q A B x ≤ G.contactRank p q A B s)
    (hu : u ∈ {w | w ∈ W ∧ ¬ G.Adj w x}) (hu' : u' ∈ {w | w ∈ W ∧ ¬ G.Adj w x}) (hyu : G.Adj y u)
    (hyu' : G.Adj y' u') (hq : G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u q)
    (hp : ∃ w, G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u' w ∧ G.Adj w p)
    (hF : ∀ w, G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} q w → ¬ G.Adj w p) :
    G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u u' := by
  by_contra hnr
  set N := {w | w ∈ W ∧ ¬ G.Adj w x} with hN
  have hpW : p ∈ W := K.ringW p (by simp)
  have hqN : q ∈ N := ⟨K.ringW q (by simp), fun h ↦ xq h.symm⟩
  have hqu : G.ReachIn N q u := ReachIn.symm hq hu
  have zW : ∀ v ∈ W, G.Apart [z] [v] := fun v hv ↦
    apart_singleton.2 ⟨(K.hzW v hv).1.symm, (K.hzW v hv).2⟩
  obtain ⟨A₁, m, A₂, hA, xm, hA₂, tm, rA⟩ :=
    K.exists_last_adj xq hF hq (.inl rfl) K.loop.iA K.loop.hA
  obtain ⟨B₁, m', B₂, hB, xm', hB₂, tm', rB⟩ :=
    K.exists_last_adj xq hF hq (.inr rfl) K.loop.iB K.loop.hB
  have hmW : m ∈ W := K.ringW m (by rw [hA]; simp)
  have hmW' : m' ∈ W := K.ringW m' (by rw [hB]; simp)
  have blk : G.BlocksArcs p q A B x :=
    .inr ⟨.inl xp, ⟨m, by rw [hA]; simp, xm⟩, ⟨m', by rw [hB]; simp, xm'⟩⟩
  have common : ∀ {a b u u' c : V}, G.Adj z a → G.Adj z b → G.Apart [x] [a] → G.Apart [x] [b] →
      G.Apart [a] [b] → c ∈ W → G.Adj x c → u ∈ N → u' ∈ N → G.Adj a u → G.Adj b u' →
      G.Attached {w | G.ReachIn N u w} c → G.Attached {w | G.ReachIn N u' w} c → G.ReachIn N u u' :=
    fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ↦
      hG.reachIn_of_common K.hzW zx h1 h2 h3 h4 h5 h6 h7.symm h8 h9 h10 h11 h12 h13
  -- the set reached from `u'` is not next to `m` or `m'`
  have n' : ∀ c ∈ W, G.Adj x c → G.Attached {w | G.ReachIn N u w} c →
      ¬ G.Attached {w | G.ReachIn N u' w} c := fun c hc hxc h h' ↦
    hnr (common zy zy' xy xy' yy' hc hxc hu hu' hyu hyu' h h')
  have hp' : G.Attached {w | G.ReachIn N u' w} p := by
    obtain ⟨w, h1, h2⟩ := hp; exact ⟨w, h1, h2.symm⟩
  have hF' : ¬ G.Attached {w | G.ReachIn N u w} p := by
    rintro ⟨w, h1, h2⟩; exact hF w (hqu.trans h1) h2.symm
  -- a leaf `w` in `Y` next to a vertex `s` as in the hypothesis on the choice of `z`
  have fin : ∀ w s, w ∈ Y → G.Adj z w → G.Apart [x] [w] → s ∈ W → G.Adj w s →
      G.BlocksArcs p q A B s → s ∉ p :: q :: (A ++ B) →
      G.contactRank p q A B x ≤ G.contactRank p q A B s → (w = y ∧ y' ∉ Y ∨ w = y') → False := by
    intro w s hwY zw xw hsW ws hsB hsr hrk hwy
    have wx : ¬ G.Adj w x := fun h ↦ (xw x (by simp) w (by simp)).2 h.symm
    have sx : ¬ G.Adj s x := hG.not_adj_two zw zx xw.symm (zW s hsW) ws.symm
    have hsN : s ∈ N := ⟨hsW, sx⟩
    by_cases sp : G.Adj s p
    · have nsq : ¬ G.ReachIn N q s := fun h ↦ hF s h sp
      have sq : ¬ G.Adj s q := fun h ↦ nsq (.single ⟨h.symm, hsN⟩)
      -- the vertex `s` is next to `m` or `m'`
      obtain ⟨c, hcW, xc, sc, tc⟩ : ∃ c ∈ W, G.Adj x c ∧ G.Adj s c ∧
          G.Attached {w | G.ReachIn N u w} c := by
        rcases exists_of_contactRank hA hB xp xq sp sq xm xm' hA₂ hB₂ hrk
          with ⟨v, hv, hsv⟩ | ⟨v, hv, hsv⟩
        · rcases List.mem_cons.1 hv with rfl | hv
          exacts [⟨v, hmW, xm, hsv, tm⟩, absurd ((rA v hv).tail ⟨hsv.symm, hsN⟩) nsq]
        · rcases List.mem_cons.1 hv with rfl | hv
          exacts [⟨v, hmW', xm', hsv, tm'⟩, absurd ((rB v hv).tail ⟨hsv.symm, hsN⟩) nsq]
      rcases hwy with ⟨rfl, -⟩ | rfl
      · have h1 := common zy zy' xy xy' yy' hpW xp hsN hu' ws hyu' ⟨s, .refl, sp.symm⟩ hp'
        exact n' c hcW xc tc ⟨s, ReachIn.symm h1 hsN, sc.symm⟩
      · have h1 := common zy' zy xy' xy yy'.symm hcW xc hsN hu ws hyu ⟨s, .refl, sc.symm⟩ tc
        exact nsq (hqu.trans (ReachIn.symm h1 hsN))
    · have hs : G.Adj s q ∧ (∃ v ∈ A, G.Adj s v) ∧ ∃ v ∈ B, G.Adj s v := by
        rcases hsB with h | ⟨h, h1, h2⟩
        exacts [absurd h.1 sp, ⟨h.resolve_left sp, h1, h2⟩]
      have hus : G.ReachIn N u s := hq.tail ⟨hs.1.symm, hsN⟩
      have ty' : G.Attached {w | G.ReachIn N u w} y' := by
        rcases hwy with ⟨rfl, h⟩ | rfl
        exacts [⟨q, hq, (hy'.resolve_left h).1⟩, ⟨s, hus, ws⟩]
      have yp' : ¬ G.Adj y' p := fun h ↦
        hG.not_adj_two zx zy' xy' (zW p hpW) xp.symm h.symm
      have sub : ∀ u ∈ N, ∀ w ∈ {w | G.ReachIn N u w}, w ∈ W ∧ ¬ G.Adj w x := fun u hu w hw ↦
        ReachIn.mem hw hu
      have FF : ∀ w ∈ {w | G.ReachIn N u w}, ∀ v ∈ {w | G.ReachIn N u' w}, w ≠ v ∧ ¬ G.Adj w v := by
        intro w hw v hv
        have hv' : G.ReachIn N v u' := ReachIn.symm hv hu'
        refine ⟨?_, fun h ↦ hnr ((Relation.ReflTransGen.tail hw ⟨h, sub u' hu' v hv⟩).trans hv')⟩
        rintro rfl
        exact hnr (Relation.ReflTransGen.trans hw hv')
      have ap : ∀ c ∈ W, G.Adj x c → G.Attached {w | G.ReachIn N u w} c → G.Adj c p :=
        fun c hc xc tc ↦
        K.adj_p hG zx zy' xy' xp yp' hc xc (connOn_component u) (connOn_component u') (sub u hu)
          (sub u' hu') FF tc ty' hp' ⟨u', .refl, hyu'⟩ hF' (n' c hc xc tc)
      have first : ∀ (X X₁ X₂ : List V) (m : V), X = X₁ ++ m :: X₂ → G.IndList (p :: (X ++ [q])) →
          G.Adj m p → X₁ = [] := by
        rintro X X₁ X₂ m rfl i h
        cases X₁ with
        | nil => rfl
        | cons c X₁ =>
          exact absurd h.symm
            ((IndList.cons_cons.1 (show G.IndList (p :: c :: (X₁ ++ m :: X₂ ++ [q]))
            by simpa using i)).2.1 p (by simp) m (by simp)).2
      have hA₁ := first A A₁ A₂ m hA K.loop.iA (ap m hmW xm tm)
      have hB₁ := first B B₁ B₂ m' hB K.loop.iB (ap m' hmW' xm' tm')
      subst hA₁ hB₁
      rw [List.nil_append] at hA hB
      subst hA hB
      have hne : ∀ x, G.Adj z x → ∀ v ∈ p :: q :: (m :: A₂ ++ m' :: B₂), v ≠ x := by
        rintro x hx v hv rfl; exact (K.hzW _ (K.ringW _ hv)).2 hx
      refine K.loop.no_twin hG zx zw ws xw (zW s hsW) (apart_singleton.2 ⟨?_, fun h ↦ sx h.symm⟩)
        K.apart_z (fun a ha v hv ↦ ?_) (hne x zx)
        (fun v hv ↦ by rintro rfl; exact hsr hv) xm xm' hA₂ hB₂
        sp hs.2.1 hs.2.2
      · rintro rfl; exact (K.hzW _ hsW).2 zx
      · obtain rfl := List.mem_singleton.1 ha
        exact ⟨(hne a zw v hv).symm, hw a hwY zw wx blk v hv⟩
  by_cases hY : y' ∈ Y
  · have h : ¬ G.Adj y' x := fun h ↦ (xy' x (by simp) y' (by simp)).2 h.symm
    obtain ⟨s, h1, h2, h3, h4, h5⟩ := hmin blk y' hY zy' h
    exact fin y' s hY zy' xy' h1 h2 h3 h4 h5 (.inr rfl)
  · have hY' := hy.resolve_right hY
    have h : ¬ G.Adj y x := fun h ↦ (xy x (by simp) y (by simp)).2 h.symm
    obtain ⟨s, h1, h2, h3, h4, h5⟩ := hmin blk y hY' zy h
    exact fin y s hY' zy xy h1 h2 h3 h4 h5 (.inl ⟨rfl, hY⟩)

/-- **Joining two leaves**, when the third leaf `x` is adjacent to `p` and not to `q`. -/
private theorem join_p (hG : G.EvenHoleFree) (K : G.IsHoleField W Y z p q A B) (zx : G.Adj z x)
    (zy : G.Adj z y) (zy' : G.Adj z y') (xy : G.Apart [x] [y]) (xy' : G.Apart [x] [y'])
    (yy' : G.Apart [y] [y']) (xp : G.Adj x p) (xq : ¬ G.Adj x q)
    (hy : y ∈ Y ∨ G.Adj y p ∨ G.Adj y q) (hy' : y' ∈ Y ∨ G.Adj y' p ∨ G.Adj y' q)
    (hw : ∀ w ∈ Y, G.Adj z w → ¬ G.Adj w x → G.BlocksArcs p q A B x →
      ∀ v ∈ p :: q :: (A ++ B), ¬ G.Adj w v)
    (hmin : G.BlocksArcs p q A B x → ∀ w ∈ Y, G.Adj z w → ¬ G.Adj w x →
      ∃ s ∈ W, G.Adj w s ∧ G.BlocksArcs p q A B s ∧ s ∉ p :: q :: (A ++ B) ∧
        G.contactRank p q A B x ≤ G.contactRank p q A B s)
    (hu : u ∈ {w | w ∈ W ∧ ¬ G.Adj w x}) (hu' : u' ∈ {w | w ∈ W ∧ ¬ G.Adj w x}) (hyu : G.Adj y u)
    (hyu' : G.Adj y' u') : G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u u' := by
  have hp : p ∈ W := K.ringW p (by simp)
  have hq : q ∈ W := K.ringW q (by simp)
  have hqN : q ∈ {w | w ∈ W ∧ ¬ G.Adj w x} := ⟨hq, fun h ↦ xq h.symm⟩
  have zW : ∀ v ∈ W, G.Apart [z] [v] := fun v hv ↦
    apart_singleton.2 ⟨(K.hzW v hv).1.symm, (K.hzW v hv).2⟩
  have side : ∀ y, G.Adj z y → G.Apart [x] [y] → y ∈ Y ∨ G.Adj y p ∨ G.Adj y q →
      y ∈ Y ∨ G.Adj y q ∧ ¬ G.Adj y p := by
    intro y zy xy hy
    have yp : ¬ G.Adj y p := fun h ↦ hG.not_adj_two zx zy xy (zW p hp) xp.symm h.symm
    rcases hy with h | h | h
    exacts [.inl h, absurd h yp, .inr ⟨h, yp⟩]
  have sy := side y zy xy hy
  have sy' := side y' zy' xy' hy'
  have near_p : (∃ w, G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w ∧ G.Adj w p) →
      (∃ w, G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u' w ∧ G.Adj w p) →
        G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u u' := by
    rintro ⟨w, h1, h2⟩ ⟨w', h1', h2'⟩
    exact hG.reachIn_of_common K.hzW zx zy zy' xy xy' yy' hp xp.symm hu hu'
      hyu hyu' ⟨w, h1, h2.symm⟩
      ⟨w', h1', h2'.symm⟩
  have st := K.step hG zx zy xy xp xq sy hu hyu
  have st' := K.step hG zx zy' xy' xp xq sy' hu' hyu'
  by_cases hF : ∀ w, G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} q w → ¬ G.Adj w p
  · have hY : y ∈ Y ∨ y' ∈ Y := by
      by_contra! hc
      exact hG.not_adj_two zy zy' yy' (zW q hq) (sy.resolve_left hc.1).1.symm
        (sy'.resolve_left hc.2).1.symm
    rcases st with h | h <;> rcases st' with h' | h'
    · exact near_p h h'
    · exact ReachIn.symm
        (K.core hG zx zy' zy xy' xy yy'.symm xp xq hY.symm sy hw hmin hu' hu hyu' hyu
        h' h hF) hu'
    · exact K.core hG zx zy zy' xy xy' yy' xp xq hY sy' hw hmin hu hu' hyu hyu' h h' hF
    · exact h.trans (ReachIn.symm h' hu')
  · push Not at hF
    obtain ⟨w, h1, h2⟩ := hF
    exact near_p (st.elim id fun h ↦ ⟨w, h.trans h1, h2⟩) (st'.elim id fun h ↦ ⟨w, h.trans h1, h2⟩)

/-- **Joining two leaves**, when the third leaf `x` is adjacent to `p` and `q`. -/
private theorem join_pq (hG : G.EvenHoleFree) (K : G.IsHoleField W Y z p q A B) (zx : G.Adj z x)
    (zy : G.Adj z y) (zy' : G.Adj z y') (xy : G.Apart [x] [y]) (xy' : G.Apart [x] [y'])
    (yy' : G.Apart [y] [y']) (xp : G.Adj x p) (xq : G.Adj x q) (hy : y ∈ Y ∨ G.Adj y p ∨ G.Adj y q)
    (hy' : y' ∈ Y ∨ G.Adj y' p ∨ G.Adj y' q)
    (hw : ∀ w ∈ Y, G.Adj z w → ¬ G.Adj w x → G.BlocksArcs p q A B x →
      ∀ v ∈ p :: q :: (A ++ B), ¬ G.Adj w v)
    (hmin : G.BlocksArcs p q A B x → ∀ w ∈ Y, G.Adj z w → ¬ G.Adj w x →
      ∃ s ∈ W, G.Adj w s ∧ G.BlocksArcs p q A B s ∧ s ∉ p :: q :: (A ++ B) ∧
        G.contactRank p q A B x ≤ G.contactRank p q A B s)
    (hu : u ∈ {w | w ∈ W ∧ ¬ G.Adj w x}) (hu' : u' ∈ {w | w ∈ W ∧ ¬ G.Adj w x}) (hyu : G.Adj y u)
    (hyu' : G.Adj y' u') : G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u u' := by
  have hp : p ∈ W := K.ringW p (by simp)
  have hq : q ∈ W := K.ringW q (by simp)
  have blk : G.BlocksArcs p q A B x := .inl ⟨xp, xq⟩
  have zW : ∀ v ∈ W, G.Apart [z] [v] := fun v hv ↦
    apart_singleton.2 ⟨(K.hzW v hv).1.symm, (K.hzW v hv).2⟩
  -- each of the two other leaves lies in `Y` and is next to a vertex adjacent to `p` and `q`
  have side : ∀ y, G.Adj z y → G.Apart [x] [y] → y ∈ Y ∨ G.Adj y p ∨ G.Adj y q →
      y ∈ Y ∧ ∃ s ∈ {w | w ∈ W ∧ ¬ G.Adj w x}, G.Adj y s ∧ G.Adj s p ∧ G.Adj s q := by
    intro y zy xy hy
    have hyY : y ∈ Y := hy.resolve_right fun h ↦ h.elim
      (fun h ↦ hG.not_adj_two zx zy xy (zW p hp) xp.symm h.symm)
      fun h ↦ hG.not_adj_two zx zy xy (zW q hq) xq.symm h.symm
    obtain ⟨s, hs, ys, -, -, hr⟩ := hmin blk y hyY zy fun h ↦ (xy x (by simp) y (by simp)).2 h.symm
    exact ⟨hyY, s, ⟨hs, hG.not_adj_two zy zx xy.symm (zW s hs) ys.symm⟩, ys,
      contactRank_top xp xq hr⟩
  obtain ⟨hyY, s, hs, ys, sp, sq⟩ := side y zy xy hy
  obtain ⟨hyY', s', hs', ys', sp', sq'⟩ := side y' zy' xy' hy'
  have touch : ∀ y ∈ Y, G.Adj z y → G.Apart [x] [y] → ∀ u ∈ {w | w ∈ W ∧ ¬ G.Adj w x}, G.Adj y u →
      ∃ c, (c = p ∨ c = q) ∧ G.Attached {w | G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w} c := by
    intro y hyY zy xy u hu hyu
    obtain ⟨w, h | h, hr⟩ := K.near x zx u hu.1 hu.2 fun h ↦ hw y hyY zy
      (fun h ↦ (xy x (by simp) y (by simp)).2 h.symm) blk u h hyu
    exacts [⟨p, .inl rfl, w, hr, h.symm⟩, ⟨q, .inr rfl, w, hr, h.symm⟩]
  have both : ∀ s, G.Adj s p → G.Adj s q → ∀ c, c = p ∨ c = q →
      G.Attached {w | G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} s w} c := by
    rintro s h1 h2 c (rfl | rfl)
    exacts [⟨s, .refl, h1.symm⟩, ⟨s, .refl, h2.symm⟩]
  have common : ∀ {u u' c : V}, u ∈ {w | w ∈ W ∧ ¬ G.Adj w x} → u' ∈ {w | w ∈ W ∧ ¬ G.Adj w x} →
      G.Adj y u → G.Adj y' u' → c = p ∨ c = q →
      G.Attached {w | G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w} c →
      G.Attached {w | G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u' w} c →
      G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u u' := by
    intro u u' c h1 h2 h3 h4 hc h5 h6
    refine hG.reachIn_of_common K.hzW zx zy zy' xy xy' yy' ?_ ?_ h1 h2 h3 h4 h5 h6
    · rcases hc with rfl | rfl <;> assumption
    · rcases hc with rfl | rfl
      exacts [xp.symm, xq.symm]
  obtain ⟨c, hc, h1⟩ := touch y hyY zy xy u hu hyu
  obtain ⟨d, hd, h2⟩ := touch y' hyY' zy' xy' u' hu' hyu'
  have r1 := common hu hs' hyu ys' hc h1 (both s' sp' sq' c hc)
  have r2 := common hs hu' ys hyu' hd (both s sp sq d hd) h2
  have r3 :=
    common hs hs' ys ys' (.inl rfl) (both s sp sq p (.inl rfl)) (both s' sp' sq' p (.inl rfl))
  exact (r1.trans (ReachIn.symm r3 hs)).trans r2

/- **Joining two leaves.** Let `x`, `y`, `y'` be pairwise nonadjacent neighbours of `z`, with `x`
adjacent to `p` or `q`, and `y` and `y'` in `Y` or adjacent to `p` or `q`. Suppose that, if `x` is
as in `BlocksArcs`, every neighbour of `z` in `Y` nonadjacent to `x` is adjacent to no vertex of the
hole, and has a neighbour in `W` off the hole which is as in `BlocksArcs` and has at least the rank
of `x`. Then the neighbours of `y` and of `y'` in `W` which are not adjacent to `x` are joined in
`W` avoiding the neighbours of `x`. -/
theorem join (hG : G.EvenHoleFree) (K : G.IsHoleField W Y z p q A B) (zx : G.Adj z x)
    (zy : G.Adj z y) (zy' : G.Adj z y') (xy : G.Apart [x] [y]) (xy' : G.Apart [x] [y'])
    (yy' : G.Apart [y] [y']) (hx : G.Adj x p ∨ G.Adj x q) (hy : y ∈ Y ∨ G.Adj y p ∨ G.Adj y q)
    (hy' : y' ∈ Y ∨ G.Adj y' p ∨ G.Adj y' q)
    (hw : ∀ w ∈ Y, G.Adj z w → ¬ G.Adj w x → G.BlocksArcs p q A B x →
      ∀ v ∈ p :: q :: (A ++ B), ¬ G.Adj w v)
    (hmin : G.BlocksArcs p q A B x → ∀ w ∈ Y, G.Adj z w → ¬ G.Adj w x →
      ∃ s ∈ W, G.Adj w s ∧ G.BlocksArcs p q A B s ∧ s ∉ p :: q :: (A ++ B) ∧
        G.contactRank p q A B x ≤ G.contactRank p q A B s)
    (hu : u ∈ {w | w ∈ W ∧ ¬ G.Adj w x}) (hu' : u' ∈ {w | w ∈ W ∧ ¬ G.Adj w x}) (hyu : G.Adj y u)
    (hyu' : G.Adj y' u') : G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u u' := by
  by_cases xp : G.Adj x p
  · by_cases xq : G.Adj x q
    · exact K.join_pq hG zx zy zy' xy xy' yy' xp xq hy hy' hw hmin hu hu' hyu hyu'
    · exact K.join_p hG zx zy zy' xy xy' yy' xp xq hy hy' hw hmin hu hu' hyu hyu'
  · have xq := hx.resolve_left xp
    have h : ∀ v, v ∈ q :: p :: (A.reverse ++ B.reverse) ↔ v ∈ p :: q :: (A ++ B) := by
      intro v; simp only [List.mem_cons, List.mem_append, List.mem_reverse]; tauto
    have hb : G.BlocksArcs q p A.reverse B.reverse x → G.BlocksArcs p q A B x :=
      fun h ↦ by simpa using h.symm
    refine K.symm.join_p hG zx zy zy' xy xy' yy' xq xp (hy.imp id Or.symm) (hy'.imp id Or.symm)
      (fun w hwY zw wx hB v hv ↦ hw w hwY zw wx (hb hB) v ((h v).1 hv))
      (fun hB w hwY zw wx ↦ ?_) hu hu'
      hyu hyu'
    obtain ⟨s, h1, h2, h3, h4, h5⟩ := hmin (hb hB) w hwY zw wx
    refine ⟨s, h1, h2, h3.symm, fun h' ↦ h4 ((h s).1 h'), ?_⟩
    rw [contactRank_symm hx, contactRank_symm (h3.elim (fun h ↦ .inl h.1) fun h ↦ h.1)]
    exact h5

end IsHoleField

end SimpleGraph
