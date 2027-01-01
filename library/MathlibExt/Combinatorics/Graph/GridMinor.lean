/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.GraphMinor
public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
import MathlibExt.Combinatorics.Graph.MinorBranchSets
import MathlibExt.Combinatorics.SimpleGraph.Menger.SetLinkage
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The grid theorem

Finite graphs of large tree-width have large grid minors. Tree-width is
`SimpleGraph.HasTreewidthAtMost`, graph minors are `MetaMathlibExt.IsMinor` on bundled finite
graphs, and the `r × r` grid is the box product `pathGraph r □ pathGraph r` of two paths.

## Main result

* `MetaMathlibExt.exists_grid_minor_of_not_hasTreewidthAtMost`: for every `r` there is a `k` such
  that every finite graph of tree-width greater than `k` has the `r × r` grid as a minor.
-/

namespace MetaMathlibExt

open SimpleGraph StatMech.Combinatorics

namespace GridMinor

variable {V : Type*} {G H : SimpleGraph V}

/-- `x` and `y` are joined by a walk of `G` all of whose vertices lie in `X`. -/
private def JoinedInside (G : SimpleGraph V) (X : Set V) (x y : V) : Prop :=
  ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∈ X

namespace JoinedInside

variable {X Y : Set V} {x y z : V}

private theorem refl (h : x ∈ X) : JoinedInside G X x x := ⟨.nil, by simpa using h⟩

private theorem symm (h : JoinedInside G X x y) : JoinedInside G X y x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

private theorem trans (h : JoinedInside G X x y) (h' : JoinedInside G X y z) :
    JoinedInside G X x z := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.append q, fun v hv ↦ (Walk.mem_support_append_iff p q |>.mp hv).elim (hp v) (hq v)⟩

private theorem mono (h : JoinedInside G X x y) (hXY : X ⊆ Y) : JoinedInside G Y x y := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v hv ↦ hXY (hp v hv)⟩

private theorem mono_adj (h : JoinedInside G X x y)
    (hGH : ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → H.Adj u v) : JoinedInside H X x y := by
  obtain ⟨p, hp⟩ := h
  induction p with
  | nil => exact ⟨.nil, hp⟩
  | cons h p ih =>
    simp only [Walk.support_cons, List.mem_cons, forall_eq_or_imp] at hp
    obtain ⟨q, hq⟩ := ih hp.2
    exact ⟨.cons (hGH _ hp.1 _ (hp.2 _ p.start_mem_support) h) q, by simpa using ⟨hp.1, hq⟩⟩

private theorem of_adj (hx : x ∈ X) (hy : y ∈ X) (h : G.Adj x y) : JoinedInside G X x y :=
  ⟨.cons h .nil, by simp [hx, hy]⟩

private theorem left_mem (h : JoinedInside G X x y) : x ∈ X := by
  obtain ⟨p, hp⟩ := h
  exact hp _ p.start_mem_support

private theorem right_mem (h : JoinedInside G X x y) : y ∈ X := h.symm.left_mem

/-- A walk inside `X` from outside `Y` to `Y` stays outside `Y` until an edge enters `Y`. -/
private theorem exists_entry (h : JoinedInside G X x y) (hx : x ∉ Y) (hy : y ∈ Y) :
    ∃ u v, JoinedInside G (X \ Y) x u ∧ G.Adj u v ∧ v ∈ X ∩ Y := by
  obtain ⟨p, hp⟩ := h
  induction p with
  | nil => exact (hx hy).elim
  | @cons a b c hab p ih =>
    simp only [Walk.support_cons, List.mem_cons, forall_eq_or_imp] at hp
    by_cases hb : b ∈ Y
    · exact ⟨a, b, .refl ⟨hp.1, hx⟩, hab, hp.2 b p.start_mem_support, hb⟩
    · obtain ⟨u, v, hu, huv, hv⟩ := ih hb hy hp.2
      exact ⟨u, v, .trans (.of_adj ⟨hp.1, hx⟩ hu.left_mem hab) hu, huv, hv⟩

/-- A walk inside `X` that starts in a set closed under adjacency within `X` ends in it. -/
private theorem mem_of_closed (h : JoinedInside G X x y) (hx : x ∈ Y)
    (hY : ∀ u ∈ Y, ∀ v ∈ X, G.Adj u v → v ∈ Y) : y ∈ Y := by
  by_contra hy
  obtain ⟨u, v, hu, huv, hv⟩ := h.exists_entry (Y := Yᶜ) (not_not.mpr hx) hy
  exact hv.2 (hY u (not_not.mp hu.right_mem.2) v hv.1 huv)

end JoinedInside

/-- Consecutive adjacent vertices of `X` are joined inside `X`. -/
private theorem joined_of_chain {X : Set V} {g : ℕ → V} {m m' : ℕ} (hm : m ≤ m')
    (hX : ∀ k, m ≤ k → k ≤ m' → g k ∈ X) (hg : ∀ k, m ≤ k → k < m' → G.Adj (g k) (g (k + 1))) :
    JoinedInside G X (g m) (g m') := by
  induction m', hm using Nat.le_induction with
  | base => exact .refl (hX m le_rfl le_rfl)
  | succ m' hm ih =>
    exact .trans (ih (fun k h h' ↦ hX k h (by omega)) fun k h h' ↦ hg k h (by omega))
      (.of_adj (hX m' hm (by omega)) (hX (m' + 1) (by omega) le_rfl) (hg m' hm (by omega)))

private theorem joined_of_walk {X : Set V} {a b : X} (p : (G.induce X).Walk a b) :
    JoinedInside G X a b := by
  induction p with
  | nil => exact .refl (Subtype.property _)
  | cons h _ ih => exact .trans (.of_adj (Subtype.property _) (Subtype.property _) h) ih

private theorem connected_iff_joined {X : Set V} :
    (G.induce X).Connected ↔ X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, JoinedInside G X x y := by
  constructor
  · intro h
    obtain ⟨⟨x, hx⟩⟩ := h.nonempty
    refine ⟨⟨x, hx⟩, fun x hx y hy ↦ ?_⟩
    obtain ⟨p⟩ := h.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    exact joined_of_walk p
  · rintro ⟨⟨x, hx⟩, h⟩
    have : Nonempty X := ⟨⟨x, hx⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p, hp⟩ := h a a.property b b.property
    exact ⟨p.induce X hp⟩

private theorem joined_of_connected {X : Set V} (h : (G.induce X).Connected) {x y : V}
    (hx : x ∈ X) (hy : y ∈ X) : JoinedInside G X x y :=
  (connected_iff_joined.mp h).2 x hx y hy

/-- A set is connected if each of its vertices is joined to a fixed one inside the set. -/
private theorem connected_of_center {X : Set V} {x : V} (hx : x ∈ X)
    (h : ∀ y ∈ X, JoinedInside G X y x) : (G.induce X).Connected :=
  connected_iff_joined.mpr ⟨⟨x, hx⟩, fun y hy z hz ↦ (h y hy).trans (h z hz).symm⟩

/-- The vertices joined to `x` inside `X` form a connected set. -/
private theorem connected_joined {X : Set V} {x : V} (hx : x ∈ X) :
    (G.induce {y | JoinedInside G X x y}).Connected := by
  classical
  refine connected_of_center (.refl hx) fun y hy ↦ .symm ?_
  obtain ⟨p, hp⟩ := hy
  exact ⟨p, fun v hv ↦ ⟨p.takeUntil v hv, fun w hw ↦
    hp w (p.support_takeUntil_subset_support hv hw)⟩⟩

/-! ### Linked connected sets from a bramble -/

section Mesh

variable {ι : Type*} {𝓑 : Set (Set V)} {c : ℕ} {C : Set V} {A : ι → Set V}

/-- A connected set `C` containing a member of the bramble, whose neighbours lie in disjoint
connected or empty sets `A i`, at most `c` in each. -/
private structure Config (G : SimpleGraph V) (𝓑 : Set (Set V)) (c : ℕ) (C : Set V)
    (A : ι → Set V) : Prop where
  conn : (G.induce C).Connected
  big : ∃ X ∈ 𝓑, X ⊆ C
  preconn : ∀ i, (G.induce (A i)).Preconnected
  disj : ∀ i, Disjoint (A i) C
  pairwise : Pairwise fun i j ↦ Disjoint (A i) (A j)
  boundary : ∀ u ∈ C, ∀ v ∉ C, G.Adj u v → ∃ i, v ∈ A i
  small : ∀ i, {v ∈ A i | ∃ u ∈ C, G.Adj u v}.ncard ≤ c

/-- Removing a small set `S` from `C` leaves a connected part containing a member of the bramble,
whose neighbours lie in `S` or outside `C`. -/
private theorem Config.exists_part [Finite V] [Fintype ι] (h : Config G 𝓑 c C A)
    (hB : G.IsBramble 𝓑) (hord : hB.OrderGT (Fintype.card ι * c + c)) {S : Set V}
    (hS : S.ncard ≤ c) :
    ∃ C' ⊆ C \ S, (G.induce C').Connected ∧ (∃ X ∈ 𝓑, X ⊆ C') ∧
      ∀ u ∈ C', ∀ v ∉ C', G.Adj u v → v ∈ S ∨ v ∉ C := by
  classical
  let N (i : ι) : Set V := {v ∈ A i | ∃ u ∈ C, G.Adj u v}
  let T : Set V := (⋃ i, N i) ∪ S
  have hT : T.ncard ≤ Fintype.card ι * c + c := by
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ hS)
    calc
      (⋃ i, N i).ncard ≤ ∑ i, (N i).ncard := by
        simpa using Finset.univ.set_ncard_biUnion_le N
      _ ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ ↦ h.small i
      _ = Fintype.card ι * c := by simp
  obtain ⟨X, hX, hXT⟩ := hord T.toFinite.toFinset (by
    rwa [← Set.ncard_eq_toFinset_card])
  have hXT' (x) (hx : x ∈ X) : x ∉ T := fun h ↦ hXT x hx (by simpa using h)
  obtain ⟨Y, hY, hYC⟩ := h.big
  have hstep (u) (hu : u ∈ C) (v) (hv : v ∈ X) (huv : G.Adj u v) : v ∈ C := by
    by_contra hvC
    obtain ⟨i, hi⟩ := h.boundary u hu v hvC huv
    exact hXT' v hv (Or.inl (Set.mem_iUnion.mpr ⟨i, hi, u, hu, huv⟩))
  obtain ⟨z, hzX, hzC⟩ : ∃ z ∈ X, z ∈ C := by
    rcases hB.2 X hX Y hY with ⟨z, hz, hz'⟩ | ⟨x, hx, y, hy, hxy⟩
    · exact ⟨z, hz, hYC hz'⟩
    · exact ⟨x, hx, hstep y (hYC hy) x hx hxy.symm⟩
  have hXC : X ⊆ C \ S := fun x hx ↦
    ⟨(joined_of_connected (hB.1 X hX) hzX hx).mem_of_closed hzC hstep,
      fun h ↦ hXT' x hx (Or.inr h)⟩
  refine ⟨{y | JoinedInside G (C \ S) z y}, fun y hy ↦ hy.right_mem,
    connected_joined (hXC hzX), ⟨X, hX, fun x hx ↦
      (joined_of_connected (hB.1 X hX) hzX hx).mono hXC⟩, fun u hu v hv huv ↦ ?_⟩
  by_contra! hcon
  exact hv (hu.trans (.of_adj hu.right_mem ⟨hcon.2, hcon.1⟩ huv))

/-- Pass to a smaller part `C'` of `C`, replacing the set `A i` by a set `D` that contains `S`. -/
private theorem Config.step [Finite V] [DecidableEq ι] (h : Config G 𝓑 c C A) {S C' D : Set V}
    (i : ι) (hS : S.ncard ≤ c) (hC' : C' ⊆ C \ S) (hconn : (G.induce C').Connected)
    (hbig : ∃ X ∈ 𝓑, X ⊆ C') (hnbr : ∀ u ∈ C', ∀ v ∉ C', G.Adj u v → v ∈ S ∨ v ∉ C)
    (hD : (G.induce D).Preconnected) (hSD : S ⊆ D) (hDA : ∀ j ≠ i, Disjoint D (A j))
    (hDC : Disjoint D C') (hA : ∀ v ∈ A i, ∀ u ∈ C', ¬G.Adj u v) :
    Config G 𝓑 c C' (Function.update A i D) := by
  have hCC' : C' ⊆ C := hC'.trans Set.sdiff_subset
  refine ⟨hconn, hbig, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact h.preconn j
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · simpa using hDC
    · simpa [hj] using (h.disj j).mono_right hCC'
  · intro j k hjk
    rcases eq_or_ne j i with hj | hj <;> rcases eq_or_ne k i with hk | hk
    · exact (hjk (hj.trans hk.symm)).elim
    · simpa [hj, hk] using hDA k hk
    · simpa [hj, hk] using (hDA j hj).symm
    · simpa [hj, hk] using h.pairwise hjk
  · intro u hu v hv huv
    rcases hnbr u hu v hv huv with hvS | hvC
    · exact ⟨i, by simpa using hSD hvS⟩
    · obtain ⟨j, hj⟩ := h.boundary u (hCC' hu) v hvC huv
      refine ⟨j, ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · exact (hA v hj u hu huv).elim
      · simpa [hji] using hj
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · refine (Set.ncard_le_ncard ?_).trans hS
      rintro v ⟨hv, u, hu, huv⟩
      rw [Function.update_self] at hv
      refine (hnbr u hu v (fun hvC' ↦ Set.disjoint_left.mp hDC hv hvC') huv).resolve_right
        fun hvC ↦ ?_
      obtain ⟨k, hk⟩ := h.boundary u (hCC' hu) v hvC huv
      rcases eq_or_ne k j with rfl | hkj
      · exact hA v hk u hu huv
      · exact Set.disjoint_left.mp (hDA k hkj) hv hk
    · rw [Function.update_of_ne hj]
      refine (Set.ncard_le_ncard ?_).trans (h.small j)
      rintro v ⟨hv, u, hu, huv⟩
      exact ⟨hv, u, hCC' hu, huv⟩

end Mesh

/-- If adding `s` to a separated region joins `x` to `y`, then `s` is attached to `x`. -/
private theorem attached_of_joined {C S : Set V} {s x y : V}
    (h : JoinedInside G (C \ (S \ {s})) x y) (h' : ¬JoinedInside G (C \ S) x y) :
    x = s ∨ ∃ u, JoinedInside G (C \ S) x u ∧ G.Adj u s := by
  by_cases hxs : x = s
  · exact Or.inl hxs
  have hx : x ∈ C \ S := ⟨h.left_mem.1, fun hxS ↦ h.left_mem.2 ⟨hxS, hxs⟩⟩
  obtain ⟨u, v, hu, huv, hv⟩ :=
    h.exists_entry (Y := {v | JoinedInside G (C \ S) x v}ᶜ) (not_not.mpr (.refl hx)) h'
  have hu' : JoinedInside G (C \ S) x u := not_not.mp hu.right_mem.2
  obtain rfl : v = s := by
    by_contra hvs
    exact hv.2 (hu'.trans (.of_adj hu'.right_mem ⟨hv.1.1, fun hvS ↦ hv.1.2 ⟨hvS, hvs⟩⟩ huv))
  exact Or.inr ⟨u, hu', huv⟩

/-- **Linked connected sets from a bramble.** A bramble of order more than `(m + 1) c` gives a
vertex set `C` and `m` disjoint connected sets outside `C` such that the neighbours in `C` of any
two of these sets cannot be separated in `C` by `c` vertices. -/
private theorem exists_mesh [Finite V] {ι : Type*} [Fintype ι] {𝓑 : Set (Set V)}
    (hB : G.IsBramble 𝓑) {c : ℕ} (hc : 0 < c) (h : hB.OrderGT (Fintype.card ι * c + c)) :
    ∃ (C : Set V) (A : ι → Set V), (∀ i, (G.induce (A i)).Connected) ∧
      (∀ i, Disjoint (A i) C) ∧ (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
      ∀ i j, i ≠ j → ∀ S : Finset V, S.card ≤ c →
        ∃ x y, (∃ a ∈ A i, G.Adj a x) ∧ (∃ a ∈ A j, G.Adj a y) ∧ JoinedInside G (C \ S) x y := by
  classical
  obtain ⟨X, hX, -⟩ := h ∅ (by simp)
  obtain ⟨⟨z, hz⟩⟩ := (hB.1 X hX).nonempty
  have h₀ : Config G 𝓑 c {y | JoinedInside G Set.univ z y} (fun _ : ι ↦ (∅ : Set V)) := by
    refine ⟨connected_joined trivial, ⟨X, hX, fun x hx ↦
      (joined_of_connected (hB.1 X hX) hz hx).mono (Set.subset_univ _)⟩,
      fun _ a ↦ a.property.elim, by simp, fun _ _ _ ↦ by simp, fun u hu v hv huv ↦ ?_, by simp⟩
    exact (hv (hu.trans (.of_adj trivial trivial huv))).elim
  -- Descend on the size of `C`.
  suffices H : ∀ (n : ℕ) (C : Set V) (A : ι → Set V), C.ncard = n → Config G 𝓑 c C A → _ from
    H _ _ _ rfl h₀
  intro n
  induction n using Nat.strong_induction_on with | _ n ih
  intro C A hn hCA
  have hlt {S C' : Set V} (hS : S.Nonempty) (hSC : S ⊆ C) (hC' : C' ⊆ C \ S) : C'.ncard < n := by
    obtain ⟨s, hs⟩ := hS
    exact hn ▸ Set.ncard_lt_ncard ⟨hC'.trans Set.sdiff_subset, fun hC ↦ (hC' (hC (hSC hs))).2 hs⟩
  -- A set `A i` without neighbours in `C` is replaced by a vertex of `C`.
  by_cases hne : ∀ i, ∃ u ∈ C, ∃ v ∈ A i, G.Adj u v
  swap
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    obtain ⟨⟨v, hv⟩⟩ := hCA.conn.nonempty
    obtain ⟨C', hC', hconn, hbig, hnbr⟩ :=
      hCA.exists_part hB h (S := {v}) (by rwa [Set.ncard_singleton])
    refine ih _ (hlt ⟨v, rfl⟩ (by simpa using hv) hC') C' _ rfl
      (hCA.step (D := {v}) i (by rwa [Set.ncard_singleton]) hC' hconn hbig hnbr
        Preconnected.of_subsingleton subset_rfl (fun j _ ↦ ?_) ?_
        fun w hw u hu ↦ hi u (hC' hu).1 w hw)
    · exact Set.disjoint_singleton_left.mpr fun hvj ↦ Set.disjoint_left.mp (hCA.disj j) hvj hv
    · exact Set.disjoint_singleton_left.mpr fun hvC ↦ (hC' hvC).2 rfl
  by_cases hsep : ∀ i j, i ≠ j → ∀ S : Finset V, S.card ≤ c →
      ∃ x y, (∃ a ∈ A i, G.Adj a x) ∧ (∃ a ∈ A j, G.Adj a y) ∧ JoinedInside G (C \ S) x y
  · refine ⟨C, A, fun i ↦ ?_, hCA.disj, hCA.pairwise, hsep⟩
    obtain ⟨-, -, v, hv, -⟩ := hne i
    have : Nonempty (A i) := ⟨⟨v, hv⟩⟩
    exact ⟨hCA.preconn i⟩
  push Not at hsep
  obtain ⟨i, j, hij, S, hS, hsep⟩ := hsep
  -- Take a minimal separator inside `C`.
  let P (T : Set V) : Prop := ∀ x y, (∃ a ∈ A i, G.Adj a x) → (∃ a ∈ A j, G.Adj a y) →
    ¬JoinedInside G (C \ T) x y
  obtain ⟨T, hTS, hT⟩ := exists_minimal_le_of_wellFoundedLT P (↑S ∩ C) (by
    intro x y hx hy hxy
    refine hsep x y hx hy (hxy.mono ?_)
    exact fun v hv ↦ ⟨hv.1, fun hvS ↦ hv.2 ⟨hvS, hv.1⟩⟩)
  have hTC : T ⊆ C := fun v hv ↦ (hTS hv).2
  have hTc : T.ncard ≤ c := by
    refine (Set.ncard_le_ncard fun v hv ↦ (hTS hv).1).trans ?_
    rwa [Set.ncard_coe_finset]
  have hattach (s) (hs : s ∈ T) : ∃ x y, (∃ a ∈ A i, G.Adj a x) ∧ (∃ a ∈ A j, G.Adj a y) ∧
      JoinedInside G (C \ (T \ {s})) x y := by
    by_contra! hcon
    exact ((hT.2 (y := T \ {s}) (fun x y hx hy ↦ hcon x y hx hy) Set.sdiff_subset) hs).2 rfl
  have hTne : T.Nonempty := by
    obtain ⟨u, hu, a, ha, hua⟩ := hne i
    obtain ⟨v, hv, b, hb, hvb⟩ := hne j
    by_contra! hT0
    exact hT.1 u v ⟨a, ha, hua.symm⟩ ⟨b, hb, hvb.symm⟩
      (by simpa [hT0] using joined_of_connected hCA.conn hu hv)
  obtain ⟨C', hC', hconn, hbig, hnbr⟩ := hCA.exists_part hB h hTc
  -- One of the two sets has no neighbour in `C'`; it swallows its side of the separator.
  have key (k : ι) (hk : ∀ v ∈ A k, ∀ u ∈ C', ¬G.Adj u v)
      (hkT : ∀ s ∈ T, ∃ x, (∃ a ∈ A k, G.Adj a x) ∧
        (x = s ∨ ∃ u, JoinedInside G (C \ T) x u ∧ G.Adj u s)) :
      ∃ A' : ι → Set V, Config G 𝓑 c C' A' := by
    let R : Set V := {v | ∃ x, (∃ a ∈ A k, G.Adj a x) ∧ JoinedInside G (C \ T) x v}
    have hRC : R ⊆ C := fun v ⟨_, _, hv⟩ ↦ hv.right_mem.1
    let D := A k ∪ (R ∪ T)
    have hRD : R ⊆ D := fun v hv ↦ Or.inr (Or.inl hv)
    have hTD : T ⊆ D := fun v hv ↦ Or.inr (Or.inr hv)
    obtain ⟨-, -, a₀, ha₀, -⟩ := hne k
    have hA (a) (ha : a ∈ A k) : JoinedInside G D a a₀ := by
      have : Nonempty (A k) := ⟨⟨a₀, ha₀⟩⟩
      exact (joined_of_connected ⟨hCA.preconn k⟩ ha ha₀).mono Set.subset_union_left
    have hR (v) (hv : v ∈ R) : JoinedInside G D v a₀ := by
      obtain ⟨x, ⟨a, ha, hax⟩, hxv⟩ := hv
      have hx : JoinedInside G D x v :=
        (joined_of_connected (connected_joined hxv.left_mem) (.refl hxv.left_mem) hxv).mono
          fun w hw ↦ hRD ⟨x, ⟨a, ha, hax⟩, hw⟩
      exact hx.symm.trans ((JoinedInside.of_adj hx.left_mem (Or.inl ha) hax.symm).trans (hA a ha))
    have hD : (G.induce D).Connected := by
      refine connected_of_center (Or.inl ha₀) ?_
      rintro v (hv | hv | hv)
      · exact hA v hv
      · exact hR v hv
      · obtain ⟨x, ⟨a, ha, hax⟩, rfl | ⟨u, hu, huv⟩⟩ := hkT v hv
        · exact .trans (.of_adj (hTD hv) (Or.inl ha) hax.symm) (hA a ha)
        · have huR : u ∈ R := ⟨x, ⟨a, ha, hax⟩, hu⟩
          exact .trans (.of_adj (hTD hv) (hRD huR) huv.symm) (hR u huR)
    refine ⟨_, hCA.step k hTc hC' hconn hbig hnbr hD.preconnected hTD (fun l hl ↦ ?_) ?_ hk⟩
    · refine Set.disjoint_union_left.mpr ⟨hCA.pairwise hl.symm, ?_⟩
      exact (hCA.disj l).symm.mono_left (Set.union_subset hRC hTC)
    · refine Set.disjoint_left.mpr ?_
      rintro v (hv | ⟨x, ⟨a, ha, hax⟩, hxv⟩ | hv) hvC'
      · exact Set.disjoint_left.mp (hCA.disj k) hv (hC' hvC').1
      · refine hk a ha x (hxv.symm.mem_of_closed hvC' fun u hu w hw huw ↦ ?_) hax.symm
        by_contra hwC'
        exact (hnbr u hu w hwC' huw).elim hw.2 fun h ↦ h hw.1
      · exact (hC' hvC').2 hv
  have hor : (∀ v ∈ A i, ∀ u ∈ C', ¬G.Adj u v) ∨ ∀ v ∈ A j, ∀ u ∈ C', ¬G.Adj u v := by
    by_contra! hcon
    obtain ⟨⟨a, ha, u, hu, hua⟩, b, hb, v, hv, hvb⟩ := hcon
    exact hT.1 u v ⟨a, ha, hua.symm⟩ ⟨b, hb, hvb.symm⟩ ((joined_of_connected hconn hu hv).mono hC')
  obtain ⟨A', hA'⟩ : ∃ A' : ι → Set V, Config G 𝓑 c C' A' := by
    rcases hor with hk | hk
    · refine key i hk fun s hs ↦ ?_
      obtain ⟨x, y, hx, hy, hxy⟩ := hattach s hs
      exact ⟨x, hx, attached_of_joined hxy (hT.1 x y hx hy)⟩
    · refine key j hk fun s hs ↦ ?_
      obtain ⟨x, y, hx, hy, hxy⟩ := hattach s hs
      exact ⟨y, hy, attached_of_joined hxy.symm fun h ↦ hT.1 x y hx hy h.symm⟩
  exact ih _ (hlt hTne hTC hC') C' A' rfl hA'

/-! ### Links between disjoint sets met by a connected set -/

/-- In a graph with all degrees at most `r`, at most `(r + 1) ^ n` vertices have a walk of length at
most `n` to a given vertex. -/
private theorem card_ball_le {α : Type*} [Fintype α] (Γ : SimpleGraph α)
    [DecidableRel Γ.Adj] {r : ℕ} (hr : ∀ v, Γ.degree v ≤ r) (z : α) (n : ℕ) :
    {v | ∃ p : Γ.Walk v z, p.length ≤ n}.ncard ≤ (r + 1) ^ n := by
  classical
  induction n with
  | zero =>
    refine (Set.ncard_le_ncard (t := {z}) ?_).trans (by simp)
    rintro v ⟨p, hp⟩
    exact Walk.eq_of_length_eq_zero (Nat.le_zero.mp hp)
  | succ n ih =>
    let B : Finset α := Finset.univ.filter fun v ↦ ∃ p : Γ.Walk v z, p.length ≤ n
    have hB : B.card ≤ (r + 1) ^ n := by
      rw [← Set.ncard_coe_finset]
      simpa [B] using ih
    have hsub : {v | ∃ p : Γ.Walk v z, p.length ≤ n + 1} ⊆
        ↑(B.biUnion fun u ↦ insert u (Γ.neighborFinset u)) := by
      rintro v ⟨p, hp⟩
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_insert,
        mem_neighborFinset, B, Finset.mem_filter, Finset.mem_univ, true_and]
      cases p with
      | nil => exact ⟨z, ⟨.nil, Nat.zero_le _⟩, Or.inl rfl⟩
      | cons h p => exact ⟨_, ⟨p, by simpa using hp⟩, Or.inr h.symm⟩
    calc
      _ ≤ (B.biUnion fun u ↦ insert u (Γ.neighborFinset u)).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub
      _ ≤ B.card * (r + 1) := Finset.card_biUnion_le_card_mul _ _ _ fun u _ ↦
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hr u))
      _ ≤ (r + 1) ^ (n + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ hB

/-- A connected graph with enough vertices contains a path on `r` vertices or a vertex with `r`
neighbours. -/
private theorem exists_path_or_star (r : ℕ) (Γ : SimpleGraph (Fin ((r + 1) ^ r + 1)))
    (hΓ : Γ.Connected) : ∃ q : Fin r → Fin ((r + 1) ^ r + 1), Function.Injective q ∧
      ((∀ b b' : Fin r, b.val + 1 = b'.val → Γ.Adj (q b) (q b')) ∨ ∃ z, ∀ b, Γ.Adj z (q b)) := by
  classical
  by_cases hdeg : ∃ z, r ≤ Γ.degree z
  · obtain ⟨z, hz⟩ := hdeg
    refine ⟨(Γ.neighborFinset z).orderEmbOfCardLe hz, RelEmbedding.injective _,
      Or.inr ⟨z, fun b ↦ ?_⟩⟩
    exact (Γ.mem_neighborFinset _ _).mp (Finset.orderEmbOfCardLe_mem _ hz b)
  push Not at hdeg
  let z : Fin ((r + 1) ^ r + 1) := 0
  have hball := card_ball_le Γ (fun v ↦ (hdeg v).le) z r
  obtain ⟨v, hv⟩ : ∃ v, v ∉ {v | ∃ p : Γ.Walk v z, p.length ≤ r} := by
    by_contra! hall
    rw [Set.eq_univ_of_forall hall, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      at hball
    omega
  obtain ⟨p, hp⟩ := (hΓ.preconnected v z).exists_isPath
  have hlen : r < p.length := by
    by_contra! hle
    exact hv ⟨p, hle⟩
  refine ⟨fun b ↦ p.getVert b, fun b b' hb ↦ Fin.ext (hp.getVert_injOn ?_ ?_ hb), Or.inl ?_⟩
  · exact (b.isLt.trans hlen).le
  · exact (b'.isLt.trans hlen).le
  · intro b b' hb
    change Γ.Adj (p.getVert b) (p.getVert b')
    rw [← hb]
    exact p.adj_getVert_succ (b.isLt.trans hlen)

/-- **Links between disjoint sets.** If a connected set `W` meets `(r + 1) ^ r + 1` disjoint
connected sets `T b`, then `r` of them can be listed as `T (q 0), …, T (q (r - 1))` so that each
is joined to the next through a set `L`, within the union of all these sets, that avoids the other
listed ones. -/
private theorem exists_links {r : ℕ} {W : Set V} (hW : (H.induce W).Connected)
    {T : Fin ((r + 1) ^ r + 1) → Set V} (hT : ∀ b, (H.induce (T b)).Connected)
    (hdisj : ∀ b b' v, v ∈ T b → v ∈ T b' → b = b') (hmeet : ∀ b, ∃ v ∈ W, v ∈ T b) :
    ∃ q : Fin r → Fin ((r + 1) ^ r + 1), Function.Injective q ∧ ∀ b, ∃ L ⊆ W ∪ ⋃ c, T c,
      (H.induce (L ∪ T (q b))).Connected ∧ (∀ c, ∀ v ∈ L, v ∈ T (q c) → c = b) ∧
        ∀ b' : Fin r, b.val + 1 = b'.val → ∃ x ∈ L, ∃ y ∈ T (q b'), H.Adj x y := by
  -- Two indices are adjacent when a walk inside `W` joins their sets without meeting another one.
  let U (b b' : Fin ((r + 1) ^ r + 1)) : Set V := {v | v ∈ W ∧ ∀ c, v ∈ T c → c = b ∨ c = b'}
  let Γ : SimpleGraph (Fin ((r + 1) ^ r + 1)) :=
    { Adj := fun b b' ↦ b ≠ b' ∧ ∃ x ∈ T b, ∃ y ∈ T b', JoinedInside H (U b b') x y
      symm := ⟨fun b b' ⟨hne, x, hx, y, hy, hxy⟩ ↦
        ⟨hne.symm, y, hy, x, hx, hxy.symm.mono fun v hv ↦ ⟨hv.1, fun c hc ↦ (hv.2 c hc).symm⟩⟩⟩
      loopless := ⟨fun b hb ↦ hb.1 rfl⟩ }
  have hreach {b' : Fin ((r + 1) ^ r + 1)} {u y : V} (p : H.Walk u y) :
      (∀ v ∈ p.support, v ∈ W) → y ∈ T b' → ∀ b, (∃ x ∈ T b,
        JoinedInside H {v | v ∈ W ∧ ∀ c, v ∈ T c → c = b} x u) → Γ.Reachable b b' := by
    induction p with
    | nil =>
      rintro - hy b ⟨x, hx, hxu⟩
      rw [hxu.right_mem.2 b' hy]
    | @cons u w y huw p ih =>
      rintro hp hy b ⟨x, hx, hxu⟩
      simp only [Walk.support_cons, List.mem_cons, forall_eq_or_imp] at hp
      have hw : w ∈ W := hp.2 w p.start_mem_support
      by_cases hc : ∃ c ≠ b, w ∈ T c
      · obtain ⟨c, hcb, hwc⟩ := hc
        refine .trans (Adj.reachable ⟨hcb.symm, x, hx, w, hwc, ?_⟩)
          (ih hp.2 hy c ⟨w, hwc, .refl ⟨hw, fun c' hc' ↦ hdisj c' c w hc' hwc⟩⟩)
        have hxu' : JoinedInside H (U b c) x u :=
          hxu.mono fun v hv ↦ ⟨hv.1, fun c' hc' ↦ Or.inl (hv.2 c' hc')⟩
        exact hxu'.trans (.of_adj hxu'.right_mem
          ⟨hw, fun c' hc' ↦ Or.inr (hdisj c' c w hc' hwc)⟩ huw)
      · push Not at hc
        refine ih hp.2 hy b ⟨x, hx, hxu.trans (.of_adj hxu.right_mem ⟨hw, fun c' hc' ↦ ?_⟩ huw)⟩
        by_contra hne
        exact hc c' hne hc'
  have hΓ : Γ.Connected := by
    refine ⟨fun b b' ↦ ?_⟩
    obtain ⟨x, hxW, hx⟩ := hmeet b
    obtain ⟨y, hyW, hy⟩ := hmeet b'
    obtain ⟨p, hp⟩ := joined_of_connected hW hxW hyW
    exact hreach p hp hy b ⟨x, hx, .refl ⟨hxW, fun c hc ↦ hdisj c b x hc hx⟩⟩
  obtain ⟨q, hq, hcase⟩ := exists_path_or_star r Γ hΓ
  refine ⟨q, hq, fun b ↦ ?_⟩
  by_cases hb : ∃ b' : Fin r, b.val + 1 = b'.val
  swap
  · refine ⟨∅, Set.empty_subset _, by rw [Set.empty_union]; exact hT (q b), by simp,
      fun b' hb' ↦ ?_⟩
    exact (hb ⟨b', hb'⟩).elim
  obtain ⟨b', hb'⟩ := hb
  have hbb' : b ≠ b' := fun h ↦ by simp [h] at hb'
  let Z : Set V := {v | v ∈ W ∪ ⋃ c, T c ∧ ∀ c, v ∈ T (q c) → c = b ∨ c = b'}
  have hTZ {z : Fin ((r + 1) ^ r + 1)} (hz : ∀ c, z ≠ q c) : T z ⊆ Z := fun v hv ↦
    ⟨Or.inr (Set.mem_iUnion.mpr ⟨z, hv⟩), fun c hc ↦ (hz c (hdisj z (q c) v hv hc)).elim⟩
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ T (q b), ∃ y ∈ T (q b'), JoinedInside H Z x y := by
    rcases hcase with hpath | ⟨z, hz⟩
    · obtain ⟨-, x, hx, y, hy, hxy⟩ := hpath b b' hb'
      exact ⟨x, hx, y, hy, hxy.mono fun v hv ↦ ⟨Or.inl hv.1, fun c hc ↦
        (hv.2 _ hc).imp (fun h ↦ hq h) fun h ↦ hq h⟩⟩
    · have hzq (c) : z ≠ q c := (hz c).ne
      have hU (c) (hc : c = b ∨ c = b') : U z (q c) ⊆ Z := fun v hv ↦ ⟨Or.inl hv.1, fun c' hc' ↦ by
        rcases hv.2 _ hc' with h | h
        · exact (hzq c' h.symm).elim
        · exact hq h ▸ hc⟩
      obtain ⟨-, x₁, hx₁, y₁, hy₁, h₁⟩ := hz b
      obtain ⟨-, x₂, hx₂, y₂, hy₂, h₂⟩ := hz b'
      exact ⟨y₁, hy₁, y₂, hy₂, ((h₁.mono (hU b (Or.inl rfl))).symm.trans
        ((joined_of_connected (hT z) hx₁ hx₂).mono (hTZ hzq))).trans (h₂.mono (hU b' (Or.inr rfl)))⟩
  have hxb' : x ∉ T (q b') := fun h ↦ hbb' (hq (hdisj _ _ x hx h))
  obtain ⟨u, v, hu, huv, hv⟩ := hxy.exists_entry hxb' hy
  refine ⟨{w | JoinedInside H (Z \ T (q b')) x w}, fun w hw ↦ hw.right_mem.1.1, ?_, ?_, ?_⟩
  · exact induce_union_connected (connected_joined hu.left_mem).preconnected
      (hT (q b)).preconnected ⟨x, .refl hu.left_mem, hx⟩
  · intro c w hw hwc
    refine (hw.right_mem.1.2 c hwc).resolve_right ?_
    rintro rfl
    exact hw.right_mem.2 hwc
  · intro b'' hb''
    obtain rfl : b' = b'' := Fin.ext (hb'.symm.trans hb'')
    exact ⟨u, hu, v, hv.2, huv⟩

/-! ### A grid from paths crossed in strips -/

/-- The graph `G` has the `r × r` grid as a minor. -/
private def HasGrid {V : Type} [Finite V] (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ B, FinGraph.IsBranchSetModel ⟨Fin r × Fin r, pathGraph r □ pathGraph r⟩ ⟨V, G⟩ B

/-- An interval of a path is connected. -/
private theorem connected_image_Ico {g : ℕ → V} {a a' : ℕ} (haa' : a < a')
    (hg : ∀ n, a ≤ n → n + 1 < a' → H.Adj (g n) (g (n + 1))) :
    (H.induce (g '' Set.Ico a a')).Connected := by
  refine connected_of_center (x := g a) ⟨a, ⟨le_rfl, haa'⟩, rfl⟩ ?_
  rintro _ ⟨n, ⟨han, hna'⟩, rfl⟩
  exact .symm (joined_of_chain han (fun k hk hk' ↦ ⟨k, ⟨hk, hk'.trans_lt hna'⟩, rfl⟩)
    fun k hk hk' ↦ hg k hk (by omega))

/-- Paths `g b` crossed by connected sets `W i`, in successive strips cut at the positions `ℓ b i`:
for `i < d`, the set `W i` meets every path, and only between the positions `ℓ b i` (included) and
`ℓ b (i + 1)` (excluded). -/
private structure Crossing (H : SimpleGraph V) (h d : ℕ) (g : Fin h → ℕ → V) (W : ℕ → Set V)
    (ℓ : Fin h → ℕ → ℕ) : Prop where
  adj : ∀ b n, n < ℓ b d → H.Adj (g b n) (g b (n + 1))
  inj : ∀ b b' n n', n ≤ ℓ b d → n' ≤ ℓ b' d → g b n = g b' n' → b = b' ∧ n = n'
  conn : ∀ i < d, (H.induce (W i)).Connected
  disj : ∀ i < d, ∀ j < d, i ≠ j → Disjoint (W i) (W j)
  meets : ∀ i < d, ∀ b, ∃ n, ℓ b i ≤ n ∧ n < ℓ b (i + 1) ∧ g b n ∈ W i
  strip : ∀ i < d, ∀ b n, n ≤ ℓ b d → g b n ∈ W i → ℓ b i ≤ n ∧ n < ℓ b (i + 1)

namespace Crossing

variable {h d : ℕ} {g : Fin h → ℕ → V} {W : ℕ → Set V} {ℓ : Fin h → ℕ → ℕ}

private theorem lt_succ (X : Crossing H h d g W ℓ) {i : ℕ} (hi : i < d) (b : Fin h) :
    ℓ b i < ℓ b (i + 1) := by
  obtain ⟨n, hn, hn', -⟩ := X.meets i hi b
  omega

private theorem mono (X : Crossing H h d g W ℓ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ d) (b : Fin h) :
    ℓ b i ≤ ℓ b j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (X.lt_succ (by omega) b).le

/-- The part of the path `g b` in the strip `i`. -/
private def seg (g : Fin h → ℕ → V) (ℓ : Fin h → ℕ → ℕ) (i : ℕ) (b : Fin h) : Set V :=
  g b '' Set.Ico (ℓ b i) (ℓ b (i + 1))

/-- A vertex of the path `g b` lying in the strip `i` has its position there. -/
private theorem mem_strip (X : Crossing H h d g W ℓ) {i : ℕ} (hi : i < d) {b : Fin h} {n : ℕ}
    (hn : n ≤ ℓ b d) (hv : g b n ∈ W i ∪ ⋃ c, seg g ℓ i c) : ℓ b i ≤ n ∧ n < ℓ b (i + 1) := by
  rcases hv with hv | hv
  · exact X.strip i hi b n hn hv
  · obtain ⟨c, m, hm, hmn⟩ := Set.mem_iUnion.mp hv
    have hmd : m ≤ ℓ c d := hm.2.le.trans (X.mono (by omega) le_rfl c)
    obtain ⟨rfl, rfl⟩ := X.inj c b m n hmd hn hmn
    exact hm

/-- Different strips are disjoint. -/
private theorem strip_unique (X : Crossing H h d g W ℓ) {i j : ℕ} (hi : i < d) (hj : j < d) {v : V}
    (hvi : v ∈ W i ∪ ⋃ c, seg g ℓ i c) (hvj : v ∈ W j ∪ ⋃ c, seg g ℓ j c) : i = j := by
  have key {b : Fin h} {n : ℕ} (hn : n ≤ ℓ b d) (hi' : ℓ b i ≤ n ∧ n < ℓ b (i + 1))
      (hj' : ℓ b j ≤ n ∧ n < ℓ b (j + 1)) : i = j := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := X.mono (i := i + 1) (j := j) hlt hj.le b
      omega
    · have := X.mono (i := j + 1) (j := i) hlt hi.le b
      omega
  have hseg {i : ℕ} (hi : i < d) (hv : v ∈ ⋃ c, seg g ℓ i c) : ∃ b n, n ≤ ℓ b d ∧ v = g b n := by
    obtain ⟨c, m, hm, rfl⟩ := Set.mem_iUnion.mp hv
    exact ⟨c, m, hm.2.le.trans (X.mono (by omega) le_rfl c), rfl⟩
  by_cases hv : v ∈ ⋃ c, seg g ℓ i c
  · obtain ⟨b, n, hn, rfl⟩ := hseg hi hv
    exact key hn (X.mem_strip hi hn hvi) (X.mem_strip hj hn hvj)
  by_cases hv' : v ∈ ⋃ c, seg g ℓ j c
  · obtain ⟨b, n, hn, rfl⟩ := hseg hj hv'
    exact key hn (X.mem_strip hi hn hvi) (X.mem_strip hj hn hvj)
  by_contra hne
  exact Set.disjoint_left.mp (X.disj i hi j hj hne) (hvi.resolve_right hv) (hvj.resolve_right hv')

end Crossing

/-- **A grid from crossing strips.** Enough paths crossed in enough strips contain the `r × r` grid
as a minor. -/
private theorem hasGrid_of_crossing (r : ℕ) : ∃ h d : ℕ, ∀ {V : Type} [Finite V]
    (H : SimpleGraph V) (g : Fin h → ℕ → V) (W : ℕ → Set V) (ℓ : Fin h → ℕ → ℕ),
      Crossing H h d g W ℓ → HasGrid H r := by
  classical
  refine ⟨(r + 1) ^ r + 1, ((r + 1) ^ r + 1) ^ r * (r * r) + 1, fun {V} _ H g W ℓ X ↦ ?_⟩
  set d := ((r + 1) ^ r + 1) ^ r * (r * r) + 1 with hd
  have hlinks (i : Fin d) := exists_links (H := H) (r := r) (X.conn i i.isLt)
    (T := Crossing.seg g ℓ i)
    (fun b ↦ connected_image_Ico (X.lt_succ i.isLt b) fun n _ hn ↦
      X.adj b n (by have := X.mono (i := i + 1) i.isLt le_rfl b; omega))
    (fun b b' v ⟨n, hn, hv⟩ ⟨n', hn', hv'⟩ ↦
      (X.inj b b' n n' (hn.2.le.trans (X.mono i.isLt le_rfl b))
        (hn'.2.le.trans (X.mono i.isLt le_rfl b')) (hv.trans hv'.symm)).1)
    (fun b ↦ by
      obtain ⟨n, hn, hn', hW⟩ := X.meets i i.isLt b
      exact ⟨g b n, hW, n, ⟨hn, hn'⟩, rfl⟩)
  choose q hq L hLsub hLconn hLavoid hLadj using hlinks
  -- Many strips have the same list of paths.
  obtain ⟨p, hp⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := q) (n := r * r) (by
    simp [hd])
  let τ := (Finset.univ.filter fun i ↦ q i = p).orderEmbOfCardLe hp
  have hτ (j) : q (τ j) = p := (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ hp j)).2
  have hpinj : Function.Injective p := hτ 0 ▸ hq (τ 0)
  have hτd (j) : (τ j).val ≤ d := (τ j).isLt.le
  -- Column `a` of the grid uses the selected strips number `r * a, …, r * a + r - 1`.
  let lo (a : Fin r) : Fin (r * r + 1) :=
    ⟨r * a, Nat.lt_succ_of_le (Nat.mul_le_mul_left r a.isLt.le)⟩
  let up (a : Fin r) : Fin (r * r + 1) :=
    ⟨r * (a + 1), Nat.lt_succ_of_le (Nat.mul_le_mul_left r a.isLt)⟩
  let idx (a b : Fin r) : Fin (r * r + 1) := (finProdFinEquiv (a, b)).castSucc
  have hlo (a b) : (τ (lo a)).val ≤ (τ (idx a b)).val :=
    τ.monotone (show lo a ≤ idx a b from Nat.le_add_left _ _)
  have hup (a b) : (τ (idx a b)).val < (τ (up a)).val := by
    refine τ.strictMono (show b.val + r * a.val < r * (a.val + 1) from ?_)
    rw [mul_add_one, add_comm]
    exact Nat.add_lt_add_left b.isLt _
  let J (x : Fin r × Fin r) : Set V :=
    g (p x.2) '' Set.Ico (ℓ (p x.2) (τ (lo x.1))) (ℓ (p x.2) (τ (up x.1)))
  let K (x : Fin r × Fin r) : Set V := L (τ (idx x.1 x.2)) x.2
  have hsegJ (a b b') : Crossing.seg g ℓ (τ (idx a b)) (p b') ⊆ J (a, b') := by
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨n, ⟨(X.mono (hlo a b) (hτd _) _).trans hn.1,
      hn.2.trans_le (X.mono (hup a b) (hτd _) _)⟩, rfl⟩
  have hℓ (a b) : ℓ (p b) (τ (lo a)) < ℓ (p b) (τ (up a)) :=
    (X.lt_succ (τ (lo a)).isLt _).trans_le (X.mono ((hlo a a).trans_lt (hup a a)) (hτd _) _)
  have hJJ (x y v) (hx : v ∈ J x) (hy : v ∈ J y) : x = y := by
    obtain ⟨n, hn, rfl⟩ := hx
    obtain ⟨m, hm, hmn⟩ := hy
    obtain ⟨hb, rfl⟩ := X.inj _ _ _ _ (hm.2.le.trans (X.mono (hτd _) le_rfl _))
      (hn.2.le.trans (X.mono (hτd _) le_rfl _)) hmn
    have hb := hpinj hb
    refine Prod.ext (Fin.ext ?_) hb.symm
    have hlt {a a' : Fin r} (h : a.val < a'.val) (b : Fin r) :
        ℓ (p b) (τ (up a)) ≤ ℓ (p b) (τ (lo a')) :=
      X.mono (τ.monotone (show up a ≤ lo a' from Nat.mul_le_mul_left r h)) (hτd _) _
    rw [hb] at hm
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hlt h x.2
      exact absurd (hn.2.trans_le (this.trans hm.1)) (lt_irrefl _)
    · have := hlt h x.2
      exact absurd (hm.2.trans_le (this.trans hn.1)) (lt_irrefl _)
  have hKJ (x y v) (hx : v ∈ K x) (hy : v ∈ J y) : v ∈ J x := by
    obtain ⟨n, hn, rfl⟩ := hy
    have hpos := X.mem_strip (τ (idx x.1 x.2)).isLt
      (hn.2.le.trans (X.mono (hτd _) le_rfl _)) (hLsub _ _ hx)
    have hseg : g (p y.2) n ∈ Crossing.seg g ℓ (τ (idx x.1 x.2)) (p y.2) := ⟨n, hpos, rfl⟩
    have := hLavoid (τ (idx x.1 x.2)) x.2 y.2 _ hx (by rwa [hτ])
    exact hsegJ x.1 x.2 x.2 (this ▸ hseg)
  have hKK (x y v) (hx : v ∈ K x) (hy : v ∈ K y) : x = y :=
    finProdFinEquiv.injective (Fin.castSucc_injective _ (τ.injective (Fin.ext
      (X.strip_unique (τ _).isLt (τ _).isLt (hLsub _ _ hx) (hLsub _ _ hy)))))
  have hadj₁ (a a' b : Fin r) (h : a.val + 1 = a'.val) :
      ∃ u ∈ J (a, b) ∪ K (a, b), ∃ v ∈ J (a', b) ∪ K (a', b), H.Adj u v := by
    have hup' : up a = lo a' := Fin.ext (congrArg (r * ·) h)
    have h₁ := hℓ a b
    have h₂ := hℓ a' b
    have h₃ := X.mono (hτd (up a)) le_rfl (p b)
    refine ⟨g (p b) (ℓ (p b) (τ (up a)) - 1),
      Or.inl ⟨_, ⟨Nat.le_sub_one_of_lt h₁, Nat.sub_lt (Nat.zero_lt_of_lt h₁) one_pos⟩, rfl⟩,
      g (p b) (ℓ (p b) (τ (up a)) - 1 + 1), Or.inl ⟨_, ⟨?_, ?_⟩, rfl⟩, X.adj _ _ (by omega)⟩
    · change ℓ (p b) (τ (lo a')) ≤ _
      rw [← hup']
      omega
    · change _ < ℓ (p b) (τ (up a'))
      rwa [Nat.sub_add_cancel (Nat.zero_lt_of_lt h₁), hup']
  have hadj₂ (a b b' : Fin r) (h : b.val + 1 = b'.val) :
      ∃ u ∈ J (a, b) ∪ K (a, b), ∃ v ∈ J (a, b') ∪ K (a, b'), H.Adj u v := by
    obtain ⟨u, hu, v, hv, huv⟩ := hLadj (τ (idx a b)) b b' h
    rw [hτ] at hv
    exact ⟨u, Or.inr hu, v, Or.inl (hsegJ a b b' hv), huv⟩
  refine ⟨fun x ↦ J x ∪ K x, fun x ↦ ?_, fun x y hxy ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have hK := hLconn (τ (idx x.1 x.2)) x.2
    rw [hτ] at hK
    have hJ : (H.induce (J x)).Connected := connected_image_Ico (hℓ _ _) fun n _ hn ↦
      X.adj _ n (by have := X.mono (hτd (up x.1)) le_rfl (p x.2); omega)
    have hseg := X.lt_succ (τ (idx x.1 x.2)).isLt (p x.2)
    have hmem : g (p x.2) (ℓ (p x.2) (τ (idx x.1 x.2))) ∈
        Crossing.seg g ℓ (τ (idx x.1 x.2)) (p x.2) := ⟨_, ⟨le_rfl, hseg⟩, rfl⟩
    have hunion := induce_union_connected hJ.preconnected hK.preconnected
      ⟨_, hsegJ x.1 x.2 x.2 hmem, Or.inr hmem⟩
    have heq : J x ∪ (L (τ (idx x.1 x.2)) x.2 ∪ Crossing.seg g ℓ (τ (idx x.1 x.2)) (p x.2)) =
        J x ∪ K x := by
      rw [← Set.union_assoc]
      exact Set.union_eq_self_of_subset_right
        ((hsegJ x.1 x.2 x.2).trans Set.subset_union_left)
    rwa [heq] at hunion
  · refine Set.disjoint_left.mpr ?_
    rintro v (hx | hx) (hy | hy)
    · exact hxy (hJJ x y v hx hy)
    · exact hxy (hJJ x y v hx (hKJ y x v hy hx))
    · exact hxy (hJJ x y v (hKJ x y v hx hy) hy)
    · exact hxy (hKK x y v hx hy)
  · obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    have hsymm {x y : Fin r × Fin r}
        (h : ∃ u ∈ J x ∪ K x, ∃ v ∈ J y ∪ K y, H.Adj u v) :
        ∃ u ∈ J y ∪ K y, ∃ v ∈ J x ∪ K x, H.Adj u v := by
      obtain ⟨u, hu, v, hv, huv⟩ := h
      exact ⟨v, hv, u, hu, huv.symm⟩
    rcases boxProd_adj.mp hxy with ⟨h, hb⟩ | ⟨h, hb⟩
    · obtain rfl : b = b' := hb
      rcases pathGraph_adj.mp h with h | h
      · exact hadj₁ a a' b h
      · exact hsymm (hadj₁ a' a b h)
    · obtain rfl : a = a' := hb
      rcases pathGraph_adj.mp h with h | h
      · exact hadj₂ a b b' h
      · exact hsymm (hadj₂ a b' b h)

/-! ### Crossings from a linkage with few edges outside a family of sets -/

section Cut

variable {ι : Type*} {W : ι → Set V} {A B : Finset V} {q : ℕ} {L : MfmLinkage H A B q}

/-- Some set of the family `W` contains both ends of `e`. -/
private def IsFree (W : ι → Set V) (e : Sym2 V) : Prop := ∃ a, ∀ v ∈ e, v ∈ W a

/-- The edges of a linkage that lie in no set of the family `W`. -/
private def costSet (W : ι → Set V) (L : MfmLinkage H A B q) : Set (Sym2 V) :=
  {e | (∃ i, e ∈ (L.walk i).edges) ∧ ¬IsFree W e}

/-- The edges inside the sets of the family `W` and those of the linkage, except `e`. -/
private def cutGraph (W : ι → Set V) (L : MfmLinkage H A B q) (e : Sym2 V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ s(u, v) ≠ e ∧ (IsFree W s(u, v) ∨ ∃ i, s(u, v) ∈ (L.walk i).edges)
  symm := ⟨fun u v h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ H.irrefl h.1⟩

/-- If a linkage of size `q` uses as few edges outside the sets `W a` as possible and `e` is one of
these edges, then fewer than `q` vertices separate `A` from `B` in `cutGraph W L e`. -/
private theorem exists_cut [Finite V]
    (hL : ∀ L' : MfmLinkage H A B q, (costSet W L).ncard ≤ (costSet W L').ncard) {e : Sym2 V}
    (he : e ∈ costSet W L) :
    ∃ S : Finset V, S.card < q ∧ MfmIsABSeparator (cutGraph W L e) A B S := by
  classical
  let := Fintype.ofFinite V
  by_contra! hcon
  obtain ⟨L'⟩ := mfm_exists_linkage (G := cutGraph W L e) (A := A) (B := B) (n := q)
    fun S hS ↦ not_lt.mp fun h ↦ hcon S h hS
  have hle : cutGraph W L e ≤ H := fun _ _ h ↦ h.1
  refine (hL (mfm_linkage_mono hle L')).not_gt (Set.ncard_lt_ncard ?_)
  have key {f : Sym2 V} (hf : f ∈ costSet W (mfm_linkage_mono hle L')) :
      f ≠ e ∧ f ∈ costSet W L := by
    obtain ⟨⟨i, hi⟩, hf⟩ := hf
    have hi : f ∈ (L'.walk i).edges := by simpa [mfm_linkage_mono] using hi
    have hadj := (L'.walk i).edges_subset_edgeSet hi
    induction f with | _ u v
    exact ⟨hadj.2.1, hadj.2.2.resolve_left hf, hf⟩
  exact ⟨fun f hf ↦ (key hf).2, fun h ↦ (key (h he)).1 rfl⟩

/-- If fewer than `q` vertices meet all but one of the `q` paths of a linkage, then they meet each
of these paths exactly once and avoid the remaining one. -/
private theorem unique_of_card_lt {S : Finset V} (hS : S.card < q) {a₀ : Fin q}
    (hit : ∀ j ≠ a₀, ∃ v ∈ (L.walk j).support, v ∈ S) :
    (∀ s ∈ S, s ∉ (L.walk a₀).support) ∧
      ∀ j ≠ a₀, ∀ s ∈ S, ∀ s' ∈ S, s ∈ (L.walk j).support → s' ∈ (L.walk j).support → s = s' := by
  classical
  choose φ hφ hφS using fun j : {j : Fin q // j ≠ a₀} ↦ hit j j.property
  have huniq {i j : Fin q} {v : V} (hi : v ∈ (L.walk i).support) (hj : v ∈ (L.walk j).support) :
      i = j := by
    by_contra hij
    exact L.disjoint hij v hi hj
  have hinj : Function.Injective φ := fun i j hij ↦
    Subtype.ext (huniq (hφ i) (hij ▸ hφ j))
  have himage : Finset.univ.image φ = S := by
    refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      exact hφS j
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_subtype_eq]
      omega
  have hsurj {s : V} (hs : s ∈ S) : ∃ j, φ j = s := by
    rw [← himage] at hs
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hs
    exact ⟨j, hj⟩
  refine ⟨fun s hs hs₀ ↦ ?_, fun j hj s hs s' hs' hsj hsj' ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := hsurj hs
    exact j.property (huniq (hφ j) hs₀)
  · obtain ⟨i, rfl⟩ := hsurj hs
    obtain ⟨i', rfl⟩ := hsurj hs'
    have h := (huniq (hφ i) hsj).trans (huniq (hφ i') hsj').symm
    rw [Subtype.ext h]

/-- Between vertices of two disjoint sets of the family, a path has an edge outside the family. -/
private theorem exists_not_isFree (hdisj : Pairwise fun a b ↦ Disjoint (W a) (W b)) {g : ℕ → V}
    {m m' : ℕ} (hm : m < m') {a a' : ι} (haa' : a ≠ a') (ha : g m ∈ W a) (ha' : g m' ∈ W a') :
    ∃ k, m ≤ k ∧ k < m' ∧ ¬IsFree W s(g k, g (k + 1)) := by
  by_contra! hcon
  have hall (k) (hk : m ≤ k) : k ≤ m' → g k ∈ W a := by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ ↦ ha
    | succ k hk ih =>
      intro hk'
      obtain ⟨b, hb⟩ := hcon k hk hk'
      obtain rfl : b = a := by
        by_contra hba
        exact Set.disjoint_left.mp (hdisj hba) (hb _ (Sym2.mem_mk_left _ _)) (ih (by omega))
      exact hb _ (Sym2.mem_mk_right _ _)
  exact Set.disjoint_left.mp (hdisj haa') (hall m' hm.le le_rfl) ha'

end Cut

/-- **Strips from a minimal linkage.** Let `W` be a family of disjoint connected sets and `L` a
linkage of size `q` that uses as few edges outside these sets as possible. If enough sets of the
family meet the same `h + 1` paths of `L`, then `h` of these paths are crossed in `d` strips by sets
of the family. -/
private theorem exists_crossing_of_minimal [Finite V] {N : ℕ} {W : Fin N → Set V}
    (hconn : ∀ a, (H.induce (W a)).Connected) (hdisj : Pairwise fun a b ↦ Disjoint (W a) (W b))
    {A B : Finset V} {q : ℕ} (L : MfmLinkage H A B q)
    (hL : ∀ L' : MfmLinkage H A B q, (costSet W L).ncard ≤ (costSet W L').ncard)
    {h d : ℕ} (a₀ : Fin q) (hor : Fin h → Fin q) (hinj : Function.Injective hor)
    (ha₀ : ∀ b, hor b ≠ a₀) (F : Finset (Fin N)) (hF : ((d + 1) * q + 1) * d + 2 ≤ F.card)
    (hguide : ∀ a ∈ F, ∃ v ∈ (L.walk a₀).support, v ∈ W a)
    (hhor : ∀ a ∈ F, ∀ b, ∃ v ∈ (L.walk (hor b)).support, v ∈ W a) :
    ∃ (g : Fin h → ℕ → V) (W' : ℕ → Set V) (ℓ : Fin h → ℕ → ℕ), Crossing H h d g W' ℓ := by
  classical
  set M := (d + 1) * q + 1 with hM
  let g₀ := (L.walk a₀).getVert
  -- Order the sets by a position where the guide path meets them.
  have hpos (a) (ha : a ∈ F) : ∃ n, n ≤ (L.walk a₀).length ∧ g₀ n ∈ W a := by
    obtain ⟨v, hv, hva⟩ := hguide a ha
    obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    exact ⟨n, hn, hva⟩
  choose! pos hposle hposW using hpos
  have hWuniq {a b : Fin N} {v : V} (ha : v ∈ W a) (hb : v ∈ W b) : a = b := by
    by_contra hab
    exact Set.disjoint_left.mp (hdisj hab) ha hb
  have hposinj : Set.InjOn pos F := fun a ha b hb hab ↦
    hWuniq (hposW a ha) (hab ▸ hposW b hb)
  have hcard : M * d + 2 ≤ (F.image pos).card := by rwa [Finset.card_image_of_injOn hposinj]
  let f := (F.image pos).orderEmbOfCardLe hcard
  have hα (j) : ∃ a ∈ F, pos a = f j :=
    Finset.mem_image.mp (Finset.orderEmbOfCardLe_mem _ hcard j)
  choose α hαF hαpos using hα
  have hαinj : Function.Injective α := fun i j hij ↦
    f.injective ((hαpos i).symm.trans ((congrArg pos hij).trans (hαpos j)))
  have hM' {i : ℕ} (hi : i ≤ d) : M * i ≤ M * d := Nat.mul_le_mul_left M hi
  -- Cut the guide path at `d + 1` edges, with `M` sets of the family between consecutive cuts.
  have hcut (i : ℕ) (hi : i ≤ d) : ∃ c, f ⟨M * i, by have := hM' hi; omega⟩ ≤ c ∧
      c < f ⟨M * i + 1, by have := hM' hi; omega⟩ ∧ ¬IsFree W s(g₀ c, g₀ (c + 1)) := by
    refine exists_not_isFree hdisj (f.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self _)))
      (a := α ⟨M * i, by have := hM' hi; omega⟩) (a' := α ⟨M * i + 1, by have := hM' hi; omega⟩)
      (hαinj.ne (by simp)) ?_ ?_
    · rw [← hαpos]
      exact hposW _ (hαF _)
    · rw [← hαpos]
      exact hposW _ (hαF _)
  choose! c hc hc' hcfree using hcut
  have hfle (j) : f j ≤ (L.walk a₀).length := hαpos j ▸ hposle _ (hαF j)
  have hclt {i : ℕ} (hi : i ≤ d) : c i < (L.walk a₀).length := (hc' i hi).trans_le (hfle _)
  let e (i : ℕ) : Sym2 V := s(g₀ (c i), g₀ (c i + 1))
  have hsep (i : ℕ) (hi : i ≤ d) := exists_cut hL (e := e i)
    ⟨⟨a₀, (Walk.mk_mem_edges_iff_exists _).mpr ⟨c i, hclt hi, rfl⟩⟩, hcfree i hi⟩
  choose! S hScard hSsep using hsep
  have hedge {i : ℕ} {j : Fin q} (hj : j ≠ a₀) {k : ℕ} (hk : k < (L.walk j).length) :
      (cutGraph W L (e i)).Adj ((L.walk j).getVert k) ((L.walk j).getVert (k + 1)) := by
    refine ⟨(L.walk j).adj_getVert_succ hk, fun h ↦ ?_,
      Or.inr ⟨j, (Walk.mk_mem_edges_iff_exists _).mpr ⟨k, hk, rfl⟩⟩⟩
    have hmem : g₀ (c i) ∈ s((L.walk j).getVert k, (L.walk j).getVert (k + 1)) :=
      h ▸ Sym2.mem_mk_left _ _
    refine L.disjoint hj (g₀ (c i)) ?_ (Walk.getVert_mem_support _ _)
    rcases Sym2.mem_iff.mp hmem with h | h <;> rw [h] <;> exact Walk.getVert_mem_support _ _
  have hedge₀ {i : ℕ} (hi : i ≤ d) {k : ℕ} (hk : k < (L.walk a₀).length) (hkc : k ≠ c i) :
      (cutGraph W L (e i)).Adj (g₀ k) (g₀ (k + 1)) := by
    refine ⟨(L.walk a₀).adj_getVert_succ hk, fun h ↦ ?_,
      Or.inr ⟨a₀, (Walk.mk_mem_edges_iff_exists _).mpr ⟨k, hk, rfl⟩⟩⟩
    have hinj₀ := (L.isPath a₀).getVert_injOn
    have hci := hclt hi
    rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, h'⟩
    · exact hkc (hinj₀ hk.le hci.le h)
    · have h := hinj₀ hk.le (show c i + 1 ≤ _ from hci) h
      have h' := hinj₀ (show k + 1 ≤ _ from hk) hci.le h'
      omega
  have hSpath {i : ℕ} (hi : i ≤ d) {j j' : Fin q} : ¬JoinedInside (cutGraph W L (e i)) {v | v ∉ S i}
      ((L.walk j).getVert 0) ((L.walk j').getVert (L.walk j').length) := by
    rw [Walk.getVert_zero, Walk.getVert_length]
    rintro ⟨p, hp⟩
    obtain ⟨v, hv, hvS⟩ := hSsep i hi _ _ (L.src_mem j) (L.tgt_mem j') p
    exact hp v hv hvS
  have hit {i : ℕ} (hi : i ≤ d) (j) (hj : j ≠ a₀) : ∃ v ∈ (L.walk j).support, v ∈ S i := by
    by_contra! hcon
    exact hSpath hi (joined_of_chain (Nat.zero_le _)
      (fun k _ _ ↦ hcon _ (Walk.getVert_mem_support _ k)) fun k _ hk ↦ hedge hj hk)
  -- Between consecutive cuts some set avoids all the separators.
  let T := (Finset.range (d + 1)).biUnion S
  have hT : T.card < M := by
    calc
      T.card ≤ ∑ i ∈ Finset.range (d + 1), (S i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (d + 1), q := Finset.sum_le_sum fun i hi ↦
        (hScard i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).le
      _ = (d + 1) * q := by simp
      _ < M := Nat.lt_succ_self _
  have hgood (i : ℕ) (hi : i < d) : ∃ k : Fin (M * d + 2), M * i + 1 ≤ k.val ∧
      k.val ≤ M * (i + 1) ∧ ∀ v ∈ W (α k), v ∉ T := by
    by_contra! hcon
    have hi' : M * i + M ≤ M * d := hM' (i := i + 1) hi
    choose t htW htT using fun j : Fin M ↦ hcon ⟨M * i + 1 + j, by omega⟩ (Nat.le_add_right _ _)
      (by rw [mul_add, mul_one]; have := j.isLt; change M * i + 1 + j.val ≤ _; omega)
    have hinjT : Function.Injective fun j ↦ (⟨t j, htT j⟩ : T) := by
      intro j j' hjj'
      have hjj' : t j = t j' := congrArg Subtype.val hjj'
      have := congrArg Fin.val (hαinj (hWuniq (htW j) (hjj' ▸ htW j')))
      exact Fin.ext (Nat.add_left_cancel this)
    have := Fintype.card_le_of_injective _ hinjT
    rw [Fintype.card_fin, Fintype.card_coe] at this
    omega
  choose! κ hκ hκ' hκT using hgood
  have hκc {i : ℕ} (hi : i < d) : c i < f (κ i) ∧ f (κ i) ≤ c (i + 1) :=
    ⟨(hc' i hi.le).trans_le (f.monotone (Fin.le_def.mpr (hκ i hi))),
      (f.monotone (Fin.le_def.mpr (hκ' i hi))).trans (hc (i + 1) hi)⟩
  have hκW (i : ℕ) : g₀ (f (κ i)) ∈ W (α (κ i)) := hαpos (κ i) ▸ hposW _ (hαF _)
  have hκS {i i' : ℕ} (hi : i < d) (hi' : i' ≤ d) (v) (hv : v ∈ W (α (κ i))) : v ∉ S i' := fun h ↦
    hκT i hi v hv (Finset.mem_biUnion.mpr ⟨i', Finset.mem_range.mpr (Nat.lt_succ_of_le hi'), h⟩)
  have hinside {i' : ℕ} (hi' : i' ≤ d) {a : Fin N} {x y : V} (hx : x ∈ W a) (hy : y ∈ W a) :
      JoinedInside (cutGraph W L (e i')) (W a) x y := by
    refine (joined_of_connected (hconn a) hx hy).mono_adj fun u hu v hv huv ↦ ?_
    have hfree : IsFree W s(u, v) := ⟨a, fun w hw ↦ by
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
    refine ⟨huv, fun h ↦ hcfree i' hi' ?_, Or.inl hfree⟩
    rwa [h] at hfree
  have hℓ (b : Fin h) (i : ℕ) (hi : i ≤ d) : ∃ n, n ≤ (L.walk (hor b)).length ∧
      (L.walk (hor b)).getVert n ∈ S i := by
    obtain ⟨v, hv, hvS⟩ := hit hi (hor b) (ha₀ b)
    obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    exact ⟨n, hn, hvS⟩
  choose! ℓ hℓle hℓS using hℓ
  have hℓuniq {b : Fin h} {i n : ℕ} (hi : i ≤ d) (hn : n ≤ (L.walk (hor b)).length)
      (hnS : (L.walk (hor b)).getVert n ∈ S i) : n = ℓ b i :=
    (L.isPath (hor b)).getVert_injOn hn (hℓle b i hi) ((unique_of_card_lt (hScard i hi)
      (hit hi)).2 (hor b) (ha₀ b) _ hnS _ (hℓS b i hi) (Walk.getVert_mem_support _ _)
        (Walk.getVert_mem_support _ _))
  have hguideS {i k : ℕ} (hi : i ≤ d) : g₀ k ∉ S i := fun h ↦
    (unique_of_card_lt (hScard i hi) (hit hi)).1 _ h (Walk.getVert_mem_support _ _)
  -- The set between the cuts `i` and `i + 1` meets each path between the same two cuts.
  have hstrip {i : ℕ} (hi : i < d) (b : Fin h) {n : ℕ} (hn : n ≤ (L.walk (hor b)).length)
      (hnW : (L.walk (hor b)).getVert n ∈ W (α (κ i))) : ℓ b i ≤ n ∧ n < ℓ b (i + 1) := by
    constructor
    · by_contra! hlt
      have h₁ : JoinedInside (cutGraph W L (e i)) {v | v ∉ S i} ((L.walk (hor b)).getVert 0)
          ((L.walk (hor b)).getVert n) :=
        joined_of_chain (Nat.zero_le n)
          (fun k _ hk hkS ↦ by have := hℓuniq hi.le (hk.trans hn) hkS; omega)
          fun k _ hk ↦ hedge (ha₀ b) (hk.trans_le hn)
      have h₂ : JoinedInside (cutGraph W L (e i)) {v | v ∉ S i} _ _ :=
        (hinside hi.le hnW (hκW i)).mono (hκS hi hi.le)
      have h₃ : JoinedInside (cutGraph W L (e i)) {v | v ∉ S i} (g₀ (f (κ i)))
          (g₀ (L.walk a₀).length) :=
        joined_of_chain (hfle _) (fun k _ _ ↦ hguideS hi.le)
          fun k hk hk' ↦ hedge₀ hi.le hk' (by have := (hκc hi).1; omega)
      exact hSpath hi.le ((h₁.trans h₂).trans h₃)
    · by_contra! hge
      have hi' : i + 1 ≤ d := hi
      have h₁ : JoinedInside (cutGraph W L (e (i + 1))) {v | v ∉ S (i + 1)} (g₀ 0)
          (g₀ (f (κ i))) :=
        joined_of_chain (Nat.zero_le _) (fun k _ _ ↦ hguideS hi')
          fun k _ hk ↦ hedge₀ hi' (hk.trans_le (hfle _)) (by have := (hκc hi).2; omega)
      have h₂ : JoinedInside (cutGraph W L (e (i + 1))) {v | v ∉ S (i + 1)} _ _ :=
        (hinside hi' (hκW i) hnW).mono (hκS hi hi')
      have h₃ : JoinedInside (cutGraph W L (e (i + 1))) {v | v ∉ S (i + 1)}
          ((L.walk (hor b)).getVert n) ((L.walk (hor b)).getVert (L.walk (hor b)).length) :=
        joined_of_chain hn (fun k hk hk' hkS ↦ by
            have := hℓuniq hi' hk' hkS
            obtain rfl : k = n := by omega
            exact hκS hi hi' _ hnW hkS)
          fun k _ hk ↦ hedge (ha₀ b) hk
      exact hSpath hi' ((h₁.trans h₂).trans h₃)
  refine ⟨fun b ↦ (L.walk (hor b)).getVert, fun i ↦ W (α (κ i)), ℓ, ?_, ?_, fun i _ ↦ hconn _,
    ?_, ?_, ?_⟩
  · exact fun b n hn ↦ (L.walk (hor b)).adj_getVert_succ (hn.trans_le (hℓle b d le_rfl))
  · intro b b' n n' hn hn' hnn'
    obtain rfl : b = b' := by
      by_contra hbb'
      exact L.disjoint (hinj.ne hbb') _ (Walk.getVert_mem_support _ n)
        (hnn' ▸ Walk.getVert_mem_support _ n')
    exact ⟨rfl, (L.isPath _).getVert_injOn (hn.trans (hℓle b d le_rfl))
      (hn'.trans (hℓle b d le_rfl)) hnn'⟩
  · intro i hi j hj hij
    refine hdisj (hαinj.ne fun h ↦ hij ?_)
    have h₁ := hκ i hi
    have h₂ := hκ' i hi
    have h₃ := hκ j hj
    have h₄ := hκ' j hj
    rw [h] at h₁ h₂
    have h₅ : i < j + 1 := Nat.lt_of_mul_lt_mul_left (a := M) (by omega)
    have h₆ : j < i + 1 := Nat.lt_of_mul_lt_mul_left (a := M) (by omega)
    omega
  · intro i hi b
    obtain ⟨v, hv, hvW⟩ := hhor (α (κ i)) (hαF _) b
    obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    obtain ⟨h₁, h₂⟩ := hstrip hi b hn hvW
    exact ⟨n, h₁, h₂, hvW⟩
  · exact fun i hi b n hn hnW ↦ hstrip hi b (hn.trans (hℓle b d le_rfl)) hnW

/-! ### Disjoint connections between many pairs of sets -/

private theorem connected_mono {X : Set V} (h : (G.induce X).Connected) (hGH : G ≤ H) :
    (H.induce X).Connected :=
  h.mono fun _ _ hxy ↦ hGH hxy

private theorem HasGrid.mono {V : Type} [Finite V] {G H : SimpleGraph V} {r : ℕ}
    (h : HasGrid G r) (hGH : G ≤ H) : HasGrid H r := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun p ↦ connected_mono (hB.connected p) hGH, hB.disjoint, fun {p q} hpq ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hB.edge hpq
  exact ⟨x, hx, y, hy, hGH hxy⟩

/-- The graph `H` without the edges at the vertices of `X`. -/
private def avoid (H : SimpleGraph V) (X : Set V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ u ∉ X ∧ v ∉ X
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ H.irrefl h.1⟩

/-- Paths of a linkage that avoid `X` form a linkage in the graph without `X`. -/
private theorem exists_linkage_avoid {A B A' B' : Finset V} {q n : ℕ} (L : MfmLinkage H A B q)
    (X : Set V) (f : Fin n ↪ Fin q) (hf : ∀ i, ∀ v ∈ (L.walk (f i)).support, v ∉ X)
    (hA : ∀ v ∈ A, v ∉ X → v ∈ A') (hB : ∀ v ∈ B, v ∉ X → v ∈ B') :
    Nonempty (MfmLinkage (avoid H X) A' B' n) := by
  have hedge (i) (e) (he : e ∈ (L.walk (f i)).edges) : e ∈ (avoid H X).edgeSet := by
    induction e with | _ u v
    exact ⟨Walk.adj_of_mem_edges _ he, hf i u (Walk.fst_mem_support_of_mem_edges _ he),
      hf i v (Walk.snd_mem_support_of_mem_edges _ he)⟩
  refine ⟨⟨L.src ∘ f, L.tgt ∘ f, fun i ↦ (L.walk (f i)).transfer _ (hedge i),
    fun i ↦ hA _ (L.src_mem _) (hf i _ (Walk.start_mem_support _)),
    fun i ↦ hB _ (L.tgt_mem _) (hf i _ (Walk.end_mem_support _)),
    fun i ↦ (L.isPath _).transfer _, fun i j hij v hv hv' ↦ ?_⟩⟩
  rw [Walk.support_transfer] at hv hv'
  exact L.disjoint (f.injective.ne hij) v hv hv'

/-- **Disjoint connections.** In a finite graph without an `r × r` grid minor, if each of the `E`
pairs `A j`, `B j` has a large enough linkage, then there are pairwise disjoint connected sets
`P j`, each meeting `A j` and `B j`. -/
private theorem exists_disjoint_connectors (r E : ℕ) : ∃ N : ℕ, ∀ {V : Type} [Finite V]
    (H : SimpleGraph V), ¬HasGrid H r → ∀ A B : Fin E → Finset V,
      (∀ j, Nonempty (MfmLinkage H (A j) (B j) N)) →
        ∃ P : Fin E → Set V, (∀ j, (H.induce (P j)).Connected ∧ (∃ v ∈ P j, v ∈ A j) ∧
          ∃ v ∈ P j, v ∈ B j) ∧ Pairwise fun i j ↦ Disjoint (P i) (P j) := by
  classical
  induction E with
  | zero => exact ⟨0, fun _ _ _ _ _ ↦ ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩⟩
  | succ E ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨h, d, hgrid⟩ := hasGrid_of_crossing r
    set q := n + h + 1 with hq
    set m := ((d + 1) * q + 1) * d + 1 with hm
    refine ⟨q + E * 2 ^ q * m, fun {V} _ H hH A B hL ↦ ?_⟩
    set N := q + E * 2 ^ q * m with hN
    obtain ⟨L₀⟩ := hL (Fin.last E)
    let W (a : Fin N) : Set V := {v | v ∈ (L₀.walk a).support}
    have hconn (a) : (H.induce (W a)).Connected := (L₀.walk a).connected_induce_support
    have hdisj : Pairwise fun a b ↦ Disjoint (W a) (W b) := fun a b hab ↦
      Set.disjoint_left.mpr (L₀.disjoint hab)
    have hmin (j : Fin E) : ∃ L : MfmLinkage H (A j.castSucc) (B j.castSucc) q,
        ∀ L' : MfmLinkage H (A j.castSucc) (B j.castSucc) q,
          (costSet W L).ncard ≤ (costSet W L').ncard := by
      obtain ⟨L⟩ := hL j.castSucc
      let f : Fin q → Fin N := Fin.castLE (Nat.le_add_right _ _)
      have : Nonempty (MfmLinkage H (A j.castSucc) (B j.castSucc) q) :=
        ⟨⟨L.src ∘ f, L.tgt ∘ f, fun i ↦ L.walk (f i), fun _ ↦ L.src_mem _, fun _ ↦ L.tgt_mem _,
          fun _ ↦ L.isPath _, fun _ _ hij ↦ L.disjoint ((Fin.castLE_injective _).ne hij)⟩⟩
      exact ⟨Function.argmin fun L ↦ (costSet W L).ncard, fun L' ↦
        Function.argmin_le (fun L ↦ (costSet W L).ncard) L'⟩
    choose L hLmin using hmin
    let far (a : Fin N) (j : Fin E) : Finset (Fin q) :=
      Finset.univ.filter fun k ↦ ∀ v ∈ ((L j).walk k).support, v ∉ W a
    by_cases hcase : ∃ a, ∀ j, n ≤ (far a j).card
    · -- One path of the last linkage leaves large linkages for the other pairs.
      obtain ⟨a, ha⟩ := hcase
      have hle : avoid H (W a) ≤ H := fun _ _ h ↦ h.1
      obtain ⟨P, hP, hPdisj⟩ := hn (avoid H (W a)) (fun h ↦ hH (h.mono hle))
        (fun j ↦ (A j.castSucc).filter (· ∉ W a)) (fun j ↦ (B j.castSucc).filter (· ∉ W a))
        fun j ↦ exists_linkage_avoid (L j) (W a) ((far a j).orderEmbOfCardLe (ha j)).toEmbedding
          (fun i ↦ (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ (ha j) i)).2)
          (fun _ hv hva ↦ Finset.mem_filter.mpr ⟨hv, hva⟩)
          fun _ hv hva ↦ Finset.mem_filter.mpr ⟨hv, hva⟩
      have hPW (j) : Disjoint (P j) (W a) := by
        obtain ⟨hPj, ⟨x, hx, hxA⟩, -⟩ := hP j
        exact Set.disjoint_left.mpr fun v hv ↦ (joined_of_connected hPj hx hv).mem_of_closed
          (Y := (W a)ᶜ) (Finset.mem_filter.mp hxA).2 fun u _ w _ huw ↦ huw.2.2
      refine ⟨Fin.snoc P (W a), fun j ↦ ?_, fun i j hij ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · rw [Fin.snoc_last]
          exact ⟨hconn a, ⟨_, (L₀.walk a).start_mem_support, L₀.src_mem a⟩,
            _, (L₀.walk a).end_mem_support, L₀.tgt_mem a⟩
        · rw [Fin.snoc_castSucc]
          obtain ⟨hPj, ⟨v, hv, hvA⟩, w, hw, hwB⟩ := hP j
          exact ⟨connected_mono hPj hle, ⟨v, hv, (Finset.mem_filter.mp hvA).1⟩,
            w, hw, (Finset.mem_filter.mp hwB).1⟩
      · induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => exact (hij rfl).elim
          | cast j => simpa using (hPW j).symm
        | cast i =>
          induction j using Fin.lastCases with
          | last => simpa using hPW i
          | cast j => simpa using hPdisj fun h ↦ hij (congrArg _ h)
    · -- Many paths of the last linkage meet the same `h + 1` paths of one other linkage.
      push Not at hcase
      choose j hj using hcase
      obtain ⟨⟨j₀, T⟩, hT⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
        (f := fun a ↦ (j a, (far a (j a))ᶜ)) (n := m) (by
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset]
          omega)
      set F := Finset.univ.filter fun a ↦ (j a, (far a (j a))ᶜ) = (j₀, T) with hF
      have hmemF {a} (ha : a ∈ F) : j a = j₀ ∧ (far a (j a))ᶜ = T :=
        Prod.mk.inj (Finset.mem_filter.mp ha).2
      have hTcard : h + 1 ≤ T.card := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp ((Nat.zero_le m).trans_lt hT)
        have := hj a
        rw [← (hmemF ha).2, Finset.card_compl, Fintype.card_fin]
        omega
      have hmeet {a} (ha : a ∈ F) {k} (hk : k ∈ T) : ∃ v ∈ ((L j₀).walk k).support, v ∈ W a := by
        obtain ⟨rfl, h₂⟩ := hmemF ha
        rw [← h₂] at hk
        simpa [far] using hk
      let f := T.orderEmbOfCardLe hTcard
      have hfT (k) : f k ∈ T := Finset.orderEmbOfCardLe_mem _ hTcard k
      obtain ⟨g, W', ℓ, X⟩ := exists_crossing_of_minimal hconn hdisj (L j₀) (hLmin j₀) (h := h)
        (d := d) (f (Fin.last h)) (fun b ↦ f b.castSucc)
        (fun b b' hb ↦ Fin.castSucc_injective _ (f.injective hb))
        (fun b hb ↦ (Fin.castSucc_lt_last b).ne (f.injective hb)) F (by omega)
        (fun a ha ↦ hmeet ha (hfT _)) fun a ha b ↦ hmeet ha (hfT _)
      exact (hH (hgrid H g W' ℓ X)).elim

/-! ### The grid theorem -/

/-- A connected vertex set of an induced subgraph is connected in the whole graph. -/
private theorem connected_image_val {C : Set V} {P : Set C}
    (h : ((G.induce C).induce P).Connected) : (G.induce (Subtype.val '' P)).Connected := by
  obtain ⟨⟨x, hx⟩, hP⟩ := connected_iff_joined.mp h
  have key {x y : C} (p : (G.induce C).Walk x y) : (∀ v ∈ p.support, v ∈ P) →
      JoinedInside G (Subtype.val '' P) x y := by
    induction p with
    | nil => exact fun hp ↦ .refl ⟨_, hp _ (by simp), rfl⟩
    | cons h p ih =>
      intro hp
      simp only [Walk.support_cons, List.mem_cons, forall_eq_or_imp] at hp
      exact .trans (.of_adj ⟨_, hp.1, rfl⟩ ⟨_, hp.2 _ p.start_mem_support, rfl⟩ h) (ih hp.2)
  refine connected_iff_joined.mpr ⟨⟨x, x, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  obtain ⟨p, hp⟩ := hP y hy z hz
  exact key p hp

/-- Finite graphs of large tree-width have large grid minors. -/
private theorem exists_hasGrid (r : ℕ) : ∃ k : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    ¬G.HasTreewidthAtMost k → HasGrid G r := by
  classical
  let ι := {p : (Fin r × Fin r) × (Fin r × Fin r) // p.1 ≠ p.2}
  obtain ⟨N, hN⟩ := exists_disjoint_connectors r (Fintype.card ι)
  refine ⟨Fintype.card (Fin r × Fin r) * (N + 1) + (N + 1), fun {V} _ G hG ↦ ?_⟩
  rw [hasTreewidthAtMost_iff_forall_bramble] at hG
  push Not at hG
  obtain ⟨𝓑, hB, hord⟩ := hG
  obtain ⟨C, A, hAconn, hAC, hAdisj, hsep⟩ := exists_mesh (ι := Fin r × Fin r) hB
    (Nat.succ_pos N) fun S hS ↦ hord S (hS.trans (Nat.le_succ _))
  by_contra hgrid
  let := Fintype.ofFinite C
  let D (i : Fin r × Fin r) : Finset C := Finset.univ.filter fun x ↦ ∃ a ∈ A i, G.Adj a x
  have hD {i} {x : C} : x ∈ D i ↔ ∃ a ∈ A i, G.Adj a x := by simp [D]
  have hH : ¬HasGrid (G.induce C) r := by
    rintro ⟨B, hB⟩
    refine hgrid ⟨fun p ↦ Subtype.val '' B p, fun p ↦ connected_image_val (hB.connected p),
      fun p q hpq ↦ (Set.disjoint_image_iff Subtype.val_injective).mpr (hB.disjoint hpq),
      fun {p q} hpq ↦ ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.edge hpq
    exact ⟨x, ⟨x, hx, rfl⟩, y, ⟨y, hy, rfl⟩, hxy⟩
  have hlink (p : ι) : Nonempty (MfmLinkage (G.induce C) (D p.1.1) (D p.1.2) N) := by
    refine mfm_exists_linkage fun S hS ↦ ?_
    by_contra! hlt
    obtain ⟨x, y, hx, hy, w, hw⟩ := hsep p.1.1 p.1.2 p.2 (S.map (Function.Embedding.subtype _))
      (by rw [Finset.card_map]; omega)
    have hwC (v) (hv : v ∈ w.support) : v ∈ C := (hw v hv).1
    obtain ⟨v, hv, hvS⟩ := hS _ _ (hD.mpr hx) (hD.mpr hy) (w.induce C hwC)
    refine (hw v ?_).2 (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨v, hvS, rfl⟩))
    simpa using hv
  let e := Fintype.equivFin ι
  obtain ⟨P, hP, hPdisj⟩ := hN (G.induce C) hH (fun k ↦ D (e.symm k).1.1)
    (fun k ↦ D (e.symm k).1.2) fun k ↦ hlink _
  -- The set `A i` with the paths from it to the other sets is a branch set.
  let Q (p : ι) : Set V := Subtype.val '' P (e p)
  have hQD (p : ι) : (∃ v ∈ Q p, ∃ a ∈ A p.1.1, G.Adj a v) ∧
      ∃ v ∈ Q p, ∃ a ∈ A p.1.2, G.Adj a v := by
    have h := (hP (e p)).2
    rw [e.symm_apply_apply] at h
    obtain ⟨⟨v, hv, hvD⟩, w, hw, hwD⟩ := h
    exact ⟨⟨v, ⟨v, hv, rfl⟩, hD.mp hvD⟩, w, ⟨w, hw, rfl⟩, hD.mp hwD⟩
  have hAQ {i : Fin r × Fin r} {p : ι} {v : V} (hv : v ∈ A i) (hv' : v ∈ Q p) : False := by
    obtain ⟨w, -, rfl⟩ := hv'
    exact Set.disjoint_left.mp (hAC i) hv w.property
  let B (i : Fin r × Fin r) : Set V := A i ∪ ⋃ p : {p : ι // p.1.1 = i}, Q p
  have hQB (p : ι) : Q p ⊆ B p.1.1 := fun v hv ↦ Or.inr (Set.mem_iUnion.mpr ⟨⟨p, rfl⟩, hv⟩)
  refine hgrid ⟨B, fun i ↦ ?_, fun i j hij ↦ Set.disjoint_left.mpr ?_, fun {i j} hij ↦ ?_⟩
  · obtain ⟨⟨a₀, ha₀⟩⟩ := (hAconn i).nonempty
    have hA (a) (ha : a ∈ A i) : JoinedInside G (B i) a a₀ :=
      (joined_of_connected (hAconn i) ha ha₀).mono Set.subset_union_left
    refine connected_of_center (Or.inl ha₀) ?_
    rintro v (hv | hv)
    · exact hA v hv
    · obtain ⟨⟨p, rfl⟩, hv⟩ := Set.mem_iUnion.mp hv
      obtain ⟨w, hw, a, ha, haw⟩ := (hQD p).1
      exact ((joined_of_connected (connected_image_val (hP (e p)).1) hv hw).mono (hQB p)).trans
        (.trans (.of_adj (hQB p hw) (Or.inl ha) haw.symm) (hA a ha))
  · rintro v (hv | hv) (hv' | hv')
    · exact Set.disjoint_left.mp (hAdisj hij) hv hv'
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hv'
      exact hAQ hv hp
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hv
      exact hAQ hv' hp
    · obtain ⟨⟨p, hpi⟩, hp⟩ := Set.mem_iUnion.mp hv
      obtain ⟨⟨p', hpj⟩, hp'⟩ := Set.mem_iUnion.mp hv'
      have hne : e p ≠ e p' := e.injective.ne fun h ↦
        hij (hpi.symm.trans ((congrArg (fun p : ι ↦ p.1.1) h).trans hpj))
      exact Set.disjoint_left.mp
        ((Set.disjoint_image_iff Subtype.val_injective).mpr (hPdisj hne)) hp hp'
  · obtain ⟨v, hv, a, ha, hav⟩ := (hQD ⟨(i, j), hij.ne⟩).2
    exact ⟨v, hQB _ hv, a, Or.inl ha, hav.symm⟩

end GridMinor

/-- **Grid theorem (Robertson–Seymour).** For every integer `r` there is an integer `k` such that
every finite graph of tree-width greater than `k` has the `r × r` grid as a minor; the grid is the
box product of two paths on `r` vertices, with vertex set `Fin r × Fin r` and edges between
pairs at distance one in one coordinate (Diestel, *Graph Theory*, 6th ed., Theorem 12.6.3, stated
there for tree-width at least `k`; N. Robertson and P. D. Seymour, *Graph minors. V. Excluding a
planar graph*, J. Combin. Theory Ser. B (1986)). -/
public theorem exists_grid_minor_of_not_hasTreewidthAtMost (r : ℕ) :
    ∃ k : ℕ, ∀ G : FinGraph.{0}, ¬G.G.HasTreewidthAtMost k →
      IsMinor ⟨Fin r × Fin r, pathGraph r □ pathGraph r⟩ G := by
  obtain ⟨k, hk⟩ := GridMinor.exists_hasGrid r
  have hG (G : FinGraph.{0}) := G.fin
  exact ⟨k, fun G hG ↦ (isMinor_iff_exists_branchSetModel _ _).mpr (hk G.G hG)⟩

end MetaMathlibExt
