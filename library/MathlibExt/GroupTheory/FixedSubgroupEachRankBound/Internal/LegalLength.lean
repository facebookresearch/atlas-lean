/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Windows
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Balls
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.EdgeOrder
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Runs

/-!
# Legal parts of nearly preserved paths

Let `r` be a train track representative with `r.Bounded N` and at most `N / 2` orbits of edges.
Consider a path for which the image of the first edge contains an edge at bounded distance from the
first edge, and likewise for the last edge. If the tree satisfies `Size N` and the lengths of the
edges satisfy `Grows`, then the parts of the path without illegal turns have bounded length. If
`r.Nice N` holds, then boundedly many vertices lie between an edge of the path and an edge of the
path on its image.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

open FreeGroup

namespace Tree

variable {G : Type} [Group G] {V J : Type} [MulAction G V] {T : Tree G V J}

-- Let `a` lie between `s` and `b`. Then `c` lies between `a` and `b` exactly when `a` lies between
-- `s` and `c`, and `c` between `s` and `b`.
private theorem pth_order {s a b c : G × J} (ha : a ∈ T.pth s b) :
    c ∈ T.pth a b ↔ a ∈ T.pth s c ∧ c ∈ T.pth s b := by
  constructor
  · intro hc
    have h1 := pth_trans (T := T) (s := b) (t := s) (a := a) (b := c)
      (by rwa [pth_comm]) (by rwa [pth_comm])
    exact ⟨by rw [pth_comm]; exact h1.2, by rw [pth_comm]; exact h1.1⟩
  · rintro ⟨h1, h2⟩
    exact (pth_trans h2 h1).2

-- A path leaving a part of a path does so through one of its ends.
private theorem exit_pth {s t a b c c' : G × J} (ha : a ∈ T.pth s t) (hb : b ∈ T.pth s t)
    (hc : c ∈ T.pth a b) (hc' : c' ∈ T.pth s t) (hn : c' ∉ T.pth a b) :
    a ∈ T.pth c c' ∨ b ∈ T.pth c c' := by
  wlog hab : a ∈ T.pth s b generalizing a b
  · have h1 := (pth_total ha hb).resolve_left hab
    exact (this hb ha (by rwa [pth_comm]) (by rwa [pth_comm]) h1).symm
  have h1 := (pth_order hab).1 hc
  rcases pth_total hc' ha with h2 | h2
  · left
    rw [pth_comm]
    exact (pth_trans h1.1 h2).2
  · rcases pth_total hc' hb with h3 | h3
    · exact (hn ((pth_order hab).2 ⟨h2, h3⟩)).elim
    · right
      exact (pth_trans h3 h1.2).2

private theorem sub_pth {s t a b c : G × J} (ha : a ∈ T.pth s t) (hb : b ∈ T.pth s t)
    (hc : c ∈ T.pth a b) : c ∈ T.pth s t := by
  wlog hab : a ∈ T.pth s b generalizing a b
  · exact this hb ha (by rwa [pth_comm]) ((pth_total ha hb).resolve_left hab)
  exact (pth_trans hb ((pth_order hab).1 hc).2).1

end Tree

namespace Rep

section Legal

variable {G : Type} [Group G] {α : G ≃* G} {J : Type} {r : Rep α J}

private theorem illE_eq_zero_of_mem (h : r.IsTrainTrack) {a b c c' : G × J} (hab : r.illE a b = 0)
    (hc : c ∈ r.T.pth a b) (hc' : c' ∈ r.T.pth a b) : r.illE c c' = 0 := by
  have hW := h.isCount_illE
  wlog hcc : c ∈ r.T.pth a c' generalizing c c'
  · rw [illE_comm]
    exact this hc' hc ((Tree.pth_total hc hc').resolve_left hcc)
  have h1 := hW.add a c' c hcc
  have h2 := hW.add a b c' hc'
  omega

-- Under a train track map, the images of different edges of a path without illegal turns have no
-- common edge.
private theorem legal_unique (h : r.IsTrainTrack) {a b c c' d : G × J} (hab : r.illE a b = 0)
    (hc : c ∈ r.T.pth a b) (hc' : c' ∈ r.T.pth a b) (hd : d ∈ r.im c) (hd' : d ∈ r.im c') :
    c = c' := by
  by_contra hne
  have h0 := illE_eq_zero_of_mem h hab hc hc'
  obtain ⟨x, y, h1, h2⟩ := r.T.exists_window c c'
  rw [illE_eq h1 h2, ill_eq_zero] at h0
  have hj := h1.1.joins_far
  have hj' := h2.1.joins_far
  set p := r.T.far x c
  set q := r.T.far y c'
  have h3 : r.T.Btw x p y := hj.btw_of_dir h1
  have h4 : c' ∈ r.T.sep y p := by
    rw [r.T.sep_comm, h3.sep_right]
    refine ⟨by rw [r.T.sep_comm]; exact h2.2, ?_⟩
    rw [hj.sep]
    exact fun h5 => hne h5.symm
  have h5 : r.T.Btw y q p := Tree.btw_far h4
  have h6 := h.btw h0 h3
  have h7 := h.btw (h0.sub_right h3).symm h5
  rw [im_eq hj] at hd
  rw [im_eq hj'] at hd'
  refine Set.disjoint_left.1 h6.disjoint hd ?_
  rw [r.T.sep_comm]
  exact h7 hd'

-- Let `s'` lie on the image of `s`. An edge that lies neither on the image of `s` nor on the path
-- from `s` to `s'` does not separate `s` from the images of its ends.
public theorem sd_image_end {s s' d : G × J} {x : r.V} (hx : r.T.At s x) (hs : s' ∈ r.im s)
    (h1 : d ∉ r.im s) (h3 : d ∉ r.T.pth s s') : r.T.sd d (r.f x) = r.T.sd d (r.T.src s) := by
  have hj := hx.joins_far
  rw [im_eq hj] at hs h1
  have h6 := btw_of_at hs (Or.inl rfl : r.T.At s' (r.T.src s'))
  have h7 : d ∉ r.T.sep (r.f x) (r.T.src s') := fun h8 => h1 (h6 h8)
  simp only [Tree.pth, Set.mem_ofPred_eq, not_or, not_not] at h3
  rw [Tree.mem_sep, not_not] at h7
  exact h7.trans h3.2.2.symm

-- Let `s'` and `t'` lie on the images of the first edge `s` and of the last edge `t` of a path. If
-- an edge `d` on the image of an edge `c` of the path lies neither on the path, nor on the images
-- of `s` and `t`, nor on the paths from `s` to `s'` and from `t` to `t'`, then `d` is also on the
-- image of another edge of the path.
private theorem exists_second {s t s' t' c d : G × J} (hs : s' ∈ r.im s) (ht : t' ∈ r.im t)
    (hc : c ∈ r.T.pth s t) (hd : d ∈ r.im c) (h1 : d ∉ r.im s) (h2 : d ∉ r.im t)
    (h3 : d ∉ r.T.pth s s') (h4 : d ∉ r.T.pth t t') (h5 : d ∉ r.T.pth s t) :
    ∃ c' ∈ r.T.pth s t, c' ≠ c ∧ d ∈ r.im c' := by
  obtain ⟨x, y, w1, w2⟩ := r.T.exists_window s t
  have h6 := sd_image_end w1.1 hs h1 h3
  have h7 := sd_image_end w2.1 ht h2 h4
  have h8 : r.T.sd d (r.T.src s) = r.T.sd d (r.T.src t) := by
    simp only [Tree.pth, Set.mem_ofPred_eq, not_or, not_not] at h5
    exact h5.2.2
  have h9 : r.T.sd d (r.f x) = r.T.sd d (r.f y) := h6.trans (h8.trans h7.symm)
  rw [Tree.pth_eq w1 w2] at hc ⊢
  obtain ⟨u, u', hj, hu1, hu2, hu3, hu4⟩ := Tree.exists_ends hc
  rw [im_eq hj, Tree.mem_sep] at hd
  by_cases h10 : r.T.sd d (r.f x) = r.T.sd d (r.f u)
  · have h11 : d ∈ r.T.sep (r.f u') (r.f y) := by
      rw [Tree.mem_sep, ← h9, h10]; exact hd.symm
    obtain ⟨c', hc', hcd'⟩ := exists_im h11
    refine ⟨c', ?_, ?_, hcd'⟩
    · have := hu4.symm (by rw [r.T.sep_comm]; exact hc')
      rwa [r.T.sep_comm] at this
    · rintro rfl
      refine Set.disjoint_left.1 hu2.disjoint ?_ hc'
      rw [hj.sep]; rfl
  · have h11 : d ∈ r.T.sep (r.f x) (r.f u) := h10
    obtain ⟨c', hc', hcd'⟩ := exists_im h11
    refine ⟨c', hu3 hc', ?_, hcd'⟩
    rintro rfl
    refine Set.disjoint_left.1 hu1.disjoint hc' ?_
    rw [hj.sep]; rfl

/-- The sum of the lengths of the edges in a set, or zero if infinitely many of these are
positive. -/
@[expose] public noncomputable def wt (l : J → ℕ) (A : Set (G × J)) : ℕ := ∑ᶠ d ∈ A, l d.2

omit [Group G] in
private theorem wt_eq (l : J → ℕ) {A : Set (G × J)} (hA : A.Finite) :
    wt l A = ∑ d ∈ hA.toFinset, l d.2 :=
  finsum_mem_eq_finite_toFinset_sum _ hA

omit [Group G] in
private theorem wt_mono (l : J → ℕ) {A B : Set (G × J)} (hB : B.Finite) (h : A ⊆ B) :
    wt l A ≤ wt l B := by
  rw [wt_eq l hB, wt_eq l (hB.subset h)]
  exact Finset.sum_le_sum_of_subset (by simpa using h)

omit [Group G] in
private theorem wt_union_le (l : J → ℕ) {A B : Set (G × J)} (hA : A.Finite) (hB : B.Finite) :
    wt l (A ∪ B) ≤ wt l A + wt l B := by
  classical
  rw [wt_eq l hA, wt_eq l hB, wt_eq l (hA.union hB)]
  have : (hA.union hB).toFinset = hA.toFinset ∪ hB.toFinset := by ext; simp
  rw [this, ← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

omit [Group G] in
private theorem wt_le {l : J → ℕ} {S : ℕ} (hl : ∀ j, l j ≤ S) {A : Set (G × J)} (hA : A.Finite) :
    wt l A ≤ S * A.ncard := by
  rw [wt_eq l hA, Set.ncard_eq_toFinset_card A hA, mul_comm, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun d _ => hl d.2

omit [Group G] in
private theorem ncard_le_wt {l : J → ℕ} (hl : ∀ j, 1 ≤ l j) {A : Set (G × J)} (hA : A.Finite) :
    A.ncard ≤ wt l A := by
  rw [wt_eq l hA, Set.ncard_eq_toFinset_card A hA, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun d _ => hl d.2

/-- The lengths `l` are between `1` and `S`, and they grow under the map at least by the factor
`1 + 1 / S`. -/
public structure Grows (r : Rep α J) (S : ℕ) (l : J → ℕ) : Prop where
  pos : ∀ j, 1 ≤ l j
  le : ∀ j, l j ≤ S
  grow : ∀ e, (S + 1) * l e.2 ≤ S * wt l (r.im e)

-- There are finitely many edges on the image of an edge.
public theorem im_finite (r : Rep α J) (e : G × J) : (r.im e).Finite := by
  have h0 : r.T.At e (r.T.src e) := Or.inl rfl
  obtain ⟨y, hy⟩ := h0.exists_joins
  rw [im_eq hy]; exact r.T.sep_finite _ _

private theorem Grows.le_image (h : r.IsTrainTrack) {S : ℕ} {l : J → ℕ} (hG : r.Grows S l)
    {a b : G × J}
    (hab : r.illE a b = 0) :
    (S + 1) * wt l (r.T.pth a b) ≤ S * wt l (⋃ c ∈ r.T.pth a b, r.im c) := by
  classical
  have hP := r.T.pth_finite a b
  have h1 : wt l (⋃ c ∈ r.T.pth a b, r.im c) = ∑ᶠ c ∈ r.T.pth a b, wt l (r.im c) := by
    unfold wt
    refine finsum_mem_biUnion ?_ hP fun c _ => r.im_finite c
    intro c hc c' hc' hne
    rw [Function.onFun, Set.disjoint_left]
    exact fun d hd hd' => hne (legal_unique h hab hc hc' hd hd')
  rw [h1, wt_eq l hP, finsum_mem_eq_finite_toFinset_sum _ hP, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => hG.grow c

-- A nonempty set of edges of a path has a first and a last edge.
private theorem exists_extremes (T : Tree G r.V J) {s t : G × J} {A : Set (G × J)}
    (hA : A ⊆ T.pth s t)
    (hne : A.Nonempty) : ∃ a ∈ A, ∃ b ∈ A, A ⊆ T.pth a b := by
  have hf := (T.pth_finite s t).subset hA
  obtain ⟨a, ha, ha'⟩ := Set.exists_min_image A (fun d => (T.pth s d).ncard) hf hne
  obtain ⟨b, hb, hb'⟩ := Set.exists_max_image A (fun d => (T.pth s d).ncard) hf hne
  have key : ∀ {d d'}, d ∈ A → d' ∈ A → (T.pth s d).ncard ≤ (T.pth s d').ncard →
      d ∈ T.pth s d' := by
    intro d d' hd hd' hle
    rcases Tree.pth_total (hA hd) (hA hd') with h | h
    · exact h
    · have h1 : T.pth s d' ⊆ T.pth s d := fun e he => (Tree.pth_trans h he).1
      rw [Set.eq_of_subset_of_ncard_le h1 hle (T.pth_finite _ _)]
      exact Tree.right_mem_pth _ _
  refine ⟨a, ha, b, hb, fun d hd => ?_⟩
  exact (Tree.pth_order (key ha hb (ha' b hb))).2 ⟨key ha hd (ha' d hd), key hd hb (hb' d hd)⟩

end Legal

section Free

variable {n : ℕ} {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {J : Type} {r : Rep φ J} {N : ℕ}

/-- The radius of the balls that contain the image edges off the path. -/
@[expose] public def offB (N R : ℕ) : ℕ := R + clsB N (N + clsB N 0)

/-- The bound for the lengths of the legal parts. -/
@[expose] public def legB (n N S R : ℕ) : ℕ := S * S * (4 * ((2 * n + 1) ^ offB N R * N))

private theorem ball_edges [Fintype J] (g : FreeGroup (Fin n)) (K : ℕ) :
    {d : FreeGroup (Fin n) × J | (g⁻¹ * d.1).norm ≤ K}.Finite ∧
    {d : FreeGroup (Fin n) × J | (g⁻¹ * d.1).norm ≤ K}.ncard ≤
      (2 * n + 1) ^ K * Fintype.card J := by
  have hf := MetaMathlibExt.FreeGroupBall.Internal.ball_finite n K
  have hinj : Set.InjOn (fun d : FreeGroup (Fin n) × J => (g⁻¹ * d.1, d.2))
      {d : FreeGroup (Fin n) × J | (g⁻¹ * d.1).norm ≤ K} := by
    intro e _ e' _ hee
    simp only [Prod.mk.injEq, mul_right_inj] at hee
    exact Prod.ext hee.1 hee.2
  have hmaps : Set.MapsTo (fun d : FreeGroup (Fin n) × J => (g⁻¹ * d.1, d.2))
      {d : FreeGroup (Fin n) × J | (g⁻¹ * d.1).norm ≤ K}
      ({g : FreeGroup (Fin n) | g.norm ≤ K} ×ˢ (Set.univ : Set J)) := fun d hd => ⟨hd, trivial⟩
  have hf2 := hf.prod (Set.finite_univ (α := J))
  refine ⟨hf2.of_injOn hmaps hinj, ?_⟩
  have h1 := Set.ncard_le_ncard_of_injOn _ hmaps hinj hf2
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
  exact h1.trans (Nat.mul_le_mul_right _
    (MetaMathlibExt.FreeGroupBall.Internal.ncard_norm_le _ _))

-- Legal parts are short. Let `r` be a train track representative with `r.Bounded N` and at most
-- `N / 2` orbits of edges. Suppose that `r.T.Size N` and `r.Grows S l` hold, and that the image of
-- the first edge of a path contains an edge at distance at most `R` in the group from the first
-- edge, and likewise for the last edge. Then every part of the path without illegal turns has
-- length at most `legB n N S R`.
private theorem legal_le [Fintype J] (h : r.IsTrainTrack) (hN : r.Bounded N) (hS : r.T.Size N)
    (hJ : 2 * Fintype.card J ≤ N) {S : ℕ} {l : J → ℕ} (hG : r.Grows S l)
    {s t s' t' : FreeGroup (Fin n) × J} {R : ℕ} (hs : s' ∈ r.im s) (ht : t' ∈ r.im t)
    (hsR : (s.1⁻¹ * s'.1).norm ≤ R) (htR : (t.1⁻¹ * t'.1).norm ≤ R)
    {a b : FreeGroup (Fin n) × J} (ha : a ∈ r.T.pth s t) (hb : b ∈ r.T.pth s t)
    (hab : r.illE a b = 0) : wt l (r.T.pth a b) ≤ legB n N S R := by
  classical
  set P := r.T.pth s t with hP
  have hPf : P.Finite := r.T.pth_finite s t
  set K := offB N R with hK
  -- a longest legal part
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hmax⟩ := Set.exists_max_image
    {p : (FreeGroup (Fin n) × J) × (FreeGroup (Fin n) × J) | p.1 ∈ P ∧ p.2 ∈ P ∧ r.illE p.1 p.2 = 0}
    (fun p => wt l (r.T.pth p.1 p.2))
    ((hPf.prod hPf).subset fun p hp => ⟨hp.1, hp.2.1⟩) ⟨(a, b), ha, hb, hab⟩
  refine (hmax (_, _) ⟨‹_›, ‹_›, ‹r.illE _ _ = 0›⟩).trans ?_
  simp only at ha hb hab hmax ⊢
  set m := wt l (r.T.pth a b) with hm
  set U := ⋃ c ∈ r.T.pth a b, r.im c with hU
  have hUf : U.Finite := (r.T.pth_finite a b).biUnion fun c _ => r.im_finite c
  have h1 : (S + 1) * m ≤ S * wt l U := hG.le_image h hab
  -- the part on the path is legal
  have h2 : wt l (U ∩ P) ≤ m := by
    rcases (U ∩ P).eq_empty_or_nonempty with h0 | h0
    · rw [h0]; simp [wt]
    · obtain ⟨a₁, ⟨ha₁, haP⟩, b₁, ⟨hb₁, hbP⟩, hsub⟩ := exists_extremes r.T (Set.inter_subset_right)
        h0
      simp only [hU, Set.mem_iUnion] at ha₁ hb₁
      obtain ⟨c, hc, hca⟩ := ha₁
      obtain ⟨c', hc', hcb⟩ := hb₁
      have h3 := h.illE_image_le hca hcb
      rw [illE_eq_zero_of_mem h hab hc hc'] at h3
      exact (wt_mono l (r.T.pth_finite _ _) hsub).trans
        (hmax (a₁, b₁) ⟨haP, hbP, Nat.le_zero.1 h3⟩)
  -- the part off the path is near the ends of the path or near the images of the elements of `a`
  -- and `b`
  set B : FreeGroup (Fin n) → Set (FreeGroup (Fin n) × J) := fun g => {d | (g⁻¹ * d.1).norm ≤ K}
    with hB
  have hBf : ∀ g, (B g).Finite := fun g => (ball_edges g K).1
  have hBc : ∀ g, (B g).ncard ≤ (2 * n + 1) ^ K * N := fun g =>
    (ball_edges g K).2.trans (Nat.mul_le_mul_left _ (by omega))
  have hcls : clsB N 0 ≤ clsB N (N + clsB N 0) := Nat.mul_le_mul_left _ (by omega)
  have hcls2 : 2 * N ≤ clsB N 0 := by unfold clsB; nlinarith
  have h3 : U \ P ⊆ (B s.1 ∪ B t.1) ∪ (B (φ a.1) ∪ B (φ b.1)) := by
    rintro d ⟨hdU, hdP⟩
    simp only [hU, Set.mem_iUnion] at hdU
    obtain ⟨c, hc, hdc⟩ := hdU
    have hend : ∀ {s s' : FreeGroup (Fin n) × J}, s' ∈ r.im s → (s.1⁻¹ * s'.1).norm ≤ R →
        (d ∈ r.im s ∨ d ∈ r.T.pth s s') → d ∈ B s.1 := by
      rintro s s' hs hsR (h4 | h4)
      · have h5 := hN.image_close hs h4 (κ := 0) (by simp)
        have h6 := FreeGroup.norm_mul_le (s.1⁻¹ * s'.1) (s'.1⁻¹ * d.1)
        have h7 : s.1⁻¹ * s'.1 * (s'.1⁻¹ * d.1) = s.1⁻¹ * d.1 := by group
        rw [h7] at h6
        simp only [hB, hK, offB, Set.mem_ofPred_eq]
        omega
      · have h5 := hS.norm_le h4
        simp only [hB, hK, offB, Set.mem_ofPred_eq]
        omega
    by_cases h4 : d ∈ r.im s ∨ d ∈ r.T.pth s s'
    · exact Or.inl (Or.inl (hend hs hsR h4))
    by_cases h5 : d ∈ r.im t ∨ d ∈ r.T.pth t t'
    · exact Or.inl (Or.inr (hend ht htR h5))
    push Not at h4 h5
    have hcP : c ∈ P := Tree.sub_pth ha hb hc
    obtain ⟨c', hc', hne, hdc'⟩ := exists_second hs ht hcP hdc h4.1 h5.1 h4.2 h5.2 hdP
    have h6 : c' ∉ r.T.pth a b := fun h6 => hne (legal_unique h hab hc h6 hdc hdc').symm
    have h7 := hN.close hdc hdc' (κ := 0) (by simp)
    have h8 := hN.frame c d hdc
    have key : ∀ {e : FreeGroup (Fin n) × J}, e ∈ r.T.pth c c' → d ∈ B (φ e.1) := by
      intro e he
      have h9 := hS.norm_le he
      have h10 := norm_apply_le (ψ := φ) hN.img (e.1⁻¹ * c.1)
      have h11 : (e.1⁻¹ * c.1).norm = (c.1⁻¹ * e.1).norm := by
        rw [← norm_inv_eq]; congr 1; group
      have h12 : (φ e.1)⁻¹ * d.1 = φ (e.1⁻¹ * c.1) * ((φ c.1)⁻¹ * d.1) := by
        rw [_root_.map_mul, _root_.map_inv]; group
      have h13 := FreeGroup.norm_mul_le (φ (e.1⁻¹ * c.1)) ((φ c.1)⁻¹ * d.1)
      rw [← h12] at h13
      have h14 : (N + 1) * (e.1⁻¹ * c.1).norm ≤ (N + 1) * (N + clsB N 0) :=
        Nat.mul_le_mul_left _ (by omega)
      have h15 : clsB N (N + clsB N 0) = (N + 1) * (2 * N) + (N + 1) * (N + clsB N 0) := by
        unfold clsB; ring
      simp only [hB, hK, offB, Set.mem_ofPred_eq]
      nlinarith
    rcases Tree.exit_pth ha hb hc hc' h6 with h9 | h9
    · exact Or.inr (Or.inl (key h9))
    · exact Or.inr (Or.inr (key h9))
  have h4 : (U \ P).ncard ≤ 4 * ((2 * n + 1) ^ K * N) := by
    refine (Set.ncard_le_ncard h3 (((hBf _).union (hBf _)).union ((hBf _).union (hBf _)))).trans ?_
    have e1 := Set.ncard_union_le (B s.1 ∪ B t.1) (B (φ a.1) ∪ B (φ b.1))
    have e2 := Set.ncard_union_le (B s.1) (B t.1)
    have e3 := Set.ncard_union_le (B (φ a.1)) (B (φ b.1))
    have e4 := hBc s.1
    have e5 := hBc t.1
    have e6 := hBc (φ a.1)
    have e7 := hBc (φ b.1)
    omega
  have h5 : wt l U ≤ m + S * (4 * ((2 * n + 1) ^ K * N)) := by
    have e1 := wt_union_le l (hUf.subset (Set.inter_subset_left (t := P)))
      (hUf.subset (Set.sdiff_subset (t := P)))
    rw [Set.inter_union_sdiff] at e1
    have e2 := wt_le hG.le (hUf.subset (Set.sdiff_subset (t := P)))
    have e3 := Nat.mul_le_mul_left S h4
    omega
  have h6 : S * wt l U ≤ S * (m + S * (4 * ((2 * n + 1) ^ K * N))) := Nat.mul_le_mul_left _ h5
  unfold legB
  rw [← hK]
  nlinarith

-- Two edges at a vertex are the only edges of the path between them.
private theorem pth_at {G : Type} [Group G] {V J : Type} [MulAction G V] {T : Tree G V J} {v : V}
    {a b d : G × J} (ha : T.At a v) (hb : T.At b v) (hd : d ∈ T.pth a b) : d = a ∨ d = b := by
  by_contra hcon
  push Not at hcon
  simp only [Tree.pth, Set.mem_ofPred_eq] at hd
  have h1 := (hd.resolve_left hcon.1).resolve_left hcon.2
  exact h1 ((Tree.sd_at ha (Ne.symm hcon.1)).symm.trans (Tree.sd_at hb (Ne.symm hcon.2)))

-- Consider a train track map and a path whose parts without illegal turns have length at most `Λ`.
-- Then its parts with at most `k` illegal turns have length at most `(k + 1) * Λ`.
private theorem wt_pth_le (h : r.IsTrainTrack) (l : J → ℕ) {s t : FreeGroup (Fin n) × J} {Λ : ℕ}
    (hΛ : ∀ a ∈ r.T.pth s t, ∀ b ∈ r.T.pth s t, r.illE a b = 0 → wt l (r.T.pth a b) ≤ Λ)
    (k : ℕ) : ∀ a ∈ r.T.pth s t, ∀ b ∈ r.T.pth s t, r.illE a b ≤ k →
      wt l (r.T.pth a b) ≤ (k + 1) * Λ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha b hb hk
    by_cases h0 : r.illE a b = 0
    · exact (hΛ a ha b hb h0).trans (Nat.le_mul_of_pos_left _ (by omega))
    · obtain ⟨v, hv, hv'⟩ := Set.nonempty_of_ncard_ne_zero h0
      set e₁ := r.T.dirE v a with he₁
      set e₂ := r.T.dirE v b with he₂
      have h1 : r.T.At e₁ v := r.T.dirE_at v a
      have h2 : r.T.At e₂ v := r.T.dirE_at v b
      have h3 : e₁ ∈ r.T.pth a b := Tree.dirE_mem_pth hv
      have h4 : v ∈ r.T.mid e₁ b := by
        rw [Tree.mem_mid, Tree.dirE_self h1]; exact hv
      have h5 : e₂ ∈ r.T.pth e₁ b := Tree.dirE_mem_pth' h4
      have hW := h.isCount_illE
      have h6 := hW.add a b e₁ h3
      have h7 := hW.add e₁ b e₂ h5
      have h8 : r.illE e₁ e₂ ≠ 0 := by
        have h9 : v ∈ {v | v ∈ r.T.mid e₁ e₂ ∧
            ¬ r.LegalTurn v (r.T.dirE v e₁) (r.T.dirE v e₂)} := by
          refine ⟨?_, ?_⟩
          · rw [Tree.mem_mid, Tree.dirE_self h1, Tree.dirE_self h2]; exact hv
          · rw [Tree.dirE_self h1, Tree.dirE_self h2]; exact hv'
        exact (Set.ncard_pos (illE_set_finite r e₁ e₂)).2 ⟨v, h9⟩ |>.ne'
      have h9 : r.T.pth a b ⊆ r.T.pth a e₁ ∪ r.T.pth e₂ b := by
        intro d hd
        rcases r.T.pth_triangle a e₁ b hd with h10 | h10
        · exact Or.inl h10
        rcases r.T.pth_triangle e₁ e₂ b h10 with h11 | h11
        · rcases pth_at h1 h2 h11 with rfl | rfl
          · exact Or.inl (Tree.right_mem_pth _ _)
          · exact Or.inr (Tree.left_mem_pth _ _)
        · exact Or.inr h11
      have hP1 : e₁ ∈ r.T.pth s t := Tree.sub_pth ha hb h3
      have hP2 : e₂ ∈ r.T.pth s t := Tree.sub_pth hP1 hb h5
      have h10 := ih (r.illE a e₁) (by omega) a ha e₁ hP1 le_rfl
      have h11 := ih (r.illE e₂ b) (by omega) e₂ hP2 b hb le_rfl
      have h12 := (wt_mono l ((r.T.pth_finite _ _).union (r.T.pth_finite _ _)) h9).trans
        (wt_union_le l (r.T.pth_finite _ _) (r.T.pth_finite _ _))
      have h13 : (r.illE a e₁ + 1 + (r.illE e₂ b + 1)) * Λ ≤ (k + 1) * Λ :=
        Nat.mul_le_mul_right _ (by omega)
      rw [add_mul] at h13
      omega

/-- The properties of a train track representative on which the bounds depend, with one bound
`N`. -/
public structure Nice [Fintype J] (r : Rep φ J) (N : ℕ) : Prop where
  tt : r.IsTrainTrack
  bd : r.Bounded N
  size : r.T.Size N
  card : 2 * Fintype.card J ≤ N
  inj : ∀ v w, r.f (r.f^[N] v) = r.f (r.f^[N] w) → r.f^[N] v = r.f^[N] w
  stretch : (∀ e, (r.im e).Subsingleton) ∨ ∃ l, r.Grows N l

/-- The bound for the number of vertices in the windows. -/
@[expose] public def winB (n N R : ℕ) : ℕ :=
  ((2 * n + 1) ^ (N + R) * N + 1) * (legB n N N R + 1)

-- Let `r.Nice N` hold. Suppose that the image of the first edge of a path contains an edge at
-- distance at most `R` in the group from the first edge, and likewise for the last edge. If the
-- image of the edge `a` of the path contains the edge `e` of the path, then at most `winB n N R`
-- vertices lie between `a` and `e`.
public theorem Nice.window_le [Fintype J] (h : r.Nice N) {s t s' t' : FreeGroup (Fin n) × J}
    {R : ℕ} (hs : s' ∈ r.im s) (ht : t' ∈ r.im t) (hsR : (s.1⁻¹ * s'.1).norm ≤ R)
    (htR : (t.1⁻¹ * t'.1).norm ≤ R) {a e : FreeGroup (Fin n) × J} (ha : a ∈ r.T.pth s t)
    (he : e ∈ r.T.pth s t) (hea : e ∈ r.im a) : (r.T.mid a e).ncard ≤ winB n N R := by
  set C := (2 * n + 1) ^ (N + R) * N with hC
  have hcard : Fintype.card J ≤ N := by have := h.card; omega
  have hsC : (r.T.mid s s').ncard ≤ C := (Tree.ncard_mid_le _ _).trans
    ((h.size.ncard_pth_le hsR).trans (Nat.mul_le_mul_left _ hcard))
  have htC : (r.T.mid t t').ncard ≤ C := (Tree.ncard_mid_le _ _).trans
    ((h.size.ncard_pth_le htR).trans (Nat.mul_le_mul_left _ hcard))
  have hpos : 1 ≤ legB n N N R + 1 := by omega
  rcases h.stretch with h1 | ⟨l, hG⟩
  · refine ((h.tt.isCount_mid h1).le hs ht hsC htC ha he hea).trans ?_
    exact (Nat.le_succ C).trans (Nat.le_mul_of_pos_right _ hpos)
  · have h2 := h.tt.isCount_illE.le hs ht hsC htC ha he hea
    have h3 := wt_pth_le h.tt l (fun a ha b hb hab => legal_le h.tt h.bd h.size h.card hG hs ht
      hsR htR ha hb hab) C a ha e he h2
    refine (Tree.ncard_mid_le _ _).trans ((ncard_le_wt hG.pos (r.T.pth_finite _ _)).trans
      (h3.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))))

end Free

end Rep

end MetaMathlibExt.FreeSplitting.Internal
