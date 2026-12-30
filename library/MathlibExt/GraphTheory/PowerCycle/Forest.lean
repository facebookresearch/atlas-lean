/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PowerCycle.ShortCycle
import Mathlib.Logic.Function.Iterate

/-!
# Separating two rooted sets in a breadth-first forest

Assign a parent at the preceding depth to each vertex discovered from two roots.
Keep `4L²` terminals with the same root. Vertices above more than half the terminals
lie on one branch: two of them always share a descendant. Protect just these vertices.
The other search may hit the remaining branches. A contact above few terminals is cheap
to discard; at the first expensive contact, use its descendants to finish that search.
-/

@[expose] public section

open Finset SimpleGraph Function

namespace MathlibExt.GraphTheory.PowerCycle

variable {V : Type*} {G : SimpleGraph V} {X R U A B T P : Finset V} {a b v w z : V}
  {d L i : ℕ}

/-- A set containing its root, with every vertex reachable from the root in the set
within the indicated radius. -/
def Rooted (G : SimpleGraph V) (A : Finset V) (a : V) (d : ℕ) : Prop :=
  a ∈ A ∧ ∀ v ∈ A, Reach G A a v d

/-- A restricted ball from one allowed root is rooted at that vertex. -/
theorem rooted_layer (G : SimpleGraph V) (ha : a ∈ X) (d : ℕ) :
    Rooted G (layer G X {a} d) a d := by
  refine ⟨mem_layer.mpr ⟨ha, a, by simp, Reach.refl ha⟩, fun v hv => ?_⟩
  obtain ⟨r, h, p⟩ := layer_reach hv
  exact mem_singleton.mp h ▸ p

/-- If a search hits `P`, a first hit has a shortest route from its actual source
whose only possible vertex of `P` is the endpoint. -/
theorem first_hit (h : ¬ Disjoint (layer G X R d) P) :
    ∃ r ∈ R, ∃ v ∈ P, ∃ p : G.Walk r v, p.length ≤ d ∧
      (∀ z ∈ p.support, z ∈ X ∧ (z ∈ P → z = v)) ∧
      ∀ i, v ∈ layer G X R i → p.length ≤ i := by
  classical
  let Q (i : ℕ) := ∃ v ∈ P, v ∈ layer G X R i
  obtain ⟨w, hw, hw'⟩ := Finset.not_disjoint_iff.mp h
  have ex : ∃ i, Q i := ⟨d, w, hw', hw⟩
  obtain ⟨v, hv, g⟩ := Nat.find_spec ex
  obtain ⟨-, r, hr, p, hp, hs⟩ := mem_layer.mp g
  refine ⟨r, hr, v, hv, p, hp.trans (Nat.find_min' ex ⟨w, hw', hw⟩),
    fun z hz => ⟨hs z hz, ?_⟩, fun i hi => hp.trans (Nat.find_min' ex ⟨v, hv, hi⟩)⟩
  intro hP
  have le := Nat.find_min' ex (m := (p.takeUntil z hz).length)
    ⟨z, hP, mem_layer.mpr ⟨hs z hz, r, hr, p.takeUntil z hz, le_rfl,
      fun _ g => hs _ (p.support_takeUntil_subset_support hz g)⟩⟩
  rw [Walk.length_takeUntil] at le
  have hidx := List.idxOf_lt_length_of_mem hz
  rw [Walk.length_support] at hidx
  have hlast := p.getVert_support_idxOf hz
  rw [show p.support.idxOf z = p.length by omega, Walk.getVert_length] at hlast
  exact hlast.symm

/-- Trim a rooted set to any positive smaller size, without losing the radius bound. -/
theorem Rooted.trim (h : Rooted G X a d) (hp : 0 < L) (hl : L ≤ X.card) :
    ∃ A ⊆ X, A.card = L ∧ Rooted G A a d := by
  classical
  induction L, hp using Nat.le_induction with
  | base =>
    refine ⟨{a}, singleton_subset_iff.mpr h.1, card_singleton _, by simp, ?_⟩
    intro v hv
    obtain rfl := mem_singleton.mp hv
    exact Reach.refl (by simp)
  | succ k hk ih =>
    obtain ⟨S, hs, he, ha, hr⟩ := ih (by omega)
    obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_card_lt_card (show S.card < X.card by omega)
    have hit : ¬ Disjoint (layer G X {a} d) (X \ S) := Finset.not_disjoint_iff.mpr
      ⟨v, mem_layer.mpr ⟨hv, a, by simp, h.2 v hv⟩, mem_sdiff.mpr ⟨hv, hv'⟩⟩
    obtain ⟨u, hu, z, hz, p, hp, hstay, -⟩ := first_hit hit
    obtain rfl := mem_singleton.mp hu
    obtain ⟨hzX, hzS⟩ := mem_sdiff.mp hz
    refine ⟨insert z S, insert_subset hzX hs, by rw [card_insert_of_notMem hzS, he],
      mem_insert_of_mem ha, ?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | g
    · refine ⟨p, hp, ?_⟩
      intro t ht
      obtain ⟨hX, heq⟩ := hstay t ht
      exact mem_insert.mpr (or_iff_not_imp_right.mpr fun e => heq (mem_sdiff.mpr ⟨hX, e⟩))
    exact (hr _ g).mono (subset_insert _ _) le_rfl

private structure Forest (G : SimpleGraph V) (X R : Finset V) (d : ℕ) where
  level : V → ℕ
  up : V → V
  cost : ∀ x ∈ layer G X R d, level x ≤ d
  shortest : ∀ x ∈ layer G X R d, ∀ i, x ∈ layer G X R i → level x ≤ i
  attained : ∀ x ∈ layer G X R d, x ∈ layer G X R (level x)
  step : ∀ x ∈ layer G X R d, up x ∈ layer G X R d ∧
    ((x ∈ R ∧ level x = 0 ∧ up x = x) ∨ (G.Adj (up x) x ∧ level (up x) + 1 = level x))

private theorem forest_exists (G : SimpleGraph V) (X R : Finset V) (d : ℕ) :
    Nonempty (Forest G X R d) := by
  classical
  let U := layer G X R d
  have ex (v : V) : ∃ k, v ∈ U → k ≤ d ∧ v ∈ layer G X R k ∧
      ∀ i, v ∈ layer G X R i → k ≤ i := by
    by_cases h : v ∈ U
    · have e : ∃ k, v ∈ layer G X R k := ⟨d, h⟩
      exact ⟨Nat.find e, fun _ =>
        ⟨Nat.find_min' e h, Nat.find_spec e, fun _ g => Nat.find_min' e g⟩⟩
    exact ⟨0, fun g => (h g).elim⟩
  choose l hl using ex
  have parent (v : V) : ∃ w, v ∈ U → w ∈ U ∧
      ((v ∈ R ∧ l v = 0 ∧ w = v) ∨ (G.Adj w v ∧ l w + 1 = l v)) := by
    by_cases h : v ∈ U
    · obtain ⟨hb, he, ho⟩ := hl v h
      obtain ⟨hv, r, hr, p⟩ := mem_layer.mp he
      by_cases g : r = v
      · subst r
        exact ⟨v, fun _ => ⟨h, .inl ⟨hr, Nat.eq_zero_of_le_zero
          (ho 0 (mem_layer.mpr ⟨hv, v, hr, Reach.refl hv⟩)), rfl⟩⟩⟩
      cases eq : l v with
      | zero => rw [eq] at p; exact (g p.zero).elim
      | succ i =>
        rw [eq] at p
        obtain ⟨w, hw, q, adj⟩ := p.prev g
        have h' : w ∈ layer G X R i := mem_layer.mpr ⟨hw, r, hr, q⟩
        have hwU : w ∈ U := layer_mono (by omega : i ≤ d) h'
        obtain ⟨-, h₁, h₂⟩ := hl w hwU
        have := ho _ (layer_covers _ _ _ _ _ h₁ _ hv adj)
        have := h₂ _ h'
        exact ⟨w, fun _ => ⟨hwU, .inr ⟨adj, by omega⟩⟩⟩
    exact ⟨v, fun hv => (h hv).elim⟩
  choose p step using parent
  exact ⟨⟨l, p, fun v hv => (hl v hv).1, fun v hv => (hl v hv).2.2,
    fun v hv => (hl v hv).2.1, step⟩⟩

namespace Forest

private def Above (f : Forest G X R d) (x y : V) : Prop := ∃ k : ℕ, (Forest.up f)^[k] y = x

private theorem self (f : Forest G X R d) (x : V) : f.Above x x := ⟨0, rfl⟩

private theorem trans (f : Forest G X R d) (h : f.Above a b) (g : f.Above b v) : f.Above a v := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨n, rfl⟩ := g
  exact ⟨m + n, iterate_add_apply _ _ _ _⟩

private theorem compare (f : Forest G X R d) (h : f.Above a v) (g : f.Above b v) :
    f.Above a b ∨ f.Above b a := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨n, rfl⟩ := g
  rcases le_total n m with e | e
  · exact .inl ⟨m - n, by rw [← iterate_add_apply, Nat.sub_add_cancel e]⟩
  · exact .inr ⟨n - m, by rw [← iterate_add_apply, Nat.sub_add_cancel e]⟩

private theorem ancestor (f : Forest G X R d) (hv : v ∈ layer G X R d) (h : f.Above a v) :
    a ∈ layer G X R d ∧ (a = v ∨ f.level a < f.level v) := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing v with
  | zero =>
    change v = a at hk
    subst a
    exact ⟨hv, .inl rfl⟩
  | succ k ih =>
    rw [iterate_succ_apply] at hk
    obtain ⟨hw, hstep⟩ := f.step v hv
    obtain ⟨ha, he⟩ := ih hw hk
    refine ⟨ha, ?_⟩
    rcases hstep with ⟨-, -, eq⟩ | ⟨-, lt⟩
    · rwa [eq] at he
    rcases he with rfl | l
    · exact .inr (by omega)
    exact .inr (by omega)

private theorem root (f : Forest G X R d) (hv : v ∈ layer G X R d) : ∃ r ∈ R, f.Above r v := by
  induction v using WellFounded.induction (measure f.level).wf with
  | h v ih =>
    obtain ⟨hw, g⟩ := f.step _ hv
    rcases g with ⟨hr, -, -⟩ | ⟨-, h⟩
    · exact ⟨v, hr, f.self _⟩
    obtain ⟨r, hr, ha⟩ := ih (f.up v) (show f.level (f.up v) < f.level v by omega) hw
    exact ⟨r, hr, f.trans ha ⟨1, rfl⟩⟩

private theorem root_level (f : Forest G X R d) (hv : v ∈ layer G X R d)
    (hr : v ∈ R) : f.level v = 0 := by
  have hx := (mem_layer.mp hv).1
  exact Nat.eq_zero_of_le_zero (f.shortest _ hv _ (mem_layer.mpr ⟨hx, v, hr, Reach.refl hx⟩))

private theorem connect (f : Forest G X R d) (hv : v ∈ layer G X R d) (h : f.Above a v)
    (ok : ∀ x, f.Above a x → f.Above x v → x ∈ A) : Reach G A a v d := by
  apply Reach.mono (X := A) _ Subset.rfl (f.cost v hv)
  obtain ⟨k, hk⟩ := h
  induction k generalizing v with
  | zero =>
    change v = a at hk
    subst a
    exact Reach.refl (ok _ (f.self _) (f.self _))
  | succ k ih =>
    have hvA := ok v ⟨_, hk⟩ (f.self _)
    rw [iterate_succ_apply] at hk
    obtain ⟨hw, g⟩ := f.step _ hv
    have p := ih hw (fun u h1 h2 => ok _ h1 (f.trans h2 ⟨1, rfl⟩)) hk
    rcases g with ⟨-, -, eq⟩ | ⟨adj, he⟩
    · rwa [eq] at p
    rw [← he]
    exact p.step adj hvA

private noncomputable def below (f : Forest G X R d) (T : Finset V) (x : V) : Finset V := by
  classical
  exact T.filter (f.Above x)

private theorem mem_below (f : Forest G X R d) : v ∈ f.below T a ↔ v ∈ T ∧ f.Above a v := by
  classical
  exact mem_filter

private theorem heavy (f : Forest G X R d) (hc : T.card = 4 * L ^ 2)
    (hP : P ⊆ layer G X R d) (hp : ∀ z ∈ P, 2 * L ^ 2 < (f.below T z).card) :
    Thin G X P 2 := by
  classical
  have inj : Set.InjOn f.level (↑P : Set V) := by
    intro x hx y hy eq
    have common : ¬ Disjoint (f.below T x) (f.below T y) := by
      intro dis
      have sub (z) : f.below T z ⊆ T := fun _ h => (f.mem_below.mp h).1
      have h := card_le_card (union_subset (sub x) (sub y))
      rw [card_union_of_disjoint dis] at h
      have := hp x hx
      have := hp y hy
      omega
    obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp common
    rcases f.compare (f.mem_below.mp hv).2 (f.mem_below.mp hv').2 with g | g
    · exact (f.ancestor (hP hy) g).2.resolve_right (by omega)
    exact ((f.ancestor (hP hx) g).2.resolve_right (by omega)).symm
  intro z i
  let F := P.filter fun u => Reach G X z u i
  refine ⟨F, ?_, fun u hu g => mem_filter.mpr ⟨hu, g⟩⟩
  by_cases h : F.Nonempty
  · obtain ⟨w, hw, hm⟩ := F.exists_min_image f.level h
    obtain ⟨hwP, pw⟩ := mem_filter.mp hw
    obtain ⟨-, r, hr, q⟩ := mem_layer.mp (f.attained w (hP hwP))
    have sub : F.image f.level ⊆ Icc (f.level w) (f.level w + i + i) := by
      intro n hn
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hn
      obtain ⟨hvP, pv⟩ := mem_filter.mp hv
      have g := hP hvP
      exact mem_Icc.mpr ⟨hm _ hv, f.shortest _ g _ (mem_layer.mpr
        ⟨(mem_layer.mp g).1, r, hr, (q.trans pw.symm).trans pv⟩)⟩
    have h' := card_le_card sub
    rw [card_image_of_injOn (inj.mono (show (↑F : Set V) ⊆ ↑P from filter_subset _ _)),
      Nat.card_Icc] at h'
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

end Forest

/-- Disjoint rooted sets of equal size with a common bound on their radii. The ambient
set `X` contains both, so each set avoids the other root. -/
def Separate (G : SimpleGraph V) (X : Finset V) (a b : V) (L d : ℕ) : Prop :=
  ∃ A ⊆ X, ∃ B ⊆ X, A.card = L ∧ B.card = L ∧ Rooted G A a d ∧ Rooted G B b d ∧ Disjoint A B

/-- Reversing the two roots preserves separation. -/
theorem Separate.symm (h : Separate G X a b L d) : Separate G X b a L d := by
  obtain ⟨A, hA, B, hB, e, g, u, v, j⟩ := h
  exact ⟨B, hB, A, hA, g, e, v, u, j.symm⟩

namespace Forest

variable [DecidableEq V]

private theorem retain (f : Forest G X {a, b} d) (ht : T ⊆ layer G X {a, b} d)
    (hc : T.card = 4 * L ^ 2)
    (hl : 0 < L) (ha : ∀ z ∈ T, f.Above a z) (hQ : B ⊆ X)
    (hr : Rooted G B b (3 * (d + 1))) (large : L ≤ B.card)
    (hcost : ∃ W : Finset V, W.card ≤ 3 * L ^ 2 ∧ ∀ w ∈ B, f.below T w ⊆ W) :
    Separate G X a b L (3 * (d + 1)) := by
  obtain ⟨W, hw, hit⟩ := hcost
  have big : L ≤ (T \ W).card := by
    have h₀ := card_le_card_sdiff_add_card (s := T) (t := W)
    have := Nat.le_self_pow (by decide : 2 ≠ 0) L
    omega
  have paths (v : V) (hv : v ∈ T \ W) : Reach G (X \ B) a v d := by
    obtain ⟨hvT, hvW⟩ := mem_sdiff.mp hv
    apply f.connect (ht hvT) (ha v hvT)
    intro x _ hx
    exact mem_sdiff.mpr ⟨(mem_layer.mp (f.ancestor (ht hvT) hx).1).1,
      fun g => hvW (hit x g (f.mem_below.mpr ⟨hvT, hx⟩))⟩
  obtain ⟨v, hv⟩ := card_pos.mp (hl.trans_le big)
  obtain ⟨p, -, hs⟩ := paths v hv
  have hroot := rooted_layer G (hs a p.start_mem_support) d
  have sub : T \ W ⊆ layer G (X \ B) {a} d := by
    intro w hw
    have h := paths w hw
    obtain ⟨q, -, sq⟩ := paths w hw
    exact mem_layer.mpr ⟨sq w q.end_mem_support, a, by simp, h⟩
  obtain ⟨A, hA, e, hx, hA'⟩ := hroot.trim hl (big.trans (card_le_card sub))
  obtain ⟨B', hB, e', hB'⟩ := hr.trim hl large
  have hsub : A ⊆ X \ B := fun _ h => (mem_layer.mp (hA h)).1
  exact ⟨A, hsub.trans sdiff_subset, B', hB.trans hQ, e, e',
    ⟨hx, fun u g => (hA' u g).mono Subset.rfl (by omega)⟩, hB',
    Finset.disjoint_left.mpr fun _ h g => (mem_sdiff.mp (hsub h)).2 (hB g)⟩

private theorem separate (f : Forest G X {a, b} d) (ht : T ⊆ layer G X {a, b} d)
    (hc : T.card = 4 * L ^ 2)
    (hl : 0 < L) (ha : ∀ z ∈ T, f.Above a z) (hB : B ⊆ X) (hr : Rooted G B b (d + 1))
    (hb : B.card = L) (hp : ∀ z ∈ B, (f.below T z).card ≤ 2 * L ^ 2) :
    Separate G X a b L (3 * (d + 1)) := by
  classical
  let Q := B.filter fun x => (f.below T x).card < L
  let W := Q.biUnion (f.below T)
  have cost : W.card ≤ L ^ 2 := by
    have hc' : Q.card ≤ L := (card_filter_le _ _).trans hb.le
    rw [sq]
    exact (card_biUnion_le_card_mul Q _ L (fun x g => (mem_filter.mp g).2.le)).trans
      (Nat.mul_le_mul_right _ hc')
  have paid (x : V) (hx : x ∈ Q) : f.below T x ⊆ W :=
    fun _ g => mem_biUnion.mpr ⟨_, hx, g⟩
  by_cases h : B ⊆ Q
  · exact f.retain ht hc hl ha hB ⟨hr.1, fun u hu => (hr.2 u hu).mono Subset.rfl (by omega)⟩
      hb.ge ⟨W, by omega, fun x hx => paid x (h hx)⟩
  obtain ⟨v, hv, hv'⟩ := not_subset.mp h
  have hit : ¬Disjoint (layer G B {b} (d + 1)) (B \ Q) := Finset.not_disjoint_iff.mpr
    ⟨v, mem_layer.mpr ⟨hv, b, by simp, hr.2 _ hv⟩, mem_sdiff.mpr ⟨hv, hv'⟩⟩
  obtain ⟨r, hr', z, hz, p, lp, sp, -⟩ := first_hit hit
  have eq := mem_singleton.mp hr'
  subst b
  obtain ⟨hzB, hzQ⟩ := mem_sdiff.mp hz
  have big : L ≤ (f.below T z).card := le_of_not_gt fun g => hzQ (mem_filter.mpr ⟨hzB, g⟩)
  let U := layer G X {a, r} d
  let S := p.support.toFinset ∪ f.below U z
  have sub : S ⊆ X := by
    apply union_subset
    · exact fun u g => hB (sp u (List.mem_toFinset.mp g)).1
    exact fun _ g => (mem_layer.mp (f.mem_below.mp g).1).1
  have few : ∃ J : Finset V, J.card ≤ 3 * L ^ 2 ∧ ∀ w ∈ S, f.below T w ⊆ J := by
    refine ⟨W ∪ f.below T z, (card_union_le _ _).trans (by have := hp _ hzB; omega), ?_⟩
    intro w hw t hwt
    obtain ⟨htT, g⟩ := f.mem_below.mp hwt
    by_cases e : w ∈ Q
    · exact mem_union_left _ (paid w e hwt)
    have az : f.Above z w := by
      rcases mem_union.mp hw with hw | hw
      · obtain ⟨hwB, eq⟩ := sp _ (List.mem_toFinset.mp hw)
        rw [eq (mem_sdiff.mpr ⟨hwB, e⟩)]
        exact f.self _
      exact (f.mem_below.mp hw).2
    exact mem_union_right _ (f.mem_below.mpr ⟨htT, f.trans az g⟩)
  have size : L ≤ S.card := by
    apply big.trans
    exact card_le_card (fun _ g => mem_union_right _ (f.mem_below.mpr
      ⟨ht (f.mem_below.mp g).1, (f.mem_below.mp g).2⟩))
  have inS (x) (hx : x ∈ p.support) : x ∈ S := mem_union_left _ (List.mem_toFinset.mpr hx)
  refine f.retain ht hc hl ha sub ⟨inS _ p.start_mem_support, ?_⟩ size few
  intro w hw
  rcases mem_union.mp hw with hw | hw
  · have g := List.mem_toFinset.mp hw
    have idx := List.idxOf_lt_length_of_mem g
    rw [Walk.length_support] at idx
    exact ⟨p.takeUntil _ g, by rw [Walk.length_takeUntil]; omega,
      fun u hu => inS u (p.support_takeUntil_subset_support g hu)⟩
  obtain ⟨hwU, g⟩ := f.mem_below.mp hw
  have toZ : Reach G S r z (d + 1) := ⟨p, lp, inS⟩
  have toW : Reach G S z w d := f.connect hwU g fun _ h₁ h₂ =>
    mem_union_right _ (f.mem_below.mpr ⟨(f.ancestor hwU h₂).1, h₁⟩)
  exact (toZ.trans toW).mono Subset.rfl (by omega)

end Forest

variable [DecidableEq V]

private theorem protect (f : Forest G X {a, b} d) (hne : a ≠ b) (hl : 0 < L)
    (gt : 4 * L ^ 2 ≤ (f.below (layer G X {a, b} d) a).card) :
    ∃ P ⊆ layer G X {a, b} d, b ∉ P ∧ Thin G X P 2 ∧
      ∀ B ⊆ X, Rooted G B b (d + 1) → B.card = L → Disjoint B P →
        Separate G X a b L (3 * (d + 1)) := by
  let U := layer G X {a, b} d
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq gt
  have ht : T ⊆ U := fun _ h => (f.mem_below.mp (hT h)).1
  have ha (z) (hz : z ∈ T) := (f.mem_below.mp (hT hz)).2
  let P := U.filter fun v => 2 * L ^ 2 < (f.below T v).card
  have hp : P ⊆ U := filter_subset _ _
  refine ⟨P, hp, ?_, f.heavy hc hp (fun z h => (mem_filter.mp h).2), ?_⟩
  · intro g
    obtain ⟨bU, big⟩ := mem_filter.mp g
    obtain ⟨z, hz⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
    obtain ⟨hzT, ab⟩ := f.mem_below.mp hz
    have aa := ha z hzT
    have la := f.root_level (f.ancestor (ht hzT) aa).1 (by simp)
    have lb := f.root_level bU (by simp)
    rcases f.compare aa ab with g | g
    · exact hne ((f.ancestor bU g).2.resolve_right (by omega))
    exact hne ((f.ancestor (f.ancestor (ht hzT) aa).1 g).2.resolve_right (by omega)).symm
  · intro B hB hr hb hd
    apply f.separate ht hc hl ha hB hr hb
    intro z hz
    by_contra! h
    obtain ⟨v, hv⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
    obtain ⟨hvT, above⟩ := f.mem_below.mp hv
    exact Finset.disjoint_left.mp hd hz (mem_filter.mpr ⟨(f.ancestor (ht hvT) above).1, h⟩)

/-- For distinct sources and `L > 0`, if the radius-`d` ball in `X` has at least `8L²`
vertices, one source admits a protected subset of that ball, thin in `X` with constant two
and missing the other source. Any rooted set in `X` of size `L` and radius `d+1` at that
other source avoiding the protected set yields separation at size `L` and radius `3(d+1)`. -/
theorem protect_one (hne : a ≠ b) (hl : 0 < L)
    (h : 8 * L ^ 2 ≤ (layer G X {a, b} d).card) :
    ∃ x y, ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧ ∃ P ⊆ layer G X {a, b} d,
      y ∉ P ∧ Thin G X P 2 ∧ ∀ B ⊆ X, Rooted G B y (d + 1) → B.card = L → Disjoint B P →
        Separate G X x y L (3 * (d + 1)) := by
  obtain ⟨f⟩ := forest_exists G X {a, b} d
  let U := layer G X {a, b} d
  have sub : U ⊆ f.below U a ∪ f.below U b := by
    intro v hv
    obtain ⟨r, hr, g⟩ := f.root hv
    rw [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact mem_union_left _ (f.mem_below.mpr ⟨hv, g⟩)
    exact mem_union_right _ (f.mem_below.mpr ⟨hv, g⟩)
  have count := (h.trans (card_le_card sub)).trans (card_union_le _ _)
  by_cases gt : 4 * L ^ 2 ≤ (f.below U a).card
  · exact ⟨a, b, .inl ⟨rfl, rfl⟩, protect f hne hl gt⟩
  have gt' : 4 * L ^ 2 ≤ (f.below U b).card := by omega
  refine ⟨b, a, .inr ⟨rfl, rfl⟩, ?_⟩
  unfold U at gt'
  have eq : ({a, b} : Finset V) = {b, a} := by ext; simp [or_comm]
  clear gt count sub
  revert f
  rw [eq]
  intro f gt'
  exact protect f hne.symm hl gt'

end MathlibExt.GraphTheory.PowerCycle
