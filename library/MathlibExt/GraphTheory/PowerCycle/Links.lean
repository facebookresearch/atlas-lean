/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PowerCycle.Arms

/-!
# Joining private arms

Reserve all unused cycles, but use the *union* of the unused arms as the target of a
link. Trimming the link therefore leaves the other arms free. Only the vertices of the
actual link and the next cycle are added to the used set.
-/

@[expose] public section

-- The arm sizes are powers with exponent 1000.
set_option exponentiation.threshold 2000

open Finset SimpleGraph

namespace MathlibExt.GraphTheory.PowerCycle

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {X F Q A B M : Finset V}
  {x z u v : V} {y n k N D : ℕ} {e : ℝ}

/-- A rooted arm with the root removed from its available vertices `A`. Reinserting the
root gives radius at most `4y^30`. Its size including the root is `n` for positive `n`. -/
structure Arm (G : SimpleGraph V) (X : Finset V) (y : ℕ) (x : V) (A : Finset V) (n : ℕ) : Prop where
  sub : A ⊆ X
  out : x ∉ A
  size : A.card = n - 1
  rooted : Rooted G (insert x A) x (4 * y ^ 30)

namespace Device

variable (g : Device G X y)

/-- The incoming arm without its root. -/
def incoming := g.A.erase g.a

/-- The outgoing arm without its root. -/
def outgoing := g.B.erase g.b

/-- The two available sets, neither including its root. -/
def tips := g.incoming ∪ g.outgoing

/-- The cycle reservation and both arms. -/
def body := g.C ∪ g.tips

/-- The orientation with reversed switch and interchanged arms. -/
def flip : Device G X y :=
  ⟨g.b, g.a, g.k, g.C, g.B, g.A, g.switch.symm, g.cost, g.small, g.cycle, g.right, g.left,
    g.last, g.first, g.sizeB, g.sizeA, g.dis.symm, g.meetB, g.meetA⟩

/-- The initial arm, with its root removed, satisfies the linkage conditions. -/
theorem enter : Arm G X y g.a g.incoming (y ^ 1000) := by
  refine ⟨(erase_subset _ _).trans g.left, notMem_erase _ _, ?_, ?_⟩
  · rw [incoming, card_erase_of_mem g.first.1, g.sizeA]
  · rw [incoming, insert_erase g.first.1]; exact g.first

/-- The final arm, with its root removed, satisfies the linkage conditions. -/
theorem leave : Arm G X y g.b g.outgoing (y ^ 1000) := g.flip.enter

/-- The two available sets are disjoint. -/
theorem apart : Disjoint g.incoming g.outgoing :=
  g.dis.mono (erase_subset _ _) (erase_subset _ _)

/-- Neither available set meets the reserved cycle vertices. -/
theorem clear : Disjoint g.tips g.C := by
  apply Finset.disjoint_left.mpr
  intro u hu hc
  rcases mem_union.mp hu with h | h
  · exact (mem_erase.mp h).1 (g.meetA _ (mem_erase.mp h).2 hc)
  · exact (mem_erase.mp h).1 (g.meetB _ (mem_erase.mp h).2 hc)

private theorem orient (hv : v ∈ g.tips) :
    ∃ h : Device G X y, h.body = g.body ∧ h.tips = g.tips ∧ v ∈ h.incoming := by
  rcases mem_union.mp hv with h | h
  · exact ⟨g, rfl, rfl, h⟩
  · have he : g.flip.tips = g.tips := union_comm _ _
    exact ⟨g.flip, by rw [body, he]; rfl, he, h⟩

end Device

variable {S : Finset (Device G X y)}

/-- A family of pairwise disjoint unvisited devices avoiding all vertices in `F`. -/
structure Fresh (S : Finset (Device G X y)) (F : Finset V) : Prop where
  pair : ∀ g ∈ S, ∀ h ∈ S, g ≠ h → Disjoint g.body h.body
  free : ∀ g ∈ S, Disjoint g.body F

/-- The unused devices are pairwise disjoint and avoid the used vertices `F`, the
protected arm `Q`, and the outgoing arm `A`. These three sets are mutually disjoint. -/
structure Layout (S : Finset (Device G X y)) (F Q A : Finset V) : Prop where
  fresh : Fresh S (F ∪ Q ∪ A)
  fq : Disjoint F Q
  fa : Disjoint F A
  qa : Disjoint Q A

/-- At a minimum-order violation with a scale, `X` contains `y^250` pairwise disjoint
devices. -/
theorem Minimal.family (h : Minimal G X N D e) (s : Scale N X.card D e) :
    ∃ S : Finset (Device G X s.y), S.card = s.y ^ 250 ∧ Fresh S ∅ := by
  classical
  have hy := s.big
  have hp : 0 < s.y := by omega
  have cost (g : Device G X s.y) : g.body.card ≤ 3 * s.y ^ 1000 := by
    have h₁ := g.small.trans (Nat.pow_le_pow_right hp (by decide : 10 ≤ 1000))
    have h₂ := (card_union_le g.incoming g.outgoing)
    rw [g.enter.size, g.leave.size] at h₂
    exact (card_union_le g.C g.tips).trans (by unfold Device.tips; omega)
  suffices ∀ i ≤ s.y ^ 250, ∃ S : Finset (Device G X s.y), S.card = i ∧ Fresh S ∅ from
    this _ le_rfl
  intro i hi
  induction i with
  | zero => exact ⟨∅, rfl, by constructor <;> simp⟩
  | succ i ih =>
    obtain ⟨S, hs, fresh⟩ := ih (by omega)
    let H := S.biUnion Device.body
    have hH : H.card ≤ s.y ^ 2000 := by
      apply (card_biUnion_le_card_mul _ _ _ (fun g _ => cost g)).trans
      rw [hs, ← mul_assoc]
      apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_succ_le hi) (by omega : 3 ≤ s.y))
        le_rfl).trans
      rw [← pow_succ, ← pow_add]
      exact Nat.pow_le_pow_right hp (by decide)
    obtain ⟨g⟩ := h.device s hH
    let p : Device G X s.y := ⟨g.a, g.b, g.k, g.C, g.A, g.B, g.switch, g.cost, g.small,
      g.cycle.trans sdiff_subset, g.left.trans sdiff_subset, g.right.trans sdiff_subset,
      g.first, g.last, g.sizeA, g.sizeB, g.dis, g.meetA, g.meetB⟩
    have sub : p.body ⊆ X \ H := union_subset g.cycle (union_subset g.enter.sub g.leave.sub)
    have dis (q) (hq : q ∈ S) : Disjoint p.body q.body := Finset.disjoint_left.mpr
      fun _ hx hy => (mem_sdiff.mp (sub hx)).2 (mem_biUnion.mpr ⟨_, hq, hy⟩)
    have ne : p ∉ S := by
      intro hh
      have g : p.a ∈ p.body := mem_union_left _ p.switch.left
      exact Finset.disjoint_left.mp (dis _ hh) g g
    refine ⟨insert p S, by rw [card_insert_of_notMem ne, hs], ?_, fun _ _ => by simp⟩
    intro u hu v hv hne
    rcases mem_insert.mp hu with rfl | h₁ <;> rcases mem_insert.mp hv with rfl | h₂
    · exact (hne rfl).elim
    · exact dis _ h₂
    · exact (dis _ h₁).symm
    exact fresh.pair u h₁ v h₂ hne

private theorem Arm.route (ha : Arm G X y x A n) (hu : u ∈ A) :
    ∃ i ≤ 4 * y ^ 30, Piece G (A.erase u) x u i := by
  have ne : x ≠ u := fun eq => ha.out (eq.symm ▸ hu)
  obtain ⟨i, hi, g⟩ := (ha.rooted.2 u (mem_insert_of_mem hu)).piece ne
  refine ⟨i, hi, g.mono ?_⟩
  intro w hw
  simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase] at hw ⊢
  tauto

/-- Given two arms with disjoint available sets `A` and `B` and a middle piece of cost
at most `y^10` between them with reservation `M` disjoint from both, there is a piece
between the roots of positive length at most `8y^30 + y^10`. Its reservation in `A ∪ B ∪ M`
has size at most its length. -/
theorem join_arms {m : ℕ} (ha : Arm G X y x A n) (hb : Arm G X y z B m)
    (hu : u ∈ A) (hv : v ∈ B) (hd : Disjoint A B) (hm : Disjoint M (A ∪ B))
    (p : Piece G M u v k) (hk : k ≤ y ^ 10) :
    ∃ L ⊆ A ∪ B ∪ M, ∃ i ≤ 4 * y ^ 30 + y ^ 10 + 4 * y ^ 30,
      0 < i ∧ L.card ≤ i ∧ Piece G L x z i := by
  obtain ⟨i, hi, f⟩ := ha.route hu
  obtain ⟨j, hj, g⟩ := hb.route hv
  obtain ⟨d₁, d₂⟩ := Finset.disjoint_union_right.mp hm
  have q : Piece G (A ∪ M) x v (i + k) := f.join p (d₁.symm.mono_left (erase_subset _ _))
    (notMem_erase _ _) (Finset.disjoint_right.mp d₁ hu)
    ((erase_subset _ _).trans subset_union_left) subset_union_right (mem_union_left _ hu)
  have d := Finset.disjoint_union_left.mpr ⟨hd, d₂⟩
  have chain : Piece G (A ∪ B ∪ M) x z (i + k + j) := q.join g.symm
    (d.mono_right (erase_subset _ _)) (Finset.disjoint_right.mp d hv) (notMem_erase _ _)
    (union_subset_union subset_union_left Subset.rfl)
    ((erase_subset _ _).trans (subset_union_right.trans subset_union_left))
    (mem_union_left _ (mem_union_right _ hv))
  obtain ⟨l, hl, he, hn, hs⟩ := chain
  refine ⟨l.toFinset, fun _ g => hs _ (List.mem_toFinset.mp g), _, by omega, by omega,
    l.toFinset_card_le.trans (by omega), l, hl, he, hn, fun _ g => List.mem_toFinset.mpr g⟩

private theorem Layout.select (l : Layout S F Q A) (hv : v ∈ S.biUnion Device.tips) :
    ∃ (g : Device G X y) (T : Finset (Device G X y)), T.card + 1 = S.card ∧
      v ∈ g.incoming ∧ Disjoint g.body (F ∪ Q ∪ A) ∧ g.body ⊆ S.biUnion Device.body ∧
      g.tips ⊆ S.biUnion Device.tips ∧ T ⊆ S ∧ ∀ h ∈ T, Disjoint h.body g.body := by
  classical
  obtain ⟨p, hp, hu⟩ := mem_biUnion.mp hv
  obtain ⟨g, he, et, hg⟩ := p.orient hu
  refine ⟨g, S.erase p, card_erase_add_one hp, hg, he.symm ▸ l.fresh.free p hp,
    he.symm ▸ subset_biUnion_of_mem Device.body hp,
    et.symm ▸ subset_biUnion_of_mem Device.tips hp, erase_subset _ _, ?_⟩
  intro h hh
  rw [he]
  exact l.fresh.pair h (mem_erase.mp hh).2 p hp (mem_erase.mp hh).1

/-- At a minimum-order violation with scale `y`, take a layout with `1 ≤ |S| ≤ y^250`,
`|F| ≤ 2 y^250 y^60`, `|Q| ≤ y^700` and an outgoing arm of size `y^1000` including its
root. There is a positive link to a device whose cost including its short arc is at most
`y^60`. Its reservation has size at most the link length, misses `F`, and together with
`F` misses the new cycle. Adding both reservations to `F` leaves a layout with `Q`, the
new outgoing arm and one fewer device. -/
theorem Minimal.extend_link (h : Minimal G X N D e) (s : Scale N X.card D e)
    {S : Finset (Device G X s.y)} (l : Layout S F Q A) (ha : Arm G X s.y x A (s.y ^ 1000))
    (hf : F.card ≤ 2 * s.y ^ 250 * s.y ^ 60) (hq : Q.card ≤ s.y ^ 700)
    (hs : S.card ≤ s.y ^ 250) (hne : S.Nonempty) :
    ∃ (g : Device G X s.y) (T : Finset (Device G X s.y)) (L : Finset V) (i : ℕ),
      T.card + 1 = S.card ∧ 0 < i ∧ i + g.k ≤ s.y ^ 60 ∧ L.card ≤ i ∧
      Piece G L x g.a i ∧ Disjoint F L ∧ Disjoint (F ∪ L) g.C ∧
      Layout T (F ∪ L ∪ g.C) Q g.outgoing := by
  let W := S.biUnion Device.body
  let Y := S.biUnion Device.tips
  let Z := W \ Y
  let F' := F ∪ Q ∪ Z
  have hy := s.big
  have hp : 0 < s.y := by omega
  have h10 := Nat.pow_le_pow_right hp (by decide : 10 ≤ 60)
  have hZ : Z.card ≤ s.y ^ 250 * s.y ^ 60 := by
    have sub : Z ⊆ S.biUnion Device.C := by
      intro z hz
      obtain ⟨hW, hY⟩ := mem_sdiff.mp hz
      obtain ⟨p, hp, g⟩ := mem_biUnion.mp hW
      exact mem_biUnion.mpr ⟨p, hp, (mem_union.mp g).resolve_right
        (fun f => hY (mem_biUnion.mpr ⟨_, hp, f⟩))⟩
    exact (card_le_card sub).trans ((card_biUnion_le_card_mul S _ _
      (fun p _ => p.small.trans h10)).trans (Nat.mul_le_mul_right _ hs))
  have budget : (F'.card : ℝ) ≤ s.c * ((s.y ^ 1000 - 1 : ℕ) : ℝ) ^ e / 2 := by
    apply le_trans _ s.budgets.1
    apply Nat.cast_le.mpr
    have := card_union_le F Q
    have := card_union_le (F ∪ Q) Z
    rw [mul_assoc 2] at hf
    rw [mul_assoc 10]
    unfold F'
    omega
  have fresh : Disjoint W (F ∪ Q ∪ A) :=
    (Finset.disjoint_biUnion_left S Device.body _).mpr l.fresh.free
  obtain ⟨d₁, d₂⟩ := Finset.disjoint_union_right.mp fresh
  have yW : Y ⊆ W := by
    intro w hw
    obtain ⟨g, hg, hu⟩ := mem_biUnion.mp hw
    exact mem_biUnion.mpr ⟨g, hg, mem_union_right _ hu⟩
  have hA : A ⊆ X \ F' := by
    intro v hv
    have d := Finset.disjoint_union_left.mpr ⟨l.fa, l.qa⟩
    exact mem_sdiff.mpr ⟨ha.sub hv, fun h => (mem_union.mp h).elim
      (Finset.disjoint_right.mp d hv) (fun g => Finset.disjoint_right.mp d₂ hv (mem_sdiff.mp g).1)⟩
  have hY : Y ⊆ X \ F' := by
    intro v hv
    obtain ⟨g, hg, hu⟩ := mem_biUnion.mp hv
    exact mem_sdiff.mpr ⟨union_subset g.enter.sub g.leave.sub hu, fun h =>
      (mem_union.mp h).elim (Finset.disjoint_left.mp d₁ (yW hv)) (fun t => (mem_sdiff.mp t).2 hv)⟩
  have pos : 0 < s.y ^ 1000 - 1 := by
    have := Nat.le_self_pow (by decide : 1000 ≠ 0) s.y
    omega
  obtain ⟨p, hmem⟩ := hne
  have py : p.incoming ⊆ Y := subset_union_left.trans (subset_biUnion_of_mem Device.tips hmem)
  obtain ⟨u, hu, v, hv, k, hk, mid⟩ := h.link s pos ha.size.ge
    (p.enter.size.ge.trans (card_le_card py)) hA hY (d₂.symm.mono_right yW) budget
  obtain ⟨g, T, count, arrive, far, hg, hg', sub, other⟩ := l.select hv
  let M := (X \ F') \ (A ∪ Y)
  have mdis : Disjoint M (F ∪ Q ∪ W) := by
    apply Finset.disjoint_left.mpr
    intro w hw g
    obtain ⟨hw', ha'⟩ := mem_sdiff.mp hw
    apply (mem_sdiff.mp hw').2
    rcases mem_union.mp g with g | g
    · exact mem_union_left _ g
    exact mem_union_right _ (mem_sdiff.mpr ⟨g, fun q => ha' (mem_union_right _ q)⟩)
  have gi : g.incoming ⊆ W := subset_union_left.trans (subset_union_right.trans hg)
  have go : g.outgoing ⊆ W := subset_union_right.trans (subset_union_right.trans hg)
  have gc : g.C ⊆ W := subset_union_left.trans hg
  have mi : Disjoint M (A ∪ g.incoming) := Finset.disjoint_left.mpr fun _ f q =>
    (mem_sdiff.mp f).2 (union_subset_union Subset.rfl (subset_union_left.trans hg') q)
  obtain ⟨L, hL, i, hi, hi', card, route⟩ := join_arms ha g.enter hu arrive
    (d₂.symm.mono_right gi) mi mid hk
  have cost : i + g.k ≤ s.y ^ 60 := by
    have bound := Nat.mul_le_mul_left (s.y ^ 30) (by omega : 10 ≤ s.y)
    rw [← pow_succ] at bound
    have := bound.trans (Nat.pow_le_pow_right hp (by decide : 31 ≤ 60))
    have := Nat.pow_le_pow_right hp (by decide : 10 ≤ 30)
    have := g.cost
    omega
  obtain ⟨mq, mw⟩ := Finset.disjoint_union_right.mp mdis
  have fql : Disjoint L (F ∪ Q) := (Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨l.fa.symm, l.qa.symm⟩,
      d₁.mono_left gi⟩, mq⟩).mono_left hL
  have lc : Disjoint L g.C := (Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨d₂.symm.mono_right gc, g.clear.mono_left subset_union_left⟩,
      mw.mono_right gc⟩).mono_left hL
  have lo : Disjoint L g.outgoing := (Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨d₂.symm.mono_right go, g.apart⟩,
      mw.mono_right go⟩).mono_left hL
  obtain ⟨lf, lq⟩ := Finset.disjoint_union_right.mp fql
  obtain ⟨cf, cq⟩ := Finset.disjoint_union_right.mp (d₁.mono_left gc)
  obtain ⟨of', oq⟩ := Finset.disjoint_union_right.mp (d₁.mono_left go)
  refine ⟨g, T, L, i, count, hi', cost, card, route, lf.symm,
    Finset.disjoint_union_left.mpr ⟨cf.symm, lc⟩, ⟨⟨?_, ?_⟩, ?_, ?_, oq.symm⟩⟩
  · exact fun r hr w hw => l.fresh.pair r (sub hr) w (sub hw)
  · intro r hr
    have rW : r.body ⊆ W := subset_biUnion_of_mem _ (sub hr)
    obtain ⟨rf, rq⟩ := Finset.disjoint_union_right.mp (d₁.mono_left rW)
    have rg := other r hr
    have rl : Disjoint r.body L := (Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨d₂.mono_left rW,
        rg.mono_right (subset_union_left.trans subset_union_right)⟩,
        mw.symm.mono_left rW⟩).mono_right hL
    simp only [Finset.disjoint_union_right]
    exact ⟨⟨⟨⟨rf, rl⟩, rg.mono_right subset_union_left⟩, rq⟩,
      rg.mono_right (subset_union_right.trans subset_union_right)⟩
  · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨l.fq, lq⟩, cq⟩
  · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨of'.symm, lo⟩,
      g.clear.symm.mono_right subset_union_right⟩

end MathlibExt.GraphTheory.PowerCycle
