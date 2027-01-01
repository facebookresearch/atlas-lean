/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Virtual

/-!
# The cut invariant for an unrestricted walk

Test the bridge from upper index `i+1` to lower index `j`. A crossing edge must lie
on opposite sides of this bridge. The secant signs exclude a crossing within either
row. The two remaining possibilities are mutually exclusive. No assumption about
retention of edges common to the two endpoint triangulations is needed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Lens

open Internal.Geometry
open Cslib.Algorithms.Lean.Geometry (Straddles)

variable {I : Instance} {m : ℕ} (L : Lens I m)

/-- Every edge crossing a bridge between genuine points has two labeled endpoints,
at least one of genuine rank. -/
def Free (G : Graph I) : Prop := ∀ a b x y, L.row true a → L.row false b →
  L.RealRank a → L.RealRank b → G.Adj x y → Crosses (pts I) a b x y →
  (∃ r, L.row r x) ∧ (∃ r, L.row r y) ∧ (L.RealRank x ∨ L.RealRank y)

/-- A bridge goes from the upper prefix to the lower suffix at this cut. -/
def Plus (G : Graph I) (k : Fin m × Fin m) : Prop :=
  ∃ a d, G.Adj a d ∧ L.Bridge a d ∧ L.rank a ≤ k.1.val ∧ (k.2.val : ℤ) < L.rank d

/-- A bridge goes from the upper suffix to the lower prefix at this cut. -/
def Minus (G : Graph I) (k : Fin m × Fin m) : Prop :=
  ∃ c b, G.Adj c b ∧ L.Bridge c b ∧ (k.1.val : ℤ) < L.rank c ∧ L.rank b ≤ k.2.val

variable {L} {G H : Graph I} {a b x y : Fin I.1} {k : Fin m × Fin m}

private theorem order_sign (ho : L.Ordered) (ha : L.row true a) (hb : L.row false b)
    (hua : L.RealRank a) (hub : L.RealRank b) {r : Bool} (hx : L.row r x) :
    (Orient (pts I) a b x < 0 → L.rank x < L.rank (if r then a else b)) ∧
    (0 < Orient (pts I) a b x → L.rank (if r then a else b) < L.rank x) := by
  cases r
  · change (_ → L.rank x < L.rank b) ∧ (_ → L.rank b < L.rank x)
    rcases lt_trichotomy (L.rank x) (L.rank b) with h | h | h
    · have h₁ : 0 < Orient (pts I) x b a := ho.across false _ _ _ hx hb ha h (.inl hua)
      rw [orient_swap_ab, orient_cyclic (pts I) a b x] at h₁
      exact ⟨fun _ => h, fun he => (not_lt_of_ge he.le (neg_pos.mp h₁)).elim⟩
    · have he := L.unique _ b x hb hx hub.1 hub.2 h.symm
      subst x
      simp [orient_self_mid]
    · have h₁ : 0 < Orient (pts I) b x a := ho.across false _ _ _ hb hx ha h (.inl hua)
      rw [orient_cyclic (pts I) a b x] at h₁
      exact ⟨fun he => (not_lt_of_ge h₁.le he).elim, fun _ => h⟩
  · change (_ → L.rank x < L.rank a) ∧ (_ → L.rank a < L.rank x)
    rcases lt_trichotomy (L.rank x) (L.rank a) with h | h | h
    · have h₁ : Orient (pts I) x a b < 0 := ho.across true _ _ _ hx ha hb h (.inl hub)
      rw [← orient_cyclic (pts I) x a b] at h₁
      exact ⟨fun _ => h, fun he => (not_lt_of_ge he.le h₁).elim⟩
    · have he := L.unique _ a x ha hx hua.1 hua.2 h.symm
      subst x
      simp [orient_self_right]
    · have h₁ : Orient (pts I) a x b < 0 := ho.across true _ _ _ ha hx hb h (.inl hub)
      rw [orient_swap_bc] at h₁
      exact ⟨fun he => (not_lt_of_ge (neg_neg_iff_pos.mp h₁).le he).elim, fun _ => h⟩

private theorem different (ho : L.Ordered) (ha : L.row true a) (hb : L.row false b)
    (hua : L.RealRank a) (hub : L.RealRank b) {r : Bool} (hx : L.row r x) (hy : L.row r y)
    (hl : Orient (pts I) a b x < 0) (hr : 0 < Orient (pts I) a b y)
    (hs : Straddles (Orient (pts I) x y a) (Orient (pts I) x y b)) : False := by
  have hx' := (order_sign ho ha hb hua hub hx).1 hl
  have hy' := (order_sign ho ha hb hua hub hy).2 hr
  cases r
  · have h₁ : 0 < Orient (pts I) x y a :=
      ho.across false _ _ _ hx hy ha (hx'.trans hy') (.inl hua)
    have h₂ : 0 < Orient (pts I) x y b := ho.between false _ _ _ hx hy hb hx' hy'
    exact hs.elim (fun h => h₂.not_ge h.2.le) (fun h => h₁.not_ge h.1.le)
  · have h₁ : Orient (pts I) x y a < 0 := ho.between true _ _ _ hx hy ha hx' hy'
    have h₂ : Orient (pts I) x y b < 0 :=
      ho.across true _ _ _ hx hy hb (hx'.trans hy') (.inl hub)
    exact hs.elim (fun h => h₁.not_ge h.1.le) (fun h => h₂.not_ge h.2.le)

private theorem witness (ho : L.Ordered) (ha : L.row true a) (hb : L.row false b)
    (hu : L.rank a = (k.1.val : ℤ) + 1) (hv : L.rank b = k.2.val)
    (hf : L.Free G) (he : G.Adj x y) (hc : Crosses (pts I) a b x y)
    (hl : Orient (pts I) a b x < 0) (hr : 0 < Orient (pts I) a b y) :
    L.Plus G k ∨ L.Minus G k := by
  have hua : L.RealRank a := by unfold RealRank; omega
  have hub : L.RealRank b := by unfold RealRank; omega
  obtain ⟨⟨r,hx⟩, ⟨s,hy⟩, hreal⟩ := hf _ _ _ _ ha hb hua hub he hc
  have hx' := (order_sign ho ha hb hua hub hx).1 hl
  have hy' := (order_sign ho ha hb hua hub hy).2 hr
  cases r <;> cases s
  · exact (different ho ha hb hua hub hx hy hl hr hc.1).elim
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx' hy'
    exact .inr ⟨y, x, he.symm, ⟨hy, hx, hreal.symm⟩, by omega, by omega⟩
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx' hy'
    exact .inl ⟨x, y, he, ⟨hx, hy, hreal⟩, by omega, by omega⟩
  · exact (different ho ha hb hua hub hx hy hl hr hc.1).elim

/-- In an ordered lens, each cut of a free triangulation in general position has a witness
of one sign. -/
theorem total (gp : GeneralPosition (pts I)) (ho : L.Ordered) (hg : IsTriangulation I G)
    (hf : L.Free G) (k : Fin m × Fin m) : L.Plus G k ∨ L.Minus G k := by
  let a := L.atRow true k.1.succ
  let b := L.atRow false k.2.castSucc
  have ha : L.row true a := L.label _ _
  have hb : L.row false b := L.label _ _
  have hu : L.rank a = (k.1.val : ℤ) + 1 := by simp [a, L.index]
  have hv : L.rank b = k.2.val := L.index _ _
  by_cases he : G.Adj a b
  · exact .inr ⟨a, b, he, ⟨ha, hb, .inl (by unfold RealRank; omega)⟩, by omega, hv.le⟩
  have hne : a ≠ b := fun h => L.apart _ (h ▸ ha) hb
  obtain ⟨x, y, hxy, hc⟩ := ((isTriangulation_iff gp G).mp hg).2 a b hne he
  rcases hc.2 with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact witness ho ha hb hu hv hf hxy.symm hc.swap_right hr hl
  · exact witness ho ha hb hu hv hf hxy hc hl hr

/-- In an ordered lens, a triangulation in general position cannot have witnesses of both
signs at one cut. -/
theorem exclusive (gp : GeneralPosition (pts I)) (ho : L.Ordered) (hg : IsTriangulation I G)
    (hp : L.Plus G k) (hn : L.Minus G k) : False := by
  obtain ⟨a,d,had,h₁,ha,hd⟩ := hp
  obtain ⟨c,b,hcb,h₂,hc,hb⟩ := hn
  exact ((isTriangulation_iff gp G).mp hg).1 _ _ _ _ had hcb
    (crossing ho ⟨h₁, h₂, ha.trans_lt hc, hb.trans_lt hd⟩)

private theorem change_unique (gp : GeneralPosition (pts I)) (ho : L.Ordered)
    (f : (flipGraph I).Adj G H) {l : Fin m × Fin m}
    (hp : L.Plus G k) (hn : L.Minus H k) (hp' : L.Plus G l) (hn' : L.Minus H l) : k = l := by
  obtain ⟨hg,hh⟩ := triangulations f
  obtain ⟨a,d,had,h₁,ha,hd⟩ := hp
  obtain ⟨c,b,hcb,h₂,hc,hb⟩ := hn
  obtain ⟨a',d',had',h₁',ha',hd'⟩ := hp'
  obtain ⟨c',b',hcb',h₂',hc',hb'⟩ := hn'
  have hk : L.Opposite a b c d := ⟨h₁, h₂, ha.trans_lt hc, hb.trans_lt hd⟩
  have hl : L.Opposite a' b' c' d' := ⟨h₁', h₂', ha'.trans_lt hc', hb'.trans_lt hd'⟩
  have he : s(a,d) = s(a',d') := lost_unique f ((G.mem_edgeSet).mpr had)
    (fun h => ((isTriangulation_iff gp H).mp hh).1 _ _ _ _ h hcb (crossing ho hk))
    ((G.mem_edgeSet).mpr had')
    (fun h => ((isTriangulation_iff gp H).mp hh).1 _ _ _ _ h hcb' (crossing ho hl))
  have hv := consecutive gp ho hk f had hcb
  have hv' := consecutive gp ho hl f had' hcb'
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply Prod.ext <;> apply Fin.ext <;> omega
  · exact (L.apart _ h₁.1 h₁'.2.1).elim

/-- For an ordered lens in general position, a walk starting at a triangulation,
free at every state and going from minus witnesses at all cuts to plus witnesses
at all cuts, requires at least `m²` flips. -/
theorem walk_bound (gp : GeneralPosition (pts I)) (ho : L.Ordered)
    (hg : IsTriangulation I G) (w : (flipGraph I).Walk G H)
    (hf : ∀ T ∈ w.support, L.Free T) (hstart : ∀ k, L.Minus G k) (hend : ∀ k, L.Plus H k) :
    m * m ≤ w.length := by
  classical
  let S (T : Graph I) := Finset.univ.filter (L.Plus T)
  have growth {U V : Graph I} (p : (flipGraph I).Walk U V) (hu : IsTriangulation I U)
      (hfree : ∀ T ∈ p.support, L.Free T) : (S V).card ≤ (S U).card + p.length := by
    induction p with
    | nil => exact Nat.le_refl _
    | @cons U T V f p ih =>
      have h := ih (triangulations f).2 fun W hw => hfree W (List.mem_cons_of_mem U hw)
      have lost (k) (hk : k ∈ S T \ S U) : L.Plus T k ∧ L.Minus U k := by
        obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hk
        refine ⟨(Finset.mem_filter.mp h₁).2, ?_⟩
        exact (total gp ho hu (hfree _ List.mem_cons_self) k).resolve_left
          (fun hp => h₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
      have small : (S T \ S U).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun k hk l hl => ?_
        exact change_unique gp ho f.symm (lost k hk).1 (lost k hk).2 (lost l hl).1 (lost l hl).2
      have hcard := Finset.le_card_sdiff (S U) (S T)
      rw [SimpleGraph.Walk.length_cons]
      omega
  have hz : S G = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk =>
    exclusive gp ho hg (Finset.mem_filter.mp hk).2 (hstart k)
  have hu : S H = Finset.univ := Finset.filter_true_of_mem fun k _ => hend k
  simpa only [hu, hz, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Finset.card_empty,
    Nat.zero_add] using growth w hg hf

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Lens
