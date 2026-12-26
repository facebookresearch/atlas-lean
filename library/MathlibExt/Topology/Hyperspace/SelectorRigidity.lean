/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.WeakSelectionOrder
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! # Rigidity of selections on the compact Vietoris hyperspace -/

public noncomputable section

open Set TopologicalSpace Topology Function

namespace VietorisSelection

variable {X : Type*} [TopologicalSpace X]
local notation "KX" => NonemptyCompacts X
local notation "pair(" a "," b ")" => (({a} : KX) ⊔ {b})

private lemma pair_sel (S : C(KX, X)) (hS : ∀ K : KX, S K ∈ K) :
    ∃ s : C(X × X, X), Weak s ∧ ∀ x y, s (x, y) = S pair(x,y) := by
  let s : C(X × X, X) := ⟨fun p ↦ S pair(p.1,p.2), by fun_prop⟩
  exact ⟨s,⟨fun x y ↦ congrArg S (sup_comm _ _),fun x y ↦ hS pair(x,y)⟩,fun _ _ ↦ rfl⟩

section Ordered

variable [LinearOrder X] [OrderTopology X]

private def low (K : KX) : X := (K.isCompact.exists_isLeast K.nonempty).choose

private lemma least (K : KX) : IsLeast (K : Set X) (low K) :=
  (K.isCompact.exists_isLeast K.nonempty).choose_spec

private def lower : C(KX, X) where
  toFun := low
  continuous_toFun := by
    apply OrderTopology.continuous_iff.mpr; intro a; constructor
    · convert NonemptyCompacts.isOpen_subsets_of_isOpen (isOpen_Ioi (a := a)) using 1
      ext K; exact ⟨fun h x hx ↦ h.trans_le ((least K).2 hx),fun h ↦ h (least K).1⟩
    · convert NonemptyCompacts.isOpen_inter_nonempty_of_isOpen (isOpen_Iio (a := a)) using 1
      ext K; exact ⟨fun h ↦ ⟨_,(least K).1,h⟩,fun ⟨_,hx,hl⟩ ↦ ((least K).2 hx).trans_lt hl⟩

private lemma low_pair (x y : X) : low pair(x,y) = min x y := by
  apply IsLeast.unique (least _)
  change IsLeast ({x} ∪ {y}) _; rcases le_total x y with h | h <;> simp [IsLeast, lowerBounds, *]

private lemma right_connected [PreconnectedSpace X] (x : X) : IsPreconnected (Ici x) := by
  have e : range (max x) = Ici x := by
    ext z; exact ⟨fun ⟨w,hw⟩ ↦ hw ▸ le_max_left x w,fun hz ↦ ⟨z,max_eq_right hz⟩⟩
  exact e ▸ isPreconnected_range (continuous_const.max continuous_id)

private lemma left_connected [PreconnectedSpace X] (x : X) : IsPreconnected (Iic x) := by
  have : PreconnectedSpace Xᵒᵈ := ‹PreconnectedSpace X›
  exact right_connected (X := Xᵒᵈ) x

-- Once the orientation at the end pair is fixed it propagates across every separated rectangle.
private lemma pair_min [PreconnectedSpace X] (s : C(X × X, X)) (h : Weak s) {l r : X}
    (hl : ∀ x, l ≤ x) (hr : ∀ x, x ≤ r) (he : s (l, r) = l) : ∀ x y, s (x, y) = min x y := by
  have : DenselyOrdered X := denselyOrdered_of_preconnectedSpace
  have orient (x y : X) (hxy : x < y) : s (x, y) = x := by
    obtain ⟨b,hxb,hby⟩ := exists_between hxy
    let R := Iic x ×ˢ Ici y
    have conn : IsPreconnected R := (left_connected x).prod (right_connected y)
    have avoid (p : X × X) (hp : p ∈ R) : s p ≠ b := by
      obtain ⟨u,v⟩ := p; rcases h.2 u v with h | h
      · rw [h]; exact (hp.1.trans_lt hxb).ne
      · rw [h]; exact (hby.trans_le hp.2).ne'
    have small := conn.gt_of_ne s.continuous.continuousOn avoid
      ⟨(l,r),⟨hl x,hr y⟩,by rw [he]; exact (hl x).trans_lt hxb⟩
      (show (x,y) ∈ R from ⟨le_rfl,le_rfl⟩)
    exact (h.2 x y).resolve_right fun eq ↦ (eq ▸ small).asymm hby
  intro x y; rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [min_eq_left hlt.le]; exact orient x y hlt
  · simpa using h.2 x x
  · rw [min_eq_right hgt.le,h.1 x y]; exact orient y x hgt

private lemma forced_min [PreconnectedSpace X] (S : C(KX, X)) (hS : ∀ K : KX, S K ∈ K)
    (pairwise : ∀ x y : X, S pair(x,y) = min x y) : S = lower := by
  have : DenselyOrdered X := denselyOrdered_of_preconnectedSpace
  have separated (a b : X) (hab : a < b) (L : KX) (hL : (L : Set X) ⊆ Ici b) :
      S (({a} : KX) ⊔ L) = a := by
    let V := {K : KX | (K : Set X) ⊆ Ici b}
    let g (K : KX) := S (({a} : KX) ⊔ K)
    have conn : IsPreconnected V := NonemptyCompacts.isPreconnected_subsets (right_connected b)
    obtain ⟨c,hac,hcb⟩ := exists_between hab
    have alt (K : KX) (hk : K ∈ V) : g K = a ∨ b ≤ g K := by
      rcases hS (({a} : KX) ⊔ K) with he | hm; exacts [.inl he,.inr (hk hm)]
    have ht := conn.gt_of_ne (f := g) (by dsimp [g]; fun_prop)
      (fun K hk ↦ (alt K hk).elim (fun he ↦ he ▸ hac.ne) (fun le ↦ (hcb.trans_le le).ne'))
      (show ∃ K ∈ V, g K < c from ⟨{b},singleton_subset_iff.mpr le_rfl,by
        change S pair(a,b) < c; simpa only [pairwise,min_eq_left hab.le] using hac⟩) hL
    exact (alt L hL).resolve_right fun le ↦ (hcb.trans_le le).asymm ht
  have finiteEq : EqOn S lower {K : KX | (K : Set X).Finite} := by
    intro K hK; let a := low K; have ha := least K
    let T := (K : Set X) \ {a}
    have decomp : insert a T = (K : Set X) := by
      ext z; by_cases he : z = a
      · subst z; simp [show a ∈ K from ha.1]
      · simp [T,he]
    rcases T.eq_empty_or_nonempty with e | hn
    · have eq : K = {a} := NonemptyCompacts.ext (by rw [← decomp,e]; simp)
      exact (show S K ∈ ({a} : Set X) from eq ▸ hS K)
    · let L : KX := ⟨⟨T,(show (K : Set X).Finite from hK).sdiff.isCompact⟩,hn⟩
      have hu : ({a} : KX) ⊔ L = K := NonemptyCompacts.ext (by
        change {a} ∪ T = _; simpa using decomp)
      have hb := least L
      have hlt : a < low L := lt_of_le_of_ne (ha.2 hb.1.1) (Ne.symm hb.1.2)
      change S K = a; exact (congrArg S hu).symm.trans (separated a (low L) hlt L hb.2)
  apply ContinuousMap.ext; intro K
  exact finiteEq.closure S.continuous lower.continuous (NonemptyCompacts.dense_setOfPred_finite K)

/-- **Only the two extrema select from every compact set of an ordered continuum.**

On a nondegenerate compact connected space whose topology is induced by a linear order, the
least-point and greatest-point maps on its nonempty compact subsets are distinct continuous
Vietoris selections. Every continuous map from this hyperspace that always returns a member
of its argument is one of those two maps.

Source: Classical Michael selection theorem, as given by V. Gutev, [*Extension of Hyperspace
Selections*](https://arxiv.org/pdf/2310.19085v2),
arXiv:2310.19085v2 (2024), §2, Theorems 2.5–2.6 and Corollary 2.7,
p. 5; Gutev credits Michael, Lemma 7.5.1 and Propositions 7.6 and 7.8. Here the domain of
the selections is the compact-set hyperspace and the underlying space is compact. -/
theorem extrema [CompactSpace X] [PreconnectedSpace X] [Nontrivial X] :
    ∃ L R : C(KX, X), L ≠ R ∧ (∀ K : KX, IsLeast (K : Set X) (L K)) ∧
      (∀ K : KX, IsGreatest (K : Set X) (R K)) ∧
      ∀ S : C(KX, X), (∀ K : KX, S K ∈ K) ↔ S = L ∨ S = R := by
  let L := lower (X := X); let R : C(KX, X) := lower (X := Xᵒᵈ)
  have : PreconnectedSpace Xᵒᵈ := ‹PreconnectedSpace X›
  obtain ⟨l,hl⟩ := isCompact_univ.exists_isLeast (univ_nonempty (α := X))
  obtain ⟨r,hr⟩ := isCompact_univ.exists_isGreatest (univ_nonempty (α := X))
  have left (x : X) := hl.2 (mem_univ x); have right (x : X) := hr.2 (mem_univ x)
  have off : l ≠ r := by
    intro eq; obtain ⟨a,b,ne⟩ := exists_pair_ne X
    have all (x : X) : x = l := (eq ▸ right x).antisymm (left x)
    exact ne ((all a).trans (all b).symm)
  have lp (x y : X) : L pair(x,y) = min x y := low_pair x y
  have rp (x y : X) : R pair(x,y) = max x y := low_pair (X := Xᵒᵈ) x y
  refine ⟨L,R,?_,least,least (X := Xᵒᵈ),fun S ↦ ⟨fun hS ↦ ?_,?_⟩⟩
  · intro eq; have he := DFunLike.congr_fun eq pair(l,r)
    rw [lp,rp,min_eq_left (left r),max_eq_right (left r)] at he; exact off he
  · obtain ⟨s,hs,hpair⟩ := pair_sel S hS; rcases hs.2 l r with h | h
    · exact Or.inl (forced_min S hS fun x y ↦
        (hpair x y).symm.trans (pair_min s hs left right h x y))
    · have h' : s (r,l) = r := (hs.1 r l).trans h
      have eq := pair_min (X := Xᵒᵈ) s hs right left h'
      exact Or.inr (forced_min (X := Xᵒᵈ) S hS fun x y ↦ (hpair x y).symm.trans (eq x y))
  · rintro (rfl | rfl) K; exacts [(least K).1,(least (X := Xᵒᵈ) K).1]

end Ordered

/-- **Unique extension of a weak selection to the compact hyperspace.**

On a compact connected Hausdorff space, any continuous symmetric choice between two points
extends uniquely to a continuous selection on all nonempty compact subsets with the Vietoris
topology. Extension here means agreement on every unordered pair, including singletons.

Source: Classical compact connected case of Michael's extension and uniqueness results,
as reported by V. Gutev, [*Extension of Hyperspace Selections*](https://arxiv.org/pdf/2310.19085v2),
arXiv:2310.19085v2 (2024),
§2, Theorems 2.5–2.6 and Corollary 2.7, p. 5. Gutev credits Michael, Lemma 7.5.1 and
Propositions 7.6 and 7.8. Empty and one-point spaces are also allowed here. -/
theorem unique_extension [CompactSpace X] [PreconnectedSpace X] [T2Space X]
    (s : C(X × X, X)) (hs : Weak s) : ∃! S : C(KX, X),
      (∀ K : KX, S K ∈ K) ∧ ∀ x y : X, S pair(x,y) = s (x, y) := by
  obtain ⟨o,ho,_,ht⟩ := induced_order hs
  have : OrderTopology X := ht inferInstance
  have eq (x y : X) : min x y = s (x, y) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h,(ho x y).mp h]
    · rw [min_eq_right h,hs.1 x y,(ho y x).mp h]
  exact ⟨lower,⟨fun K ↦ (least K).1,fun x y ↦ (low_pair x y).trans (eq x y)⟩,fun S hS ↦
    forced_min S hS.1 fun x y ↦ (hS.2 x y).trans (eq x y).symm⟩

/-- **Orderability and the number of compact-hyperspace selections.**

A nondegenerate compact connected Hausdorff space is orderable if and only if it has a
continuous weak selection. If it is orderable, its compact hyperspace admits exactly two
continuous point selections; otherwise it admits none.

Source: Classical compact connected cases of V. Gutev, [*Extension of Hyperspace
Selections*](https://arxiv.org/pdf/2310.19085v2),
arXiv:2310.19085v2 (2024), §2, Theorem 2.2, p. 4 and Corollary 2.7,
p. 5, with the attributions there to Michael and Eilenberg. The compact orderability
criterion of van Mill and Wattel (Theorem 2.3 in the same survey) does not require
connectedness; the classification of selections here does. -/
theorem selector_count [CompactSpace X] [PreconnectedSpace X] [T2Space X] [Nontrivial X] :
    let O := ∃ _o : LinearOrder X, OrderTopology X
    let S := {f : C(KX, X) | ∀ K : KX, f K ∈ K}
    (O ↔ ∃ s : C(X × X, X), Weak s) ∧ (O → S.encard = 2) ∧ (¬ O → S = ∅) := by
  classical
  dsimp only
  have ord : (∃ _o : LinearOrder X, OrderTopology X) ↔ ∃ s : C(X × X, X), Weak s := by
    constructor
    · rintro ⟨o,ht⟩; exact ⟨⟨fun p ↦ min p.1 p.2,continuous_fst.min continuous_snd⟩,
        min_comm,fun x y ↦ by rcases le_total x y with h | h
                              exacts [.inl (min_eq_left h),.inr (min_eq_right h)]⟩
    · rintro ⟨s,hs⟩; obtain ⟨o,_,_,ht⟩ := induced_order hs; exact ⟨o,ht inferInstance⟩
  refine ⟨ord,?_,?_⟩
  · rintro ⟨o,ht⟩; obtain ⟨L,R,ne,_,_,h⟩ := extrema (X := X)
    have eq : {f : C(KX, X) | ∀ K : KX, f K ∈ K} = {L,R} := Set.ext h
    rw [eq,encard_pair ne]
  · intro no; apply eq_empty_iff_forall_notMem.mpr; intro S hS
    obtain ⟨s,hs,_⟩ := pair_sel S hS; exact no (ord.mpr ⟨s,hs⟩)

end VietorisSelection
