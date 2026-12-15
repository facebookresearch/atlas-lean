/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Intervals
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting classes of stacks on intervals

A *class* is a predicate `P a b D` on finite sets of arcs `D` on the interval $[a, b)$. The
number `cnt P a b k` counts the sets `D` of arcs of `box a b` with `P a b D` and `k` arcs. This
file builds classes by concatenating intervals (`Concat`) and by wrapping an interval in an arc
(`Wrap`, `WrapL`, `WrapR`, `WrapLR`, where the wrapping arc may share its left, right or both
endpoints with the arcs inside) and counts them. For `a ≤ b`, the counts of a shift-invariant class
depend only on the length `b - a` of the interval.

## Main results

* `cnt_concat`: the count of a concatenation with a unique cut (`CutUnique`) and a shift-invariant
  right class is a convolution.
* `cnt_wrap`, `cnt_wrapL`, `cnt_wrapR`, `cnt_wrapLR`: counts of wrapped classes.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open Finset

/-- **A class of sets of arcs on intervals.**

Source: derived here. -/
abbrev Cls := ℕ → ℕ → Finset (ℕ × ℕ) → Prop

open Classical in
/-- **The number of sets of `k` arcs of `box a b` in the class `P`.**

Source: derived here. -/
noncomputable def cnt (P : Cls) (a b k : ℕ) : ℕ :=
  #((box a b).powerset.filter fun D => P a b D ∧ D.card = k)

/-- **Concatenation of classes.** `D` splits at some `c` into a set of class `P` on $[a, c)$
and a set of class `Q` on $[c, b)$.

Source: derived here. -/
def Concat (P Q : Cls) : Cls := fun a b D =>
  ∃ c D₁ D₂, a ≤ c ∧ c ≤ b ∧ D₁ ⊆ box a c ∧ D₂ ⊆ box c b ∧ D = D₁ ∪ D₂ ∧ P a c D₁ ∧ Q c b D₂

/-- **Wrapping in an arc.** `D` is the arc $(a, b-1)$ around a set of class `P` on
$[a+1, b-1)$.

Source: derived here. -/
def Wrap (P : Cls) : Cls := fun a b D =>
  ∃ D', a + 3 ≤ b ∧ D' ⊆ box (a + 1) (b - 1) ∧ D = insert (a, b - 1) D' ∧ P (a + 1) (b - 1) D'

/-- **Wrapping with a shared left end.** `D` is the arc $(a, b-1)$ over a set of class `P` on
$[a, b-1)$.

Source: derived here. -/
def WrapL (P : Cls) : Cls := fun a b D =>
  ∃ D', a + 3 ≤ b ∧ D' ⊆ box a (b - 1) ∧ D = insert (a, b - 1) D' ∧ P a (b - 1) D'

/-- **Wrapping with a shared right end.** `D` is the arc $(a, b-1)$ over a set of class `P` on
$[a+1, b)$.

Source: derived here. -/
def WrapR (P : Cls) : Cls := fun a b D =>
  ∃ D', a + 3 ≤ b ∧ D' ⊆ box (a + 1) b ∧ D = insert (a, b - 1) D' ∧ P (a + 1) b D'

/-- **Wrapping with both ends shared.** `D` is the arc $(a, b-1)$ over a set of class `P` on
$[a, b)$ not containing it.

Source: derived here. -/
def WrapLR (P : Cls) : Cls := fun a b D =>
  ∃ D', a + 3 ≤ b ∧ D' ⊆ box a b ∧ (a, b - 1) ∉ D' ∧ D = insert (a, b - 1) D' ∧ P a b D'

/-- **The union of two classes.**

Source: derived here. -/
def Or (P Q : Cls) : Cls := fun a b D => P a b D ∨ Q a b D

/-- **An interval with no vertex.**

Source: derived here. -/
def Emp : Cls := fun a b D => b ≤ a ∧ D = ∅

/-- **One free vertex.**

Source: derived here. -/
def Pt1 : Cls := fun a b D => b = a + 1 ∧ D = ∅

/-- **Two free vertices.**

Source: derived here. -/
def Pt2 : Cls := fun a b D => b = a + 2 ∧ D = ∅

/-! ### Boxes -/

private theorem disjoint_box {a c b : ℕ} : Disjoint (box a c) (box c b) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have := mem_box.mp h1
  have := mem_box.mp h2
  omega

private theorem box_union_subset {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    box a c ∪ box c b ⊆ box a b := by
  intro p hp
  rcases Finset.mem_union.mp hp with h | h <;>
  · have := mem_box.mp h
    exact mem_box.mpr (by omega)

theorem box_mono {a b a' b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') : box a b ⊆ box a' b' := by
  intro p hp
  have := mem_box.mp hp
  exact mem_box.mpr (by omega)

/-! ### Shifts -/

/-- **Translation of arcs by `c`.**

Source: derived here. -/
def shiftE (c : ℕ) : ℕ × ℕ ↪ ℕ × ℕ :=
  ⟨fun p => (p.1 + c, p.2 + c), by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)⟩

/-- **Translation of a set of arcs by `c`.**

Source: derived here. -/
def shift (c : ℕ) (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := D.map (shiftE c)

theorem mem_shift {c : ℕ} {D : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ shift c D ↔ ∃ q ∈ D, p = (q.1 + c, q.2 + c) := by
  simp only [shift, Finset.mem_map, shiftE, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩

theorem shift_mem_shift {c : ℕ} {D : Finset (ℕ × ℕ)} {q : ℕ × ℕ} :
    (q.1 + c, q.2 + c) ∈ shift c D ↔ q ∈ D := by
  rw [mem_shift]
  constructor
  · rintro ⟨q', hq', h⟩
    simp only [Prod.mk.injEq] at h
    have : q = q' := Prod.ext (by omega) (by omega)
    rwa [this]
  · intro h
    exact ⟨q, h, rfl⟩

private theorem card_shift (c : ℕ) (D : Finset (ℕ × ℕ)) : (shift c D).card = D.card :=
  Finset.card_map _

theorem shift_injective (c : ℕ) : Function.Injective (shift c) :=
  Finset.map_injective _

theorem shift_union (c : ℕ) (D₁ D₂ : Finset (ℕ × ℕ)) :
    shift c (D₁ ∪ D₂) = shift c D₁ ∪ shift c D₂ := Finset.map_union _ _

theorem shift_insert (c : ℕ) (p : ℕ × ℕ) (D : Finset (ℕ × ℕ)) :
    shift c (insert p D) = insert (p.1 + c, p.2 + c) (shift c D) := by
  rw [shift, Finset.map_insert]
  rfl

theorem shift_empty (c : ℕ) : shift c ∅ = ∅ := Finset.map_empty _

private theorem shift_subset_shift {c : ℕ} {D E : Finset (ℕ × ℕ)} : shift c D ⊆ shift c E ↔ D ⊆ E :=
  Finset.map_subset_map

theorem shift_subset_box {a b c : ℕ} {D : Finset (ℕ × ℕ)} :
    shift c D ⊆ box (a + c) (b + c) ↔ D ⊆ box a b := by
  constructor
  · intro h q hq
    have := mem_box.mp (h (shift_mem_shift.mpr hq))
    exact mem_box.mpr (by simp only at this; omega)
  · intro h p hp
    obtain ⟨q, hq, rfl⟩ := mem_shift.mp hp
    have := mem_box.mp (h hq)
    exact mem_box.mpr (by simp only; omega)

theorem exists_eq_shift {a b c : ℕ} {D : Finset (ℕ × ℕ)} (h : D ⊆ box (a + c) (b + c)) :
    ∃ D', D' ⊆ box a b ∧ D = shift c D' := by
  refine ⟨D.image fun p => (p.1 - c, p.2 - c), ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have := mem_box.mp (h hp)
    exact mem_box.mpr (by simp only; omega)
  · ext p
    rw [mem_shift]
    constructor
    · intro hp
      refine ⟨(p.1 - c, p.2 - c), Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
      have := mem_box.mp (h hp)
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hq
      have := mem_box.mp (h hp')
      have e : ((p'.1 - c) + c, (p'.2 - c) + c) = p' :=
        Prod.ext (by simp only; omega) (by simp only; omega)
      simp only
      rw [e]
      exact hp'

/-- **A class is shift-invariant when translating an interval and its arcs preserves it.**

Source: derived here. -/
def ShiftInv (P : Cls) : Prop :=
  ∀ a b c D, D ⊆ box a b → (P (a + c) (b + c) (shift c D) ↔ P a b D)

/-- **Counts of shift-invariant classes.** -/
private theorem cnt_shift {P : Cls} (hP : ShiftInv P) (a b c k : ℕ) :
    cnt P (a + c) (b + c) k = cnt P a b k := by
  classical
  unfold cnt
  symm
  refine Finset.card_bij (fun D _ => shift c D) ?_ ?_ ?_
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_powerset] at hD ⊢
    exact ⟨shift_subset_box.mpr hD.1, (hP a b c D hD.1).mpr hD.2.1, by rw [card_shift, hD.2.2]⟩
  · intro D₁ _ D₂ _ h
    exact shift_injective c h
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_powerset] at hE
    obtain ⟨D, hD, rfl⟩ := exists_eq_shift hE.1
    refine ⟨D, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hD, (hP a b c D hD).mp hE.2.1, by rw [← card_shift c D, hE.2.2]⟩

theorem cnt_eq_cnt_zero {P : Cls} (hP : ShiftInv P) {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    cnt P a b k = cnt P 0 (b - a) k := by
  have := cnt_shift hP 0 (b - a) a k
  rw [Nat.zero_add, Nat.sub_add_cancel hab] at this
  exact this

/-! ### Splitting a set of arcs between two disjoint ground sets -/

/-- **Product rule.** Subsets of a disjoint union `U ∪ V` whose parts in `U` and `V` satisfy
`P'` and `Q'` are counted by a convolution in the number of arcs. -/
private theorem card_split {U V : Finset (ℕ × ℕ)} (h : Disjoint U V) (P' Q' : Finset (ℕ × ℕ) → Prop)
    [DecidablePred P'] [DecidablePred Q'] (k : ℕ) :
    #((U ∪ V).powerset.filter fun D => P' (D ∩ U) ∧ Q' (D ∩ V) ∧ D.card = k) =
      ∑ x ∈ antidiagonal k, #(U.powerset.filter fun D => P' D ∧ D.card = x.1) *
        #(V.powerset.filter fun D => Q' D ∧ D.card = x.2) := by
  classical
  set T := (antidiagonal k).biUnion fun x =>
    (U.powerset.filter fun D => P' D ∧ D.card = x.1) ×ˢ
      (V.powerset.filter fun D => Q' D ∧ D.card = x.2) with hT
  have hcardT : #T = ∑ x ∈ antidiagonal k, #(U.powerset.filter fun D => P' D ∧ D.card = x.1) *
      #(V.powerset.filter fun D => Q' D ∧ D.card = x.2) := by
    rw [hT, Finset.card_biUnion]
    · simp only [Finset.card_product]
    · intro x _ y _ hxy
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hz1 hz2
      apply hxy
      have h1 := Finset.mem_antidiagonal.mp ‹x ∈ antidiagonal k›
      have h2 := Finset.mem_antidiagonal.mp ‹y ∈ antidiagonal k›
      exact Prod.ext (by omega) (by omega)
  rw [← hcardT]
  have hUV : ∀ D, D ⊆ U ∪ V → D = D ∩ U ∪ D ∩ V := fun D hD => by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hD]
  refine Finset.card_bij (fun D _ => (D ∩ U, D ∩ V)) ?_ ?_ ?_
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_powerset] at hD
    simp only [hT, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
      Finset.mem_powerset, Finset.mem_antidiagonal]
    refine ⟨((D ∩ U).card, (D ∩ V).card), ?_, ⟨Finset.inter_subset_right, hD.2.1, rfl⟩,
      ⟨Finset.inter_subset_right, hD.2.2.1, rfl⟩⟩
    rw [← hD.2.2.2, ← Finset.card_union_of_disjoint, ← hUV D hD.1]
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right h)
  · intro D₁ h₁ D₂ h₂ he
    simp only [Finset.mem_filter, Finset.mem_powerset] at h₁ h₂
    simp only [Prod.mk.injEq] at he
    rw [hUV D₁ h₁.1, hUV D₂ h₂.1, he.1, he.2]
  · intro z hz
    simp only [hT, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
      Finset.mem_powerset, Finset.mem_antidiagonal] at hz
    obtain ⟨x, hx, ⟨hzU, hP1, hc1⟩, ⟨hzV, hQ1, hc2⟩⟩ := hz
    have e1 : (z.1 ∪ z.2) ∩ U = z.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hzU,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hzV h.symm),
        Finset.union_empty]
    have e2 : (z.1 ∪ z.2) ∩ V = z.2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hzV,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hzU h),
        Finset.empty_union]
    refine ⟨z.1 ∪ z.2, ?_, by rw [e1, e2]⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset_union hzU hzV, by rw [e1]; exact hP1, by rw [e2]; exact hQ1, ?_⟩
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hzU
      (Finset.disjoint_of_subset_right hzV h)), hc1, hc2, hx]

/-! ### Concatenation -/

/-- **The cut of a concatenation of `P` and `Q` is unique.**

Source: derived here. -/
def CutUnique (P Q : Cls) : Prop :=
  ∀ a b c c' D₁ D₂ D₁' D₂', a ≤ c → c ≤ b → a ≤ c' → c' ≤ b → D₁ ⊆ box a c → D₂ ⊆ box c b →
    D₁' ⊆ box a c' → D₂' ⊆ box c' b → P a c D₁ → Q c b D₂ → P a c' D₁' → Q c' b D₂' →
    D₁ ∪ D₂ = D₁' ∪ D₂' → c = c'

private theorem inter_box_left {a c b : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)} (h₁ : D₁ ⊆ box a c)
    (h₂ : D₂ ⊆ box c b) : (D₁ ∪ D₂) ∩ box a c = D₁ := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₁,
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left h₂ disjoint_box.symm),
    Finset.union_empty]

private theorem inter_box_right {a c b : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)} (h₁ : D₁ ⊆ box a c)
    (h₂ : D₂ ⊆ box c b) : (D₁ ∪ D₂) ∩ box c b = D₂ := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₂,
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left h₁ disjoint_box),
    Finset.empty_union]

/-- **Counting a concatenation.**

Source: derived here. -/
theorem cnt_concat {P Q : Cls} (hQ : ShiftInv Q) (hU : CutUnique P Q) (L k : ℕ) :
    cnt (Concat P Q) 0 L k = ∑ c ∈ range (L + 1), ∑ x ∈ antidiagonal k,
      cnt P 0 c x.1 * cnt Q 0 (L - c) x.2 := by
  classical
  set T : ℕ → Finset (Finset (ℕ × ℕ)) := fun c =>
    (box 0 c ∪ box c L).powerset.filter fun D =>
      P 0 c (D ∩ box 0 c) ∧ Q c L (D ∩ box c L) ∧ D.card = k with hT
  have hS : ((box 0 L).powerset.filter fun D => Concat P Q 0 L D ∧ D.card = k) =
      (range (L + 1)).biUnion T := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, hT]
    constructor
    · rintro ⟨-, ⟨c, D₁, D₂, -, hcL, h₁, h₂, rfl, hP, hQ'⟩, hk⟩
      refine ⟨c, by omega, Finset.union_subset_union h₁ h₂, ?_, ?_, hk⟩
      · rw [inter_box_left h₁ h₂]
        exact hP
      · rw [inter_box_right h₁ h₂]
        exact hQ'
    · rintro ⟨c, hc, hsub, hP, hQ', hk⟩
      have hD : D = D ∩ box 0 c ∪ D ∩ box c L := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
      refine ⟨hsub.trans (box_union_subset (Nat.zero_le c) (by omega)),
        ⟨c, D ∩ box 0 c, D ∩ box c L, Nat.zero_le c, by omega, Finset.inter_subset_right,
          Finset.inter_subset_right, hD, hP, hQ'⟩, hk⟩
  unfold cnt
  rw [hS, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_range] at hc
    rw [hT]
    simp only
    rw [card_split disjoint_box (fun D => P 0 c D) (fun D => Q c L D)]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    have := cnt_eq_cnt_zero hQ (show c ≤ L by omega) x.2
    unfold cnt at this
    exact this
  · intro c hc c' hc' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro D hD hD'
    simp only [hT, Finset.mem_filter, Finset.mem_powerset] at hD hD'
    rw [Finset.mem_coe, Finset.mem_range] at hc hc'
    apply hne
    have e1 : D = D ∩ box 0 c ∪ D ∩ box c L := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hD.1]
    have e2 : D = D ∩ box 0 c' ∪ D ∩ box c' L := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hD'.1]
    exact hU 0 L c c' _ _ _ _ (Nat.zero_le c) (by omega) (Nat.zero_le c') (by omega)
      Finset.inter_subset_right Finset.inter_subset_right Finset.inter_subset_right
      Finset.inter_subset_right hD.2.1 hD.2.2.1 hD'.2.1 hD'.2.2.1 (e1.symm.trans e2)

/-! ### Wrapping -/

/-- **Counting by adding one arc.** -/
private theorem card_filter_insert {S U : Finset (ℕ × ℕ)} {x : ℕ × ℕ} (hxU : x ∉ U)
    (hsub : insert x U ⊆ S) (R P' : Finset (ℕ × ℕ) → Prop) [DecidablePred R] [DecidablePred P']
    (hR : ∀ D, R D ↔ ∃ D', D' ⊆ U ∧ D = insert x D' ∧ P' D') (k : ℕ) :
    #(S.powerset.filter fun D => R D ∧ D.card = k + 1) =
      #(U.powerset.filter fun D => P' D ∧ D.card = k) := by
  refine Finset.card_nbij' (fun D => D.erase x) (fun D => insert x D) ?_ ?_ ?_ ?_
  · intro D hD
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hD ⊢
    obtain ⟨-, hR', hk⟩ := hD
    obtain ⟨D', hD', rfl, hP⟩ := (hR _).mp hR'
    have hx' : x ∉ D' := fun h => hxU (hD' h)
    rw [Finset.erase_insert hx']
    refine ⟨hD', hP, ?_⟩
    rw [Finset.card_insert_of_notMem hx'] at hk
    omega
  · intro D hD
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hD ⊢
    have hx' : x ∉ D := fun h => hxU (hD.1 h)
    refine ⟨(Finset.insert_subset_insert x hD.1).trans hsub, (hR _).mpr ⟨D, hD.1, rfl, hD.2.1⟩,
      by rw [Finset.card_insert_of_notMem hx', hD.2.2]⟩
  · intro D hD
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hD
    obtain ⟨D', -, rfl, -⟩ := (hR _).mp hD.2.1
    exact Finset.insert_erase (Finset.mem_insert_self x D')
  · intro D hD
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hD
    exact Finset.erase_insert (fun h => hxU (hD.1 h))

theorem cnt_zero_of_forall {P : Cls} {a b k : ℕ} (h : ∀ D, D ⊆ box a b → P a b D → D.card ≠ k) :
    cnt P a b k = 0 := by
  classical
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro D hD ⟨hP, hk⟩
  exact h D (Finset.mem_powerset.mp hD) hP hk

/-- **Counting a wrapped class.**

Source: derived here. -/
theorem cnt_wrap {P : Cls} (hP : ShiftInv P) (L k : ℕ) :
    cnt (Wrap P) 0 L (k + 1) = if 3 ≤ L then cnt P 0 (L - 2) k else 0 := by
  classical
  split_ifs with hL
  · rw [show L - 2 = L - 1 - 1 by omega, ← cnt_eq_cnt_zero hP (show 1 ≤ L - 1 by omega)]
    unfold cnt
    refine card_filter_insert (U := box 1 (L - 1)) (x := (0, L - 1)) ?_ ?_ _ _ ?_ k
    · intro h
      have := mem_box.mp h
      simp at this
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact mem_box.mpr (by simp only; omega)
      · have := mem_box.mp hp
        exact mem_box.mpr (by omega)
    · intro D
      simp only [Wrap, Nat.zero_add]
      constructor
      · rintro ⟨D', -, h1, h2, h3⟩
        exact ⟨D', h1, h2, h3⟩
      · rintro ⟨D', h1, h2, h3⟩
        exact ⟨D', hL, h1, h2, h3⟩
  · exact cnt_zero_of_forall fun D _ ⟨_, h, _⟩ _ => hL (by simpa using h)

/-- **Counting a class wrapped with a shared left end.**

Source: derived here. -/
theorem cnt_wrapL {P : Cls} (L k : ℕ) :
    cnt (WrapL P) 0 L (k + 1) = if 3 ≤ L then cnt P 0 (L - 1) k else 0 := by
  classical
  split_ifs with hL
  · unfold cnt
    refine card_filter_insert (U := box 0 (L - 1)) (x := (0, L - 1)) ?_ ?_ _ _ ?_ k
    · intro h
      have := mem_box.mp h
      simp at this
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact mem_box.mpr (by simp only; omega)
      · have := mem_box.mp hp
        exact mem_box.mpr (by omega)
    · intro D
      simp only [WrapL, Nat.zero_add]
      constructor
      · rintro ⟨D', -, h1, h2, h3⟩
        exact ⟨D', h1, h2, h3⟩
      · rintro ⟨D', h1, h2, h3⟩
        exact ⟨D', hL, h1, h2, h3⟩
  · exact cnt_zero_of_forall fun D _ ⟨_, h, _⟩ _ => hL (by simpa using h)

/-- **Counting a class wrapped with a shared right end.**

Source: derived here. -/
theorem cnt_wrapR {P : Cls} (hP : ShiftInv P) (L k : ℕ) :
    cnt (WrapR P) 0 L (k + 1) = if 3 ≤ L then cnt P 0 (L - 1) k else 0 := by
  classical
  split_ifs with hL
  · rw [show L - 1 = L - 1 from rfl, ← cnt_eq_cnt_zero hP (show 1 ≤ L by omega)]
    unfold cnt
    refine card_filter_insert (U := box 1 L) (x := (0, L - 1)) ?_ ?_ _ _ ?_ k
    · intro h
      have := mem_box.mp h
      simp at this
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact mem_box.mpr (by simp only; omega)
      · have := mem_box.mp hp
        exact mem_box.mpr (by omega)
    · intro D
      simp only [WrapR, Nat.zero_add]
      constructor
      · rintro ⟨D', -, h1, h2, h3⟩
        exact ⟨D', h1, h2, h3⟩
      · rintro ⟨D', h1, h2, h3⟩
        exact ⟨D', hL, h1, h2, h3⟩
  · exact cnt_zero_of_forall fun D _ ⟨_, h, _⟩ _ => hL (by simpa using h)

/-- **Counting a class wrapped with both ends shared.**

Source: derived here. -/
theorem cnt_wrapLR {P : Cls} (hP : ∀ a b D, P a b D → (a, b - 1) ∉ D) (L k : ℕ) :
    cnt (WrapLR P) 0 L (k + 1) = if 3 ≤ L then cnt P 0 L k else 0 := by
  classical
  split_ifs with hL
  · unfold cnt
    have key : #((box 0 L).powerset.filter fun D => WrapLR P 0 L D ∧ D.card = k + 1) =
        #(((box 0 L).erase (0, L - 1)).powerset.filter fun D => P 0 L D ∧ D.card = k) := by
      refine card_filter_insert (U := (box 0 L).erase (0, L - 1)) (x := (0, L - 1))
        (Finset.notMem_erase _ _) ?_ _ _ ?_ k
      · rw [Finset.insert_erase (mem_box.mpr (by simp only; omega))]
      · intro D
        simp only [WrapLR]
        constructor
        · rintro ⟨D', -, h1, h2, h3, h4⟩
          exact ⟨D', fun p hp => Finset.mem_erase.mpr ⟨fun h => h2 (h ▸ hp), h1 hp⟩, h3, h4⟩
        · rintro ⟨D', h1, h2, h3⟩
          exact ⟨D', hL, h1.trans (Finset.erase_subset _ _),
            fun h => (Finset.mem_erase.mp (h1 h)).1 rfl, h2, h3⟩
    rw [key]
    congr 1
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans (Finset.erase_subset _ _), h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun p hp => Finset.mem_erase.mpr ⟨fun h => hP 0 L D h2 (h ▸ hp), h1 hp⟩, h2, h3⟩
  · exact cnt_zero_of_forall fun D _ ⟨_, h, _⟩ _ => hL (by simpa using h)

/-- **Wrapped classes have no set without arcs.**

Source: derived here. -/
theorem cnt_wrap_zero {P : Cls} {a b : ℕ} (hW : ∀ D, P a b D → D.Nonempty) : cnt P a b 0 = 0 :=
  cnt_zero_of_forall fun D _ h hk => (hW D h).ne_empty (Finset.card_eq_zero.mp hk)

/-- **Counting a disjoint union.**

Source: derived here. -/
theorem cnt_or {P Q : Cls} (h : ∀ a b D, P a b D → Q a b D → False) (a b k : ℕ) :
    cnt (Or P Q) a b k = cnt P a b k + cnt Q a b k := by
  classical
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext D
    simp only [Finset.mem_union, Finset.mem_filter]
    simp only [Or]
    tauto
  · rw [Finset.disjoint_left]
    intro D h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h a b D h1.2.1 h2.2.1

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
