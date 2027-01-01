/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Families
public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Compose

/-!
# The part of a saturated extended stack to the right of the left terminal

When the left terminal has two arcs and neither of them joins the terminals, the stack is a part of
class `LeftTwo` followed by a stack on the rest of the interval, whose last vertex has capacity `2`:
the class `RSatC`. Such a stack is one of three shapes, according
to the number of arcs at its last vertex: a stack without visible vertices followed by one or
two visible vertices, a stack without visible vertices followed by an arc over a stack whose
last vertex may be visible, or a saturated stack followed by two nested arcs at the last vertex.

## Main results

* `rsatC_iff`: the three shapes.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-- **The capacity of a vertex when only the last vertex of the interval is a terminal.**

Source: derived here. -/
def capR (b v : ℕ) : ℕ := if v + 1 = b then 2 else 1

/-- **Saturated stacks whose last vertex has capacity `2`.**

Source: derived here. -/
def RSatC : Cls := fun c b E =>
  E ⊆ box c b ∧ IsNoncrossing E ∧ (∀ v, degree E v ≤ capR b v) ∧ IntSat c b E ∧ SatVis c b E ∧
    (degree E (b - 1) ≤ 1 → ∀ v, VisR c b E v → b ≤ v + 2)

/-- **The three shapes of a saturated stack whose last vertex has capacity `2`.** A stack without
visible vertices followed by one or two free vertices, a stack without visible vertices followed
by an arc over a stack whose only visible vertex may be the last, or a saturated stack followed by
two arcs at the last vertex.

Source: derived here. -/
def RTail : Cls :=
  Or (Concat IsN (Or Pt1 Pt2)) (Or (Concat IsN (Wrap IsNlast)) (Concat IsS RightTwo))

private theorem simple_of_degree_le_one_at_last {b : ℕ} {E : Finset (ℕ × ℕ)}
    (hdeg : ∀ v, degree E v ≤ capR b v) (h : degree E (b - 1) ≤ 1) : Simple E := by
  refine simple_iff_degree_le_one.mpr fun v => ?_
  by_cases hv : v + 1 = b
  · rw [show v = b - 1 by omega]
    exact h
  · have := hdeg v
    rw [capR, ite_eq_right hv] at this
    exact this

/-- In a stack whose last vertex has capacity `2`, a visible vertex is visible from the
right. -/
private theorem visR_of_vis {c b : ℕ} {E : Finset (ℕ × ℕ)} {v : ℕ} (h : Vis c b E v)
    : VisR c b E v :=
  vis_imp_visR h

/-! ### The shape with no arc at the last vertex -/

private theorem rtail_of_degree_zero {c b : ℕ} (hcb : c < b) {E : Finset (ℕ × ℕ)} (h : RSatC c b E)
    (hd : degree E (b - 1) = 0) : Concat IsN (Or Pt1 Pt2) c b E := by
  obtain ⟨hsub, hnc, hdeg, hint, hsat, hR⟩ := h
  have hsimple : Simple E := simple_of_degree_le_one_at_last hdeg (by omega)
  have hbase : Base c b E := ⟨hsub, hnc, hsimple, hint⟩
  have hfreelast : Free E (b - 1) := degree_eq_zero_iff.mp hd
  have hnocov : ∀ v, b ≤ v + 2 → ¬ Cov E v := by
    rintro v hv ⟨p, hp, h1, h2⟩
    have := mem_box.mp (hsub hp)
    have : p.2 = b - 1 := by omega
    exact (hfreelast p hp).2 this
  have hvislast : Vis c b E (b - 1) :=
    ⟨by omega, by omega, hfreelast, hnocov (b - 1) (by omega)⟩
  have hvisge : ∀ v, Vis c b E v → b ≤ v + 2 := fun v hv => hR (by omega) v (visR_of_vis hv)
  -- the cut is `b - 2` when that vertex is visible, `b - 1` otherwise
  by_cases hv2 : c + 2 ≤ b ∧ Vis c b E (b - 2)
  · have hc2 : c ≤ b - 2 := hv2.2.1
    have hsep : ∀ p ∈ E, p.2 < b - 2 ∨ b - 2 ≤ p.1 := by
      intro p hp
      have hb := mem_box.mp (hsub hp)
      have h1 := hv2.2.2.2.1 p hp
      have h2 := hfreelast p hp
      omega
    obtain ⟨E₁, E₂, h₁, h₂, rfl, hmem₁, hmem₂⟩ := split_at hsub hsep
    have hE₂ : E₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hb := mem_box.mp (h₂ hp)
      have h1 := hv2.2.2.2.1 p ((hmem₂ _).mp hp).1
      have h2 := hfreelast p ((hmem₂ _).mp hp).1
      omega
    have hbases := (base_union_iff hc2 (by omega) h₁ h₂).mp hbase
    refine ⟨b - 2, E₁, E₂, hc2, by omega, h₁, h₂, rfl, ⟨hbases.1, fun v hv => ?_⟩,
      _root_.Or.inr ⟨by omega, hE₂⟩⟩
    have : Vis c b (E₁ ∪ E₂) v :=
      (vis_union_iff hc2 (by omega) h₁ h₂ v).mpr (_root_.Or.inl hv)
    have := hvisge v this
    have := hv.2.1
    omega
  · have hc1 : c ≤ b - 1 := by omega
    have hsep : ∀ p ∈ E, p.2 < b - 1 ∨ b - 1 ≤ p.1 := by
      intro p hp
      have hb := mem_box.mp (hsub hp)
      have h2 := hfreelast p hp
      omega
    obtain ⟨E₁, E₂, h₁, h₂, rfl, hmem₁, hmem₂⟩ := split_at hsub hsep
    have hE₂ : E₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hb := mem_box.mp (h₂ hp)
      omega
    have hbases := (base_union_iff hc1 (by omega) h₁ h₂).mp hbase
    refine ⟨b - 1, E₁, E₂, hc1, by omega, h₁, h₂, rfl, ⟨hbases.1, fun v hv => ?_⟩,
      _root_.Or.inl ⟨by omega, hE₂⟩⟩
    have hvv : Vis c b (E₁ ∪ E₂) v :=
      (vis_union_iff hc1 (by omega) h₁ h₂ v).mpr (_root_.Or.inl hv)
    have h1 := hvisge v hvv
    have h2 := hv.2.1
    have h0 := hv.1
    have hvb2 : v = b - 2 := by omega
    rw [hvb2] at hvv
    exact hv2 ⟨by omega, hvv⟩

/-! ### The shape with one arc at the last vertex -/

private theorem rtail_of_degree_one {c b : ℕ} (hcb : c < b) {E : Finset (ℕ × ℕ)} (h : RSatC c b E)
    (hd : degree E (b - 1) = 1) : Concat IsN (Wrap IsNlast) c b E := by
  classical
  obtain ⟨hsub, hnc, hdeg, hint, hsat, hR⟩ := h
  have hsimple : Simple E := simple_of_degree_le_one_at_last hdeg (by omega)
  have hbase : Base c b E := ⟨hsub, hnc, hsimple, hint⟩
  obtain ⟨r, hr, hrc, hrb, hru⟩ := arcs_right_one hsub (by omega) hd
  have hsep : ∀ p ∈ E, p.2 < r ∨ r ≤ p.1 := by
    intro p hp
    have hb := mem_box.mp (hsub hp)
    by_cases hpr : p = (r, b - 1)
    · subst hpr
      simp only
      omega
    have hd' := hsimple p hp _ hr hpr
    simp only at hd'
    by_contra hcon
    push Not at hcon
    have hp2 : p.2 ≠ b - 1 := by
      intro he
      exact hpr (Prod.ext (hru p.1 (by rw [← he]; exact hp)) he)
    exact hnc p hp _ hr (by simp only; omega)
  obtain ⟨E₁, E₂, h₁, h₂, rfl, hmem₁, hmem₂⟩ := split_at hsub hsep
  have hrE₂ : (r, b - 1) ∈ E₂ := (hmem₂ _).mpr ⟨hr, le_rfl⟩
  have hbases := (base_union_iff hrc (by omega) h₁ h₂).mp hbase
  have hvisE : ∀ v, Vis c r E₁ v → False := by
    intro v hv
    have hvv : Vis c b (E₁ ∪ E₂) v :=
      (vis_union_iff hrc (by omega) h₁ h₂ v).mpr (_root_.Or.inl hv)
    have := hR (by omega) v (visR_of_vis hvv)
    have := hv.2.1
    omega
  refine ⟨r, E₁, E₂, hrc, by omega, h₁, h₂, rfl, ⟨hbases.1, hvisE⟩, ?_⟩
  -- the right part is the arc `(r, b - 1)` over a stack whose last vertex may be visible
  set E₂' := E₂.erase (r, b - 1) with hE₂'
  have hE₂'sub : E₂' ⊆ box (r + 1) (b - 1) := by
    intro q hq
    rw [hE₂', Finset.mem_erase] at hq
    have hb := mem_box.mp (h₂ hq.2)
    have hq2 : q.2 ≠ b - 1 := by
      intro he
      exact hq.1 (Prod.ext (hru q.1 (by rw [← he]; exact ((hmem₂ _).mp hq.2).1)) he)
    have hq1 : q.1 ≠ r := by
      intro he
      have := hsimple q ((hmem₂ _).mp hq.2).1 _ hr hq.1
      simp only at this
      omega
    exact mem_box.mpr ⟨by omega, by omega, by omega⟩
  have hins : E₂ = insert (r, b - 1) E₂' := (Finset.insert_erase hrE₂).symm
  refine ⟨E₂', by omega, hE₂'sub, hins, ?_⟩
  have hb₂ : Base r b (insert (r, b - 1) E₂') := by rw [← hins]; exact hbases.2
  have hiff := (base_insert_iff (a := r) (b := b) (by omega) hE₂'sub).mp hb₂
  refine ⟨hiff.1, fun v hv => ?_⟩
  -- a visible vertex of the interior is visible from the right in `E`
  by_contra hcon
  have hfree : Free (E₁ ∪ E₂) v := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · have hb := mem_box.mp (h₁ hp)
      have := hv.1
      constructor <;> omega
    · rw [hins] at hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · have := hv.1
        have := hv.2.1
        constructor <;> (simp only; omega)
      · exact hv.2.2.1 p hp
  have hvisR : VisR c b (E₁ ∪ E₂) v := by
    refine ⟨by have := hv.1; omega, by have := hv.2.1; omega, hfree, ?_⟩
    rintro ⟨p, hp, h1, h2, h3⟩
    rcases Finset.mem_union.mp hp with hp | hp
    · have hb := mem_box.mp (h₁ hp)
      have := hv.1
      omega
    · refine hv.2.2.2 ⟨p, ?_, h1, h2⟩
      rw [hE₂', Finset.mem_erase]
      refine ⟨fun he => ?_, hp⟩
      rw [he] at h3
      simp only at h3
      omega
  have := hR (by omega) v hvisR
  have := hv.2.1
  omega

/-! ### The shape with two arcs at the last vertex -/

private theorem rtail_of_degree_two {c b : ℕ} (hcb : c < b) {E : Finset (ℕ × ℕ)} (h : RSatC c b E)
    (hd : degree E (b - 1) = 2) : Concat IsS RightTwo c b E := by
  classical
  obtain ⟨hsub, hnc, hdeg, hint, hsat, hR⟩ := h
  obtain ⟨r, s, hrs, hr, hs, hrc, hsb, hru⟩ := arcs_right_two hsub (by omega) hd
  have hcapone : ∀ v, v + 1 < b → degree E v ≤ 1 := by
    intro v hv
    have := hdeg v
    rw [capR, ite_eq_right (by omega)] at this
    exact this
  have hdegr : ∀ p ∈ E, p ≠ (r, b - 1) → ¬ (p.1 = r ∨ p.2 = r) := by
    intro p hp hne
    exact arc_unique_at hr hp (fun he => hne he.symm) (_root_.Or.inl rfl) (hcapone r (by omega))
  have hdegs : ∀ p ∈ E, p ≠ (s, b - 1) → ¬ (p.1 = s ∨ p.2 = s) := by
    intro p hp hne
    exact arc_unique_at hs hp (fun he => hne he.symm) (_root_.Or.inl rfl) (hcapone s (by omega))
  -- no arc straddles `r`
  have hsep : ∀ p ∈ E, p.2 < r ∨ r ≤ p.1 := by
    intro p hp
    have hb := mem_box.mp (hsub hp)
    by_contra hcon
    push Not at hcon
    by_cases hpr : p = (r, b - 1)
    · subst hpr
      simp only at hcon
      omega
    have hne := hdegr p hp hpr
    push Not at hne
    have hp2 : p.2 ≠ b - 1 := by
      intro he
      have hpe : (p.1, b - 1) = p := Prod.ext rfl he.symm
      rcases hru p.1 (by rw [hpe]; exact hp) with h | h
      · exact hpr (Prod.ext h he)
      · exact (hdegs p hp (by intro he'; exact hpr (by rw [he'] at hpe ⊢; omega)))
          (_root_.Or.inl h)
    exact hnc p hp _ hr (by simp only; omega)
  obtain ⟨E₁, E₂, h₁, h₂, rfl, hmem₁, hmem₂⟩ := split_at hsub hsep
  have hrE₂ : (r, b - 1) ∈ E₂ := (hmem₂ _).mpr ⟨hr, le_rfl⟩
  have hsE₂ : (s, b - 1) ∈ E₂ := (hmem₂ _).mpr ⟨hs, by omega⟩
  -- the left part is a saturated stack
  have hfree₁ : ∀ v, c ≤ v → v < r → Free E₁ v → Free (E₁ ∪ E₂) v := by
    intro v hv1 hv2 hf p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hf p hp
    · have := mem_box.mp (h₂ hp)
      constructor <;> omega
  have hcross₁ : ∀ p ∈ E₁ ∪ E₂, ∀ u v, c ≤ u → u < v → v < r → Cross u v p → p ∈ E₁ := by
    intro p hp u v hu huv hv hc
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hp
    · have := mem_box.mp (h₂ hp)
      unfold Cross at hc
      omega
  have hisS : IsS c r E₁ := by
    refine ⟨piece_base h₁ Finset.subset_union_left hnc hdeg hint le_rfl (by omega) hfree₁
      hcross₁ (fun v h1 h2 => by rw [capR, ite_eq_right (by omega)]), fun u v hu hv huv => ?_⟩
    have hvu : Vis c b (E₁ ∪ E₂) u := by
      refine ⟨hu.1, by have := hu.2.1; omega, hfree₁ u hu.1 hu.2.1 hu.2.2.1, ?_⟩
      rintro ⟨p, hp, h3, h4⟩
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hu.2.2.2 ⟨p, hp, h3, h4⟩
      · have := mem_box.mp (h₂ hp)
        have := hu.2.1
        omega
    have hvv : Vis c b (E₁ ∪ E₂) v := by
      refine ⟨by have := hv.1; omega, by have := hv.2.1; omega,
        hfree₁ v hv.1 hv.2.1 hv.2.2.1, ?_⟩
      rintro ⟨p, hp, h3, h4⟩
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hv.2.2.2 ⟨p, hp, h3, h4⟩
      · have := mem_box.mp (h₂ hp)
        have := hv.2.1
        omega
    exact hsat u v hvu hvv huv
  refine ⟨r, E₁, E₂, hrc, by omega, h₁, h₂, rfl, hisS, ?_⟩
  -- the right part consists of the two arcs at the last vertex and their interiors
  set E₂' := E₂.erase (r, b - 1) with hE₂'
  have hmemE₂ : ∀ p ∈ E₂, p ∈ E₁ ∪ E₂ ∧ r ≤ p.1 := fun p hp => (hmem₂ p).mp hp
  have hE₂'sub : E₂' ⊆ box (r + 1) b := by
    intro q hq
    rw [hE₂', Finset.mem_erase] at hq
    have hb := mem_box.mp (h₂ hq.2)
    have hrq := (hmemE₂ q hq.2).2
    have hq1 : q.1 ≠ r := by
      intro he
      exact hdegr q (hmemE₂ q hq.2).1 hq.1 (_root_.Or.inl he)
    exact mem_box.mpr ⟨by omega, by omega, by omega⟩
  have hins : E₂ = insert (r, b - 1) E₂' := (Finset.insert_erase hrE₂).symm
  have hE₂'mem : ∀ p ∈ E₂', p ∈ E₁ ∪ E₂ := by
    intro p hp
    rw [hE₂', Finset.mem_erase] at hp
    exact (hmemE₂ p hp.2).1
  have hsE₂' : (s, b - 1) ∈ E₂' := by
    rw [hE₂', Finset.mem_erase]
    exact ⟨by intro he; simp only [Prod.mk.injEq] at he; omega, hsE₂⟩
  refine ⟨E₂', by omega, hE₂'sub, hins, ?_⟩
  -- split the interior of the outer arc at `s`
  have hseps : ∀ p ∈ E₂', p.2 < s ∨ s ≤ p.1 := by
    intro p hp
    have hpE := hE₂'mem p hp
    rw [hE₂', Finset.mem_erase] at hp
    have hb := mem_box.mp (h₂ hp.2)
    by_contra hcon
    push Not at hcon
    have hp2 : p.2 ≠ b - 1 := by
      intro he
      have hpe : (p.1, b - 1) = p := Prod.ext rfl he.symm
      rcases hru p.1 (by rw [hpe]; exact (hmemE₂ p hp.2).1) with h | h
      · exact hp.1 (Prod.ext h he)
      · omega
    have hp2s : p.2 ≠ s := by
      intro he
      refine hdegs p (hmemE₂ p hp.2).1 (fun hpe => ?_) (_root_.Or.inr he)
      rw [hpe] at he
      simp only at he
      omega
    exact hnc p (hmemE₂ p hp.2).1 _ hs (by simp only; omega)
  obtain ⟨E₃, E₄, h₃, h₄, hE₂eq, hmem₃, hmem₄⟩ := split_at hE₂'sub hseps
  have hsE₄ : (s, b - 1) ∈ E₄ := (hmem₄ _).mpr ⟨hsE₂', le_rfl⟩
  have hsplit : ∀ p ∈ E₁ ∪ E₂, p ∈ E₁ ∨ p = (r, b - 1) ∨ p ∈ E₃ ∨ p ∈ E₄ := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact _root_.Or.inl hp
    rw [hins] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact _root_.Or.inr (_root_.Or.inl rfl)
    · rw [hE₂eq] at hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inl hp))
      · exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inr hp))
  have hb₁ : ∀ p ∈ E₁, c ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < r := fun p hp => mem_box.mp (h₁ hp)
  have hb₃ : ∀ p ∈ E₃, r + 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < s := fun p hp => mem_box.mp (h₃ hp)
  have hb₄ : ∀ p ∈ E₄, s ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < b := fun p hp => mem_box.mp (h₄ hp)
  refine ⟨s, E₃, E₄, by omega, by omega, h₃, h₄, hE₂eq, ?_, ?_⟩
  · -- the region between the two arcs is a saturated stack
    refine piece_isS h₃ (fun p hp => hE₂'mem p ((hmem₃ p).mp hp).1) hnc hdeg hint (by omega)
      (by omega) ?_ ?_ (fun v h1 h2 => by rw [capR, ite_eq_right (by omega)]) ?_
    · intro v hv1 hv2 hf p hp
      rcases hsplit p hp with hp' | hp' | hp' | hp'
      · have := hb₁ p hp'
        constructor <;> omega
      · subst hp'
        constructor <;> (simp only; omega)
      · exact hf p hp'
      · have := hb₄ p hp'
        constructor <;> omega
    · intro p hp u v hu huv hv hc
      unfold Cross at hc
      rcases hsplit p hp with hp' | hp' | hp' | hp'
      · have := hb₁ p hp'
        omega
      · subst hp'
        simp only at hc
        omega
      · exact hp'
      · have := hb₄ p hp'
        omega
    · intro v hv1 hv2 hf
      exact ⟨(r, b - 1), Finset.mem_union_right _ hrE₂, by simp only; omega,
        by simp only; omega⟩
  · -- the inner arc with its interior
    set E₄' := E₄.erase (s, b - 1) with hE₄'
    have hE₄'sub : E₄' ⊆ box (s + 1) (b - 1) := by
      intro q hq
      rw [hE₄', Finset.mem_erase] at hq
      have hb := hb₄ q hq.2
      have hq2 : q.2 ≠ b - 1 := by
        intro he
        have hqe : (q.1, b - 1) = q := Prod.ext rfl he.symm
        rcases hru q.1 (by rw [hqe]; exact hE₂'mem q ((hmem₄ q).mp hq.2).1) with h | h
        · omega
        · exact hq.1 (Prod.ext h he)
      have hq1 : q.1 ≠ s := by
        intro he
        exact hdegs q (hE₂'mem q ((hmem₄ q).mp hq.2).1) hq.1 (_root_.Or.inl he)
      exact mem_box.mpr ⟨by omega, by omega, by omega⟩
    have hins₄ : E₄ = insert (s, b - 1) E₄' := (Finset.insert_erase hsE₄).symm
    refine ⟨E₄', by omega, hE₄'sub, hins₄, ?_⟩
    have hE₄'mem : ∀ p ∈ E₄', p ∈ E₁ ∪ E₂ := by
      intro p hp
      rw [hE₄', Finset.mem_erase] at hp
      exact hE₂'mem p ((hmem₄ p).mp hp.2).1
    have hb₄' : ∀ p ∈ E₄', s + 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < b - 1 :=
      fun p hp => mem_box.mp (hE₄'sub hp)
    refine piece_isS hE₄'sub hE₄'mem hnc hdeg hint (by omega) (by omega) ?_ ?_
      (fun v h1 h2 => by rw [capR, ite_eq_right (by omega)]) ?_
    · intro v hv1 hv2 hf p hp
      rcases hsplit p hp with hp' | hp' | hp' | hp'
      · have := hb₁ p hp'
        constructor <;> omega
      · subst hp'
        constructor <;> (simp only; omega)
      · have := hb₃ p hp'
        constructor <;> omega
      · rw [hins₄] at hp'
        rcases Finset.mem_insert.mp hp' with rfl | hp'
        · constructor <;> (simp only; omega)
        · exact hf p hp'
    · intro p hp u v hu huv hv hc
      unfold Cross at hc
      rcases hsplit p hp with hp' | hp' | hp' | hp'
      · have := hb₁ p hp'
        omega
      · subst hp'
        simp only at hc
        omega
      · have := hb₃ p hp'
        omega
      · rw [hins₄] at hp'
        rcases Finset.mem_insert.mp hp' with rfl | hp'
        · simp only at hc
          omega
        · exact hp'
    · intro v hv1 hv2 hf
      exact ⟨(s, b - 1), Finset.mem_union_right _ hsE₂, by simp only; omega,
        by simp only; omega⟩

/-! ### The three shapes are saturated -/

private theorem rsatC_of_shape_one {c b : ℕ} {E : Finset (ℕ × ℕ)}
    (h : Concat IsN (Or Pt1 Pt2) c b E) :
    RSatC c b E := by
  obtain ⟨w, E₁, E₂, hcw, hwb, h₁, h₂, rfl, hN, hPt⟩ := h
  have hE₂ : E₂ = ∅ := by
    rcases hPt with ⟨-, he⟩ | ⟨-, he⟩ <;> exact he
  have hbw : b = w + 1 ∨ b = w + 2 := by
    rcases hPt with ⟨he, -⟩ | ⟨he, -⟩
    · exact _root_.Or.inl he
    · exact _root_.Or.inr he
  subst hE₂
  have hbase := (base_union_iff hcw hwb h₁ (by simp)).mpr ⟨hN.1, base_empty w b⟩
  have hb₁ : ∀ p ∈ E₁, c ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < w := fun p hp => mem_box.mp (h₁ hp)
  have hvis : ∀ v, Vis c b (E₁ ∪ ∅) v → w ≤ v := by
    intro v hv
    rcases (vis_union_iff hcw hwb h₁ (by simp) v).mp hv with hv' | hv'
    · exact absurd hv' (hN.2 v)
    · exact hv'.1
  refine ⟨hbase.1, hbase.2.1, fun v => ?_, hbase.2.2.2, fun u v hu hv huv => ?_, fun hd v hv => ?_⟩
  · have := simple_iff_degree_le_one.mp hbase.2.2.1 v
    have h2 : 1 ≤ capR b v := by
      rw [capR]
      split_ifs <;> omega
    omega
  · have h1 := hvis u hu
    have h2 := hvis v hv
    have h3 := hv.2.1
    have h4 : b ≤ w + 2 := by rcases hbw with h | h <;> omega
    omega
  · -- every vertex visible from the right lies in the last group
    have hvv : Vis c b (E₁ ∪ ∅) v := by
      refine ⟨hv.1, hv.2.1, hv.2.2.1, ?_⟩
      rintro ⟨p, hp, h3, h4⟩
      rw [Finset.union_empty] at hp
      exact hv.2.2.2 ⟨p, Finset.mem_union_left _ hp, h3, h4, by have := hb₁ p hp; omega⟩
    have h5 := hvis v hvv
    have h6 : b ≤ w + 2 := by rcases hbw with h | h <;> omega
    omega

private theorem rsatC_of_shape_two {c b : ℕ} {E : Finset (ℕ × ℕ)}
    (h : Concat IsN (Wrap IsNlast) c b E) : RSatC c b E := by
  obtain ⟨r, E₁, E₂, hcr, hrb, h₁, h₂, rfl, hN, hW⟩ := h
  obtain ⟨E₂', hr3, hE₂', rfl, hNl⟩ := hW
  have hspan : (r, b - 1) ∈ insert (r, b - 1) E₂' := Finset.mem_insert_self _ _
  have hb₁ : ∀ p ∈ E₁, c ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < r := fun p hp => mem_box.mp (h₁ hp)
  have hb₂' : ∀ p ∈ E₂', r + 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < b - 1 :=
    fun p hp => mem_box.mp (hE₂' hp)
  have hb₂ : Base r b (insert (r, b - 1) E₂') :=
    (base_insert_iff hr3 hE₂').mpr ⟨hNl.1, fun u v hu hv huv => by
      have h1 := hNl.2 u hu
      have h2 := hNl.2 v hv
      omega⟩
  have hbase := (base_union_iff hcr hrb h₁ h₂).mpr ⟨hN.1, hb₂⟩
  refine ⟨hbase.1, hbase.2.1, fun v => ?_, hbase.2.2.2, fun u v hu hv huv => ?_,
    fun hd v hv => ?_⟩
  · have := simple_iff_degree_le_one.mp hbase.2.2.1 v
    have h2 : 1 ≤ capR b v := by
      rw [capR]
      split_ifs <;> omega
    omega
  · rcases (vis_union_iff hcr hrb h₁ h₂ u).mp hu with hu' | hu'
    · exact hN.2 u hu'
    · exact not_vis_insert hr3 u hu'
  · -- a vertex visible from the right is the last vertex of the inner stack
    by_contra hcon
    have hfree : Free (E₁ ∪ insert (r, b - 1) E₂') v := hv.2.2.1
    rcases Nat.lt_or_ge v r with hvr | hvr
    · -- `v` lies to the left of the arc, so it is visible, contradicting `IsN`
      refine hN.2 v ⟨hv.1, hvr, fun p hp => hfree p (Finset.mem_union_left _ hp), ?_⟩
      rintro ⟨p, hp, h3, h4⟩
      exact hv.2.2.2 ⟨p, Finset.mem_union_left _ hp, h3, h4, by have := hb₁ p hp; omega⟩
    · -- `v` lies inside the arc
      have hvr' : v ≠ r := by
        intro he
        exact (hfree _ (Finset.mem_union_right _ hspan)).1 he.symm
      have hvb : v ≠ b - 1 := by
        intro he
        exact (hfree _ (Finset.mem_union_right _ hspan)).2 he.symm
      refine absurd (hNl.2 v ⟨by omega, by have := hv.2.1; omega,
        fun p hp => hfree p (Finset.mem_union_right _ (Finset.mem_insert_of_mem hp)), ?_⟩) ?_
      · rintro ⟨p, hp, h3, h4⟩
        exact hv.2.2.2 ⟨p, Finset.mem_union_right _ (Finset.mem_insert_of_mem hp), h3, h4,
          by have := hb₂' p hp; omega⟩
      · omega

/-- **A block is a stack without visible vertices.**

Source: derived here. -/
theorem blk_isN {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : Blk a b D) : IsN a b D := by
  obtain ⟨D', hab, hD', rfl, hS⟩ := h
  exact ⟨(base_insert_iff hab hD').mpr ⟨hS.1, hS.2⟩, not_vis_insert_span (by omega)⟩

/-- **A block spans its interval.**

Source: derived here. -/
theorem blk_bounds {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : Blk a b D) :
    a + 3 ≤ b ∧ (a, b - 1) ∈ D ∧ ∀ p ∈ D, a ≤ p.1 ∧ p.2 < b := by
  obtain ⟨D', hab, hD', rfl, hS⟩ := h
  refine ⟨hab, Finset.mem_insert_self _ _, fun p hp => ?_⟩
  rcases Finset.mem_insert.mp hp with rfl | hp
  · simp only
    omega
  · have := mem_box.mp (hD' hp)
    omega

/-- **The third shape is saturated.** -/
private theorem rsatC_of_shape_three {c b : ℕ} {E : Finset (ℕ × ℕ)}
    (h : Concat IsS RightTwo c b E) : RSatC c b E := by
  obtain ⟨r, E₁, E₂, hcr, hrb, h₁, h₂, rfl, hS, hW⟩ := h
  obtain ⟨Y, hr3, hY, rfl, hcon⟩ := hW
  obtain ⟨s, E₃, E₄, hrs, hsb, h₃, h₄, rfl, hS₃, hBlk⟩ := hcon
  obtain ⟨hs3, hsmem, hsb'⟩ := blk_bounds hBlk
  have hN₄ : IsN s b E₄ := blk_isN hBlk
  -- the inner structure of the outer arc is a saturated stack
  have hYsub : E₃ ∪ E₄ ⊆ box (r + 1) b := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp' | hp'
    · exact box_mono (by omega) (by omega) (h₃ hp')
    · exact box_mono (by omega) (by omega) (h₄ hp')
  have hYbase : Base (r + 1) b (E₃ ∪ E₄) :=
    (base_union_iff (by omega) (by omega) h₃ h₄).mpr ⟨hS₃.1, hN₄.1⟩
  have hYstrong : Strong (r + 1) b (E₃ ∪ E₄) :=
    strong_union_right h₃ h₄ (strong_of_isS hS₃) (strong_of_isN hN₄) (closed_of_isN hN₄)
  -- the whole right part
  have hins : ∀ p ∈ insert (r, b - 1) (E₃ ∪ E₄), r ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < b := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simp only
      omega
    · have := mem_box.mp (hYsub hp)
      omega
  have h₂' : insert (r, b - 1) (E₃ ∪ E₄) ⊆ box r b := fun p hp => mem_box.mpr (hins p hp)
  have hstrong₂ : Strong r b (insert (r, b - 1) (E₃ ∪ E₄)) := by
    refine strong_insert_span (a' := r + 1) (b' := b) hYstrong
      (fun v h1 h2 h3 => ⟨by omega, by omega⟩)
  have hYsubr : E₃ ∪ E₄ ⊆ box r b := fun p hp => box_mono (by omega) (by omega) (hYsub hp)
  have hnc₂ : IsNoncrossing (insert (r, b - 1) (E₃ ∪ E₄)) :=
    (noCross_insert_span hYsubr).mpr hYbase.2.1
  have hclosed₂ : ExtZ r b (insert (r, b - 1) (E₃ ∪ E₄)) := closed_insert_span (by omega)
  -- the two parts together
  have hsub : E₁ ∪ insert (r, b - 1) (E₃ ∪ E₄) ⊆ box c b := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp' | hp'
    · exact box_mono (by omega) (by omega) (h₁ hp')
    · exact box_mono (by omega) le_rfl (h₂' hp')
  have hnc : IsNoncrossing (E₁ ∪ insert (r, b - 1) (E₃ ∪ E₄)) := noCross_union h₁ h₂' hS.1.2.1 hnc₂
  have hstrong : Strong c b (E₁ ∪ insert (r, b - 1) (E₃ ∪ E₄)) :=
    strong_union_right h₁ h₂' (strong_of_isS hS) hstrong₂ hclosed₂
  refine ⟨hsub, hnc, fun v => ?_, fun u v hu hv huv fu fv =>
    _root_.Or.inl (hstrong u v hu huv hv fu fv), fun u v hu hv huv => ?_, fun hd v hv => ?_⟩
  · -- degrees
    rw [degree_union h₁ h₂']
    have hd₁ : degree E₁ v ≤ 1 := simple_iff_degree_le_one.mp hS.1.2.2.1 v
    have hd₂ : degree (insert (r, b - 1) (E₃ ∪ E₄)) v ≤ capR b v := by
      by_cases hv : v + 1 = b
      · have hv1 : v = b - 1 := by omega
        subst hv1
        rw [capR, ite_eq_left hv]
        have hdY : degree (E₃ ∪ E₄) (b - 1) ≤ 1 := by
          rw [degree_union h₃ h₄]
          have e3 : degree E₃ (b - 1) = 0 := by
            rw [degree_eq_zero_iff]
            intro p hp
            have := mem_box.mp (h₃ hp)
            constructor <;> omega
          have e4 : degree E₄ (b - 1) ≤ 1 := simple_iff_degree_le_one.mp hN₄.1.2.2.1 (b - 1)
          omega
        have hnot : (r, b - 1) ∉ E₃ ∪ E₄ := by
          intro hm
          have := mem_box.mp (hYsub hm)
          simp only at this
          omega
        rw [degree_insert_self hnot (_root_.Or.inr rfl)]
        simp only
        omega
      · rw [capR, ite_eq_right hv]
        by_cases hvr : v = r
        · have hdY : degree (E₃ ∪ E₄) v = 0 := by
            rw [degree_eq_zero_iff]
            intro p hp
            have := mem_box.mp (hYsub hp)
            constructor <;> omega
          have hnot : (r, b - 1) ∉ E₃ ∪ E₄ := by
            intro hm
            have := mem_box.mp (hYsub hm)
            simp only at this
            omega
          rw [hvr, degree_insert_self hnot (_root_.Or.inl rfl), ← hvr, hdY]
        · rw [degree_insert_other (by simp only; omega), degree_union h₃ h₄]
          have e3 : degree E₃ v ≤ 1 := simple_iff_degree_le_one.mp hS₃.1.2.2.1 v
          have e4 : degree E₄ v ≤ 1 := simple_iff_degree_le_one.mp hN₄.1.2.2.1 v
          have : degree E₃ v = 0 ∨ degree E₄ v = 0 := by
            by_cases hvs : v < s
            · right
              rw [degree_eq_zero_iff]
              intro p hp
              have := mem_box.mp (h₄ hp)
              constructor <;> omega
            · left
              rw [degree_eq_zero_iff]
              intro p hp
              have := mem_box.mp (h₃ hp)
              constructor <;> omega
          omega
    have hzero : degree E₁ v = 0 ∨ degree (insert (r, b - 1) (E₃ ∪ E₄)) v = 0 := by
      by_cases hvr : v < r
      · right
        rw [degree_eq_zero_iff]
        intro p hp
        have := hins p hp
        constructor <;> omega
      · left
        rw [degree_eq_zero_iff]
        intro p hp
        have := mem_box.mp (h₁ hp)
        constructor <;> omega
    have h1 : 1 ≤ capR b v := by
      rw [capR]
      split_ifs <;> omega
    omega
  · -- two visible vertices are two apart only inside the left stack
    rcases (vis_union_iff hcr hrb h₁ h₂' u).mp hu with hu' | hu'
    · rcases (vis_union_iff hcr hrb h₁ h₂' v).mp hv with hv' | hv'
      · exact hS.2 u v hu' hv' huv
      · exact not_vis_insert_span (by omega) v hv'
    · exact not_vis_insert_span (by omega) u hu'
  · -- the last vertex has two arcs, so this case is vacuous
    exfalso
    have hnot : (r, b - 1) ∉ E₃ ∪ E₄ := by
      intro hm
      have := mem_box.mp (hYsub hm)
      simp only at this
      omega
    have h1 : degree (E₃ ∪ E₄) (b - 1) = degree E₃ (b - 1) + degree E₄ (b - 1) :=
      degree_union h₃ h₄ (b - 1)
    have h2 : 0 < degree E₄ (b - 1) :=
      degree_pos_of_mem (D := E₄) (p := (s, b - 1)) hsmem (_root_.Or.inr rfl)
    have h3 : degree (E₁ ∪ insert (r, b - 1) (E₃ ∪ E₄)) (b - 1) =
        degree E₁ (b - 1) + degree (insert (r, b - 1) (E₃ ∪ E₄)) (b - 1) :=
      degree_union h₁ h₂' (b - 1)
    rw [degree_insert_self hnot (_root_.Or.inr rfl)] at h3
    simp only at h3
    rw [h3] at hd
    omega

/-- **The three shapes of a stack whose last vertex has capacity two.**

Source: derived here. -/
theorem rsatC_iff {c b : ℕ} (hcb : c < b) (E : Finset (ℕ × ℕ)) : RSatC c b E ↔ RTail c b E := by
  constructor
  · intro h
    rcases Nat.lt_or_ge (degree E (b - 1)) 1 with hd | hd
    · exact _root_.Or.inl (rtail_of_degree_zero hcb h (by omega))
    rcases Nat.lt_or_ge (degree E (b - 1)) 2 with hd2 | hd2
    · exact _root_.Or.inr (_root_.Or.inl (rtail_of_degree_one hcb h (by omega)))
    · have hle : degree E (b - 1) ≤ 2 := by
        have := h.2.2.1 (b - 1)
        rw [capR, ite_eq_left (by omega)] at this
        exact this
      exact _root_.Or.inr (_root_.Or.inr (rtail_of_degree_two hcb h (by omega)))
  · rintro (h | h | h)
    · exact rsatC_of_shape_one h
    · exact rsatC_of_shape_two h
    · exact rsatC_of_shape_three h

/-! ### Type `A₂` -/

/-- **The structures of type $A_2$ are saturated extended stacks.**

Source: derived here. -/
theorem famA2_esatC {a b : ℕ} (hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)} (h : FamA2 a b D) :
    ESatC a b D := by
  obtain ⟨Y, hab3, hY, rfl, hcon⟩ := h
  obtain ⟨c, D₁, D₂, hac, hcb, h₁, h₂, rfl, hBlk, hNl⟩ := hcon
  obtain ⟨hc3, hcmem, hcb'⟩ := blk_bounds hBlk
  have hN₁ : IsN a c D₁ := blk_isN hBlk
  have hb₁ : ∀ p ∈ D₁, a ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < c := fun p hp => mem_box.mp (h₁ hp)
  have hb₂ : ∀ p ∈ D₂, c ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < b - 1 := fun p hp => mem_box.mp (h₂ hp)
  have hYsub : D₁ ∪ D₂ ⊆ box a b := fun p hp => box_mono le_rfl (by omega) (hY hp)
  have hnotY : (a, b - 1) ∉ D₁ ∪ D₂ := by
    intro hm
    have := mem_box.mp (hY hm)
    simp only at this
    omega
  have hstrongY : Strong a (b - 1) (D₁ ∪ D₂) :=
    strong_union_left h₁ h₂ (strong_of_isN hN₁) (strong_of_isNlast hNl) (closed_of_isN hN₁)
  have hstrong : Strong a b (insert (a, b - 1) (D₁ ∪ D₂)) :=
    strong_insert_span (a' := a) (b' := b - 1) hstrongY (fun v h1 h2 h3 => ⟨by omega, by omega⟩)
  have hsub : insert (a, b - 1) (D₁ ∪ D₂) ⊆ box a b := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact mem_box.mpr ⟨le_rfl, by simp only; omega, by simp only; omega⟩
    · exact hYsub hp
  have hnc : IsNoncrossing (insert (a, b - 1) (D₁ ∪ D₂)) :=
    (noCross_insert_span hYsub).mpr (noCross_union h₁ h₂ hN₁.1.2.1 hNl.1.2.1)
  rw [esatC_iff_local (by omega)]
  refine ⟨hsub, hnc, fun v => ?_, intSat_insert_span hstrong, fun u v hu hv huv =>
    not_vis_insert_span (by omega) u hu, fun hd v hv => ?_, fun hd v hv => ?_, fun hd _ => ?_⟩
  · -- degrees
    rw [capE]
    have hdY : degree (D₁ ∪ D₂) v = degree D₁ v + degree D₂ v := degree_union h₁ h₂ v
    have e1 : degree D₁ v ≤ 1 := simple_iff_degree_le_one.mp hN₁.1.2.2.1 v
    have e2 : degree D₂ v ≤ 1 := simple_iff_degree_le_one.mp hNl.1.2.2.1 v
    have ezero : degree D₁ v = 0 ∨ degree D₂ v = 0 := by
      by_cases hvc : v < c
      · right
        rw [degree_eq_zero_iff]
        intro p hp
        have := hb₂ p hp
        constructor <;> omega
      · left
        rw [degree_eq_zero_iff]
        intro p hp
        have := hb₁ p hp
        constructor <;> omega
    by_cases hv : v = a ∨ v + 1 = b
    · rw [ite_eq_left hv]
      rcases hv with rfl | hv
      · rw [degree_insert_self hnotY (_root_.Or.inl rfl)]
        have hz2 : degree D₂ v = 0 := by
          rw [degree_eq_zero_iff]
          intro p hp
          have := hb₂ p hp
          constructor <;> omega
        simp only
        omega
      · have hvb : v = b - 1 := by omega
        subst hvb
        rw [degree_insert_self hnotY (_root_.Or.inr rfl)]
        have d1 : degree D₁ (b - 1) = 0 := by
          rw [degree_eq_zero_iff]
          intro p hp
          have := hb₁ p hp
          constructor <;> omega
        have d2 : degree D₂ (b - 1) = 0 := by
          rw [degree_eq_zero_iff]
          intro p hp
          have := hb₂ p hp
          constructor <;> omega
        simp only
        omega
    · rw [ite_eq_right hv, degree_insert_other (by simp only; omega)]
      rcases ezero with hz | hz <;> omega
  · -- the left terminal has two arcs, so this case is vacuous
    exfalso
    have hnot : degree (insert (a, b - 1) (D₁ ∪ D₂)) a = degree (D₁ ∪ D₂) a + 1 :=
      degree_insert_self hnotY (_root_.Or.inl rfl)
    have h1 : degree (D₁ ∪ D₂) a = degree D₁ a + degree D₂ a := degree_union h₁ h₂ a
    have h2 : 0 < degree D₁ a :=
      degree_pos_of_mem (D := D₁) (p := (a, c - 1)) hcmem (_root_.Or.inl rfl)
    omega
  · -- a vertex visible from the right is the last vertex of the second piece
    have hfree := hv.2.2.1
    have hfreeY : Free (D₁ ∪ D₂) v := free_of_free_insert_span hfree
    obtain ⟨f₁, f₂⟩ := free_union.mp hfreeY
    have hva : v ≠ a := by
      intro he
      exact (hfree _ (Finset.mem_insert_self _ _)).1 he.symm
    have hvb : v ≠ b - 1 := by
      intro he
      exact (hfree _ (Finset.mem_insert_self _ _)).2 he.symm
    by_cases hvc : v < c
    · exfalso
      obtain ⟨p, hp, hp1, hp2⟩ :=
        extZ_iff_cov.mp (closed_of_isN hN₁) v (by have := hv.1; omega) hvc f₁
      have := hb₁ p hp
      exact hv.2.2.2 ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_left _ hp), hp1, hp2,
        by omega⟩
    · have := hNl.2 v ⟨by omega, by have := hv.2.1; omega, f₂, ?_⟩
      · omega
      · rintro ⟨p, hp, hp1, hp2⟩
        have := hb₂ p hp
        exact hv.2.2.2 ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_right _ hp), hp1, hp2,
          by omega⟩
  · -- the left terminal has two arcs, so the last condition is vacuous
    exfalso
    have hnot : degree (insert (a, b - 1) (D₁ ∪ D₂)) a = degree (D₁ ∪ D₂) a + 1 :=
      degree_insert_self hnotY (_root_.Or.inl rfl)
    have h1 : degree (D₁ ∪ D₂) a = degree D₁ a + degree D₂ a := degree_union h₁ h₂ a
    have h2 : 0 < degree D₁ a :=
      degree_pos_of_mem (D := D₁) (p := (a, c - 1)) hcmem (_root_.Or.inl rfl)
    omega

/-- **A saturated extended stack with two arcs at the left terminal, one at the right and an
arc joining them has type $A_2$.**

Source: derived here. -/
theorem famA2_of {a b : ℕ} (hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)} (h : ESatC a b D)
    (hda : degree D a = 2) (hdb : degree D (b - 1) = 1) (hspan : (a, b - 1) ∈ D) :
    FamA2 a b D := by
  classical
  rw [esatC_iff_local (by omega)] at h
  obtain ⟨hsub, hnc, hdeg, hint, hsat, hL, hR, hB⟩ := h
  obtain ⟨p, q, hpq, hp, hq, hap, hqb, hu⟩ := arcs_left_two hsub hda
  obtain ⟨m, hm, hma, hmb, hmu⟩ := arcs_right_one hsub (by omega) hdb
  have hmeq : a = m := hmu a hspan
  subst hmeq
  have hqeq : q = b - 1 := by
    rcases hu (b - 1) hspan with he | he
    · omega
    · omega
  subst hqeq
  have hcapone : ∀ v, a < v → v + 1 < b → degree D v ≤ 1 := by
    intro v h1 h2
    have := hdeg v
    rw [capE, ite_eq_right (by omega)] at this
    exact this
  -- every arc other than the two at the left terminal avoids `a` and `b - 1`
  have hother : ∀ r ∈ D, r ≠ (a, p) → r ≠ (a, b - 1) → a < r.1 ∧ r.2 < b - 1 := by
    intro r hr h1 h2
    have hb := mem_box.mp (hsub hr)
    constructor
    · rcases Nat.eq_or_lt_of_le hb.1 with he | he
      · rcases hu r.2 (by
          have : (a, r.2) = r := Prod.ext he rfl
          rw [this]
          exact hr) with h | h
        · exact absurd (Prod.ext he.symm h) h1
        · exact absurd (Prod.ext he.symm h) h2
      · exact he
    · rcases Nat.lt_or_ge r.2 (b - 1) with he | he
      · exact he
      · have hr2 : r.2 = b - 1 := by omega
        have hra := hmu r.1 (by
          have hre : (r.1, b - 1) = r := Prod.ext rfl hr2.symm
          rw [hre]
          exact hr)
        exact absurd (Prod.ext hra hr2 : r = (a, b - 1)) h2
  set D'' := D.erase (a, b - 1) with hD''
  have hmem'' : ∀ r ∈ D'', r ∈ D ∧ r ≠ (a, b - 1) := by
    intro r hr
    rw [hD'', Finset.mem_erase] at hr
    exact ⟨hr.2, hr.1⟩
  have hD''sub : D'' ⊆ box a (b - 1) := by
    intro r hr
    obtain ⟨hrD, hrne⟩ := hmem'' r hr
    have hb := mem_box.mp (hsub hrD)
    by_cases hrp : r = (a, p)
    · subst hrp
      exact mem_box.mpr ⟨le_rfl, by simp only; omega, by simp only; omega⟩
    · have := hother r hrD hrp hrne
      exact mem_box.mpr ⟨by omega, by omega, by omega⟩
  have hins : D = insert (a, b - 1) D'' := (Finset.insert_erase hspan).symm
  refine ⟨D'', by omega, hD''sub, hins, ?_⟩
  -- split at the right end of the inner arc at the left terminal
  have hsep : ∀ r ∈ D'', r.2 < p + 1 ∨ p + 1 ≤ r.1 := by
    intro r hr
    obtain ⟨hrD, hrne⟩ := hmem'' r hr
    have hb := mem_box.mp (hsub hrD)
    by_cases hrp : r = (a, p)
    · subst hrp
      simp only
      omega
    have hoth := hother r hrD hrp hrne
    have hne := arc_unique_at hp hrD (fun he => hrp he.symm) (_root_.Or.inr rfl)
      (hcapone p (by omega) (by omega))
    push Not at hne
    by_contra hcon
    push Not at hcon
    exact hnc _ hp r hrD (by simp only; omega)
  obtain ⟨D₁, D₂, h₁, h₂, hD''eq, hmem₁, hmem₂⟩ := split_at hD''sub hsep
  have hpD₁ : (a, p) ∈ D₁ := (hmem₁ _).mpr ⟨by
    rw [hD'', Finset.mem_erase]
    exact ⟨by intro he; simp only [Prod.mk.injEq] at he; omega, hp⟩, by simp only; omega⟩
  have hmemD : ∀ r ∈ D₁, r ∈ D := fun r hr => (hmem'' r ((hmem₁ r).mp hr).1).1
  have hmemD₂ : ∀ r ∈ D₂, r ∈ D := fun r hr => (hmem'' r ((hmem₂ r).mp hr).1).1
  refine ⟨p + 1, D₁, D₂, by omega, by omega, h₁, h₂, hD''eq, ?_, ?_⟩
  · -- the inner arc at the left terminal, with its interior
    set E := D₁.erase (a, p) with hE
    have hEsub : E ⊆ box (a + 1) p := by
      intro r hr
      rw [hE, Finset.mem_erase] at hr
      have hrD := hmemD r hr.2
      have hrne : r ≠ (a, b - 1) := (hmem'' r ((hmem₁ r).mp hr.2).1).2
      have hoth := hother r hrD hr.1 hrne
      have hb := mem_box.mp (h₁ hr.2)
      have hne := arc_unique_at hp hrD (fun he => hr.1 he.symm) (_root_.Or.inr rfl)
        (hcapone p (by omega) (by omega))
      push Not at hne
      exact mem_box.mpr ⟨by omega, by omega, by omega⟩
    refine ⟨E, by omega, hEsub, (Finset.insert_erase hpD₁).symm, ?_⟩
    refine piece_isS hEsub (fun r hr => hmemD r (Finset.mem_of_mem_erase hr)) hnc hdeg hint
      (by omega) (by omega) ?_ ?_ (fun v h1 h2 => by rw [capE, ite_eq_right (by omega)]) ?_
    · intro v hv1 hv2 hf r hr
      by_cases hrp : r = (a, p)
      · subst hrp
        constructor <;> (simp only; omega)
      by_cases hrs : r = (a, b - 1)
      · subst hrs
        constructor <;> (simp only; omega)
      have hoth := hother r hr hrp hrs
      rcases hsep r (by rw [hD'', Finset.mem_erase]; exact ⟨hrs, hr⟩) with hle | hle
      · refine hf r ?_
        rw [hE, Finset.mem_erase]
        exact ⟨hrp, (hmem₁ r).mpr ⟨by rw [hD'', Finset.mem_erase]; exact ⟨hrs, hr⟩, hle⟩⟩
      · have hb := mem_box.mp (hsub hr)
        constructor <;> omega
    · intro r hr u v hu huv hv hc
      unfold Cross at hc
      by_cases hrp : r = (a, p)
      · subst hrp
        simp only at hc
        omega
      by_cases hrs : r = (a, b - 1)
      · subst hrs
        simp only at hc
        omega
      have hoth := hother r hr hrp hrs
      rcases hsep r (by rw [hD'', Finset.mem_erase]; exact ⟨hrs, hr⟩) with hle | hle
      · rw [hE, Finset.mem_erase]
        exact ⟨hrp, (hmem₁ r).mpr ⟨by rw [hD'', Finset.mem_erase]; exact ⟨hrs, hr⟩, hle⟩⟩
      · omega
    · intro v hv1 hv2 hf
      exact ⟨(a, p), hp, by simp only; omega, by simp only; omega⟩
  · -- the interval between the inner arc and the right terminal
    have hmemD₂' : ∀ r ∈ D₂, p + 1 ≤ r.1 ∧ r.2 < b - 1 := by
      intro r hr
      have := mem_box.mp (h₂ hr)
      exact ⟨this.1, this.2.2⟩
    have hbase : Base (p + 1) (b - 1) D₂ := by
      refine piece_base h₂ hmemD₂ hnc hdeg hint (by omega) (by omega) ?_ ?_
        (fun v h1 h2 => by rw [capE, ite_eq_right (by omega)])
      · intro v hv1 hv2 hf r hr
        by_cases hrp : r = (a, p)
        · subst hrp
          constructor <;> (simp only; omega)
        by_cases hrs : r = (a, b - 1)
        · subst hrs
          constructor <;> (simp only; omega)
        have hoth := hother r hr hrp hrs
        rcases hsep r (by rw [hD'', Finset.mem_erase]; exact ⟨hrs, hr⟩) with hle | hle
        · have hb := mem_box.mp (hsub hr)
          constructor <;> omega
        · exact hf r ((hmem₂ r).mpr ⟨by rw [hD'', Finset.mem_erase]; exact ⟨hrs, hr⟩, hle⟩)
      · intro r hr u v hu huv hv hc
        unfold Cross at hc
        by_cases hrp : r = (a, p)
        · subst hrp
          simp only at hc
          omega
        by_cases hrs : r = (a, b - 1)
        · subst hrs
          simp only at hc
          omega
        have hoth := hother r hr hrp hrs
        rcases hsep r (by rw [hD'', Finset.mem_erase]; exact ⟨hrs, hr⟩) with hle | hle
        · omega
        · exact (hmem₂ r).mpr ⟨by rw [hD'', Finset.mem_erase]; exact ⟨hrs, hr⟩, hle⟩
    refine ⟨hbase, fun v hv => ?_⟩
    -- a visible vertex of the piece is visible from the right terminal in `D`
    have hfree : Free D v := by
      intro r hr
      by_cases hrp : r = (a, p)
      · subst hrp
        have := hv.1
        have := hv.2.1
        constructor <;> (simp only; omega)
      by_cases hrs : r = (a, b - 1)
      · subst hrs
        have := hv.1
        have := hv.2.1
        constructor <;> (simp only; omega)
      have hoth := hother r hr hrp hrs
      have hb := mem_box.mp (hsub hr)
      rcases hsep r (by rw [hD'', Finset.mem_erase]; exact ⟨hrs, hr⟩) with hle | hle
      · have := hv.1
        constructor <;> omega
      · exact hv.2.2.1 r ((hmem₂ r).mpr ⟨by rw [hD'', Finset.mem_erase]; exact ⟨hrs, hr⟩, hle⟩)
    have hvisR : VisR a b D v := by
      refine ⟨by have := hv.1; omega, by have := hv.2.1; omega, hfree, ?_⟩
      rintro ⟨r, hr, h1, h2, h3⟩
      by_cases hrp : r = (a, p)
      · subst hrp
        have := hv.1
        simp only at h1 h2
        omega
      by_cases hrs : r = (a, b - 1)
      · subst hrs
        simp only at h3
        omega
      have hoth := hother r hr hrp hrs
      rcases hsep r (by rw [hD'', Finset.mem_erase]; exact ⟨hrs, hr⟩) with hle | hle
      · have := hv.1
        omega
      · exact hv.2.2.2 ⟨r, (hmem₂ r).mpr ⟨by rw [hD'', Finset.mem_erase]; exact ⟨hrs, hr⟩, hle⟩,
          h1, h2⟩
    have := hR (by omega) v hvisR
    have := hv.2.1
    omega

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
