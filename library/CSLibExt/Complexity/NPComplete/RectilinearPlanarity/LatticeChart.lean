/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Chart
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.PlanarSites
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Scaling
import Mathlib.Tactic.FinCases

/-!
# Marking an integer chart

On the integer lattice an axis segment is the union of its endpoints and its strictly
intermediate sites. For a nonempty label type the chart conditions are equivalent to the
existence of consistent marks on these sites.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

variable {A : Type*} {x y z : ℤ × ℤ} {i : Fin 4} {E : A → A → Prop}

/-- A segment with a heading is nondegenerate and axis-parallel. -/
theorem Goes.axis (h : Goes x y i) : Axis x y := by
  fin_cases i <;> simp [Goes, Axis, Prod.ext_iff] at * <;> omega

/-- An integer axis segment has one of the four headings. -/
theorem Axis.goes (h : Axis x y) : ∃ i, Goes x y i := by
  suffices Goes x y 0 ∨ Goes x y 1 ∨ Goes x y 2 ∨ Goes x y 3 by
    rcases this with g | g | g | g <;> exact ⟨_, g⟩
  simp [Goes, Axis, Prod.ext_iff] at *
  omega

/-- For the indicated heading the closed lattice segment is its coordinate box. -/
theorem Goes.span (h : Goes x y i) : Span x y i = Set.uIcc x y := by
  ext z
  fin_cases i <;>
    simp [Span, Between, Goes, Set.uIcc, Prod.le_def, Prod.ext_iff] at * <;> omega

private theorem mark_on {p : Plot A} {a b : A} (h : p.Edge a b)
    (hz : z ∈ Set.uIcc (p.atSite a) (p.atSite b)) :
    (z = p.atSite a ∧ p.mark z = s(a,a)) ∨ (z = p.atSite b ∧ p.mark z = s(b,b)) ∨
    p.mark z = s(a,b) := by
  obtain ⟨i,h⟩ := h
  rw [← h.goes.span] at hz
  rcases hz with rfl | rfl | hz
  · exact .inl ⟨rfl, h.src⟩
  · exact .inr (.inl ⟨rfl, h.dst⟩)
  · exact .inr (.inr (h.inner _ hz))

/-- Any relation realized by marked segments has an integer chart
at those same sites. -/
theorem Plot.chart {p : Plot A} (h : ∀ ⦃a b⦄, E a b → p.Edge a b) : Chart E p.atSite := by
  refine ⟨fun _ _ he => (h he).choose_spec.goes.axis, ?_⟩
  intro a b c d he hf hn z hz
  have ha := mark_on (h he) hz.1
  have hb := mark_on (h hf) hz.2
  have hab := (h he).choose_spec.goes.axis.1
  have hcd := (h hf).choose_spec.goes.axis.1
  suffices (z = p.atSite a ∧ (a = c ∨ a = d)) ∨ (z = p.atSite b ∧ (b = c ∨ b = d)) by
    rcases this with h | h
    · exact ⟨a, .inl rfl, h.2, h.1⟩
    · exact ⟨b, .inr rfl, h.2, h.1⟩
  rcases ha with ⟨_, ha⟩ | ⟨_, ha⟩ | ha <;>
    rcases hb with ⟨_, hb⟩ | ⟨_, hb⟩ | hb <;>
    have := Sym2.eq_iff.mp (ha.symm.trans hb) <;> grind

variable {p : A → ℤ × ℤ}

private def mark (p : A → ℤ × ℤ) (a b : A) (z : ℤ × ℤ) :=
  if z = p a then s(a,a) else if z = p b then s(b,b) else s(a,b)

private theorem agree (h : Chart E p) {a b c d : A} (he : E a b) (hf : E c d)
    (hz : z ∈ Set.uIcc (p a) (p b)) (hw : z ∈ Set.uIcc (p c) (p d)) :
    mark p a b z = mark p c d z := by
  have hab := (h.axis he).1
  have hcd := (h.axis hf).1
  by_cases hn : s(a,b) = s(c,d)
  · have := Sym2.eq_iff.mp hn
    unfold mark
    grind
  obtain ⟨v,h₁,h₂,h₃⟩ := h.meet he hf hn z ⟨hz,hw⟩
  unfold mark
  grind

/-- For a nonempty label type, an integer chart admits consistent
marks for all the listed segments. -/
theorem Chart.plot [Nonempty A] (h : Chart E p) :
    ∃ q : Plot A, q.atSite = p ∧ ∀ ⦃a b⦄, E a b → q.Edge a b := by
  classical
  have choice (z : ℤ × ℤ) : ∃ m, ∀ ⦃a b⦄, E a b → z ∈ Set.uIcc (p a) (p b) →
      m = mark p a b z := by
    by_cases hx : ∃ a b, E a b ∧ z ∈ Set.uIcc (p a) (p b)
    · obtain ⟨a,b,he,hz⟩ := hx
      exact ⟨mark p a b z, fun _ _ hf hw => agree h he hf hz hw⟩
    · exact ⟨s(Classical.arbitrary A, Classical.arbitrary A),
        fun a b he hz => (hx ⟨a,b,he,hz⟩).elim⟩
  choose m hm using choice
  refine ⟨⟨p,m⟩, rfl, ?_⟩
  intro a b he
  obtain ⟨i,hi⟩ := (h.axis he).goes
  refine ⟨i, ?_, ?_, hi, ?_⟩
  · exact (hm (p a) he (by simp)).trans (by simp [mark])
  · exact (hm (p b) he (by simp)).trans (by simp [mark, (h.axis he).1.symm])
  · intro z hz
    change Between (p a) (p b) z i at hz
    apply (hm z he (by rw [← hi.span]; exact .inr (.inr hz))).trans
    simp [mark, hz.1.axis.1.symm, hz.2.axis.1]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
