/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Around

/-!
# Chains off a loop

Points joined by a chain of grid neighbours avoiding a closed walk have the same winding number.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition
open StatMech.Lattice

/- Two points off a closed list of unit steps that are grid neighbours have the same winding. -/
private theorem wind_eq_of_adj_off {S : List ((ℕ × ℕ) × (ℕ × ℕ))} (hc : Closed S) (hu : UnitSteps S)
    {p q : ℕ × ℕ} (hp : ∀ e ∈ S, e.1 ≠ p ∧ e.2 ≠ p) (hq : ∀ e ∈ S, e.1 ≠ q ∧ e.2 ≠ q)
    (hpq : GridAdj p q) :
    wind S ((p.1 : ℤ), (p.2 : ℤ)) = wind S ((q.1 : ℤ), (q.2 : ℤ)) := by
  obtain ⟨g, hgp, hgq⟩ := common_face hpq
  rw [← wind_around hc hu hp hgp, wind_around hc hu hq hgq]

/- **Winding along a chain.** Along a chain of grid neighbours off a closed list of unit steps,
the winding number is constant. -/
theorem wind_chain_off {S : List ((ℕ × ℕ) × (ℕ × ℕ))} (hc : Closed S) (hu : UnitSteps S) :
    ∀ {P : List (ℕ × ℕ)}, P.IsChain GridAdj → (∀ p ∈ P, ∀ e ∈ S, e.1 ≠ p ∧ e.2 ≠ p) →
      ∀ p ∈ P, ∀ q ∈ P, wind S ((p.1 : ℤ), (p.2 : ℤ)) = wind S ((q.1 : ℤ), (q.2 : ℤ)) := by
  intro P hP hoff
  suffices h : ∀ p ∈ P, ∀ a, P.head? = some a →
      wind S ((p.1 : ℤ), (p.2 : ℤ)) = wind S ((a.1 : ℤ), (a.2 : ℤ)) by
    intro p hp q hq
    obtain ⟨a, ha⟩ : ∃ a, P.head? = some a := by
      cases P with
      | nil => simp at hp
      | cons a _ => exact ⟨a, rfl⟩
    rw [h p hp a ha, h q hq a ha]
  induction P with
  | nil => simp
  | cons a P ih =>
    intro p hp b hb
    simp only [List.head?_cons, Option.some.injEq] at hb
    subst hb
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · cases P with
      | nil => simp at hp
      | cons c P =>
        obtain ⟨hac, hP'⟩ := List.isChain_cons_cons.mp hP
        rw [ih hP' (fun x hx => hoff x (List.mem_cons_of_mem _ hx)) p hp c rfl]
        exact (wind_eq_of_adj_off hc hu (hoff c (by simp)) (hoff a (by simp))
          (by simp only [GridAdj] at hac ⊢; omega))

/- `p` and `q` are joined by a chain of grid neighbours inside `R`. -/
def Reach (R : ℕ × ℕ → Prop) (p q : ℕ × ℕ) : Prop :=
  ∃ P : List (ℕ × ℕ), P.IsChain GridAdj ∧ P.head? = some p ∧ P.getLast? = some q ∧ ∀ c ∈ P, R c

theorem Reach.refl {R : ℕ × ℕ → Prop} {p : ℕ × ℕ} (hp : R p) : Reach R p p :=
  ⟨[p], List.isChain_singleton _, rfl, rfl, by simpa using hp⟩

theorem Reach.symm {R : ℕ × ℕ → Prop} {p q : ℕ × ℕ} (h : Reach R p q) : Reach R q p := by
  obtain ⟨P, hc, hh, hl, hR⟩ := h
  refine ⟨P.reverse, List.isChain_reverse.mpr (hc.imp fun a b hab => ?_), by simpa using hl,
    by simpa using hh, fun c hc => hR c (List.mem_reverse.mp hc)⟩
  simp only [GridAdj] at hab ⊢; omega

theorem Reach.trans {R : ℕ × ℕ → Prop} {p q r : ℕ × ℕ} (h1 : Reach R p q) (h2 : Reach R q r) :
    Reach R p r := by
  obtain ⟨P, hc, hh, hl, hR⟩ := h1
  obtain ⟨Q, hc', hh', hl', hR'⟩ := h2
  have hP : P ≠ [] := by rintro rfl; simp at hh
  have hQ : Q ≠ [] := by rintro rfl; simp at hh'
  refine ⟨P ++ Q.tail, ?_, ?_, ?_, ?_⟩
  · rcases Q with _ | ⟨b, Q⟩
    · exact absurd rfl hQ
    · simp only [List.head?_cons, Option.some.injEq] at hh'
      subst hh'
      simp only [List.tail_cons]
      rw [List.getLast?_eq_some_getLast hP, Option.some.injEq] at hl
      refine List.IsChain.append hc (List.isChain_cons.mp hc').2 ?_
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hP] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx
      rcases Q with _ | ⟨c, Q⟩
      · simp at hy
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        rw [hl]
        exact (List.isChain_cons_cons.mp hc').1
  · rw [List.head?_append, hh]; rfl
  · rcases Q with _ | ⟨b, Q⟩
    · exact absurd rfl hQ
    · rcases Q with _ | ⟨c, Q⟩
      · simp only [List.head?_cons, Option.some.injEq] at hh'
        simp only [List.getLast?_singleton, Option.some.injEq] at hl'
        simp [hl, ← hh', hl']
      · simp only [List.tail_cons]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rw [List.getLast?_cons_cons] at hl'
        exact hl'
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hR c hc
    · exact hR' c (List.mem_of_mem_tail hc)

/- Any two points of a chain inside `R` are joined inside `R`. -/
theorem Reach.of_chain {R : ℕ × ℕ → Prop} {P : List (ℕ × ℕ)} (hP : P.IsChain GridAdj)
    (hR : ∀ c ∈ P, R c) : ∀ p ∈ P, ∀ q ∈ P, Reach R p q := by
  suffices h : ∀ p ∈ P, ∀ a, P.head? = some a → Reach R a p by
    intro p hp q hq
    obtain ⟨a, ha⟩ : ∃ a, P.head? = some a := by
      cases P with
      | nil => simp at hp
      | cons a _ => exact ⟨a, rfl⟩
    exact (h p hp a ha).symm.trans (h q hq a ha)
  induction P with
  | nil => simp
  | cons a P ih =>
    intro p hp b hb
    simp only [List.head?_cons, Option.some.injEq] at hb
    subst hb
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Reach.refl (hR _ (by simp))
    · cases P with
      | nil => simp at hp
      | cons c P =>
        obtain ⟨hac, hP'⟩ := List.isChain_cons_cons.mp hP
        have h1 : Reach R a c := ⟨[a, c], by simp [hac], rfl, rfl, by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact hR _ (by simp)⟩
        exact h1.trans (ih hP' (fun x hx => hR x (List.mem_cons_of_mem _ hx)) p hp c rfl)

/- Two points joined inside a region off a closed list of unit steps have the same winding number.
-/
theorem wind_eq_of_reach {S : List ((ℕ × ℕ) × (ℕ × ℕ))} (hc : Closed S) (hu : UnitSteps S)
    {R : ℕ × ℕ → Prop} (hoff : ∀ p, R p → ∀ e ∈ S, e.1 ≠ p ∧ e.2 ≠ p) {p q : ℕ × ℕ}
    (h : Reach R p q) : wind S ((p.1 : ℤ), (p.2 : ℤ)) = wind S ((q.1 : ℤ), (q.2 : ℤ)) := by
  obtain ⟨P, hP, hh, hl, hR⟩ := h
  exact wind_chain_off hc hu hP (fun x hx => hoff x (hR x hx)) p (List.mem_of_head? hh) q
    (List.mem_of_getLast? hl)

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
