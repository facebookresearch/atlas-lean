/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Jordan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Two crossing paths on one side of a simple closed grid walk

Winding numbers add along a chord: a path through the inside of a simple closed walk splits it
into two closed walks whose winding numbers add up to that of the walk. Faces outside the walk have
winding number zero for both, by the discrete Jordan theorem. Hence a path inside the walk from one
of the two arcs cut out by the chord to the other must meet the chord. The same holds for two paths
outside the walk.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition
open StatMech.Lattice

/- The four unit faces around a grid point. -/
def Around (c : ℕ × ℕ) (f : ℤ × ℤ) : Prop :=
  (f.1 = c.1 ∨ f.1 = (c.1 : ℤ) - 1) ∧ (f.2 = c.2 ∨ f.2 = (c.2 : ℤ) - 1)

theorem vcross_eq_zero {S : List ((ℕ × ℕ) × (ℕ × ℕ))} {f : ℤ × ℤ}
    (h : ∀ e ∈ S, ¬((e.1.1 : ℤ) = f.1 + 1 ∧ (e.2.1 : ℤ) = f.1 + 1 ∧
      ((e.1.2 : ℤ) = f.2 ∧ (e.2.2 : ℤ) = f.2 + 1 ∨ (e.1.2 : ℤ) = f.2 + 1 ∧ (e.2.2 : ℤ) = f.2))) :
    vcross S f = 0 := by
  unfold vcross
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have := h e he
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem hcross_eq_zero {S : List ((ℕ × ℕ) × (ℕ × ℕ))} {f : ℤ × ℤ}
    (h : ∀ e ∈ S, ¬((e.1.2 : ℤ) = f.2 + 1 ∧ (e.2.2 : ℤ) = f.2 + 1 ∧
      ((e.1.1 : ℤ) = f.1 ∧ (e.2.1 : ℤ) = f.1 + 1 ∨ (e.1.1 : ℤ) = f.1 + 1 ∧ (e.2.1 : ℤ) = f.1))) :
    hcross S f = 0 := by
  unfold hcross
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have := h e he
  split_ifs <;> first | rfl | (exfalso; tauto)

/- Around a grid point not visited by a closed walk, its winding number is constant. -/
theorem wind_around {S : List ((ℕ × ℕ) × (ℕ × ℕ))} (hc : Closed S) (hu : UnitSteps S) {c : ℕ × ℕ}
    (hcS : ∀ e ∈ S, e.1 ≠ c ∧ e.2 ≠ c) {f : ℤ × ℤ} (hf : Around c f) :
    wind S f = wind S (c.1, c.2) := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨f1, f2⟩ := f
  simp only [Around] at hf
  -- the four edges at `c` carry no step
  have v (y : ℤ) (hy : y = c2 ∨ y = (c2 : ℤ) - 1) : vcross S ((c1 : ℤ) - 1, y) = 0 :=
    vcross_eq_zero fun e he => by
      obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
      have := hcS _ he
      simp only [ne_eq, Prod.mk.injEq] at this ⊢
      omega
  have hh (x : ℤ) (hx : x = c1 ∨ x = (c1 : ℤ) - 1) : hcross S (x, (c2 : ℤ) - 1) = 0 :=
    hcross_eq_zero fun e he => by
      obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
      have := hcS _ he
      simp only [ne_eq, Prod.mk.injEq] at this ⊢
      omega
  have r1 := wind_sub_right S ((c1 : ℤ) - 1, (c2 : ℤ))
  have r2 := wind_sub_right S ((c1 : ℤ) - 1, (c2 : ℤ) - 1)
  have u1 := wind_sub_up' hc hu ((c1 : ℤ), (c2 : ℤ) - 1)
  have u2 := wind_sub_up' hc hu ((c1 : ℤ) - 1, (c2 : ℤ) - 1)
  rw [v _ (.inl rfl)] at r1
  rw [v _ (.inr rfl)] at r2
  rw [hh _ (.inl rfl)] at u1
  rw [hh _ (.inr rfl)] at u2
  simp only [sub_add_cancel] at r1 r2 u1 u2
  rcases hf with ⟨rfl | rfl, rfl | rfl⟩ <;> simp only at * <;> linarith

private theorem unit_steps {P : List (ℕ × ℕ)} (hP : P.IsChain GridAdj) : UnitSteps (steps P) := by
  intro e he
  exact forall_steps_of_isChain hP e he

/- Reversing a list reverses its steps and swaps their ends. -/
theorem steps_reverse : ∀ (P : List (ℕ × ℕ)),
    steps P.reverse = ((steps P).map fun e => (e.2, e.1)).reverse
  | [] => rfl
  | [_] => rfl
  | a :: b :: P => by
    have ih := steps_reverse (b :: P)
    rw [List.reverse_cons, show (b :: P).reverse = P.reverse ++ [b] from List.reverse_cons ..]
    rw [List.reverse_cons] at ih
    have h1 := steps_append (P.reverse) b a []
    simp only [List.append_assoc, List.singleton_append] at h1
    rw [List.append_assoc, List.singleton_append, h1, ih]
    simp [steps]

private theorem stepW_swap (f : ℤ × ℤ) (e : (ℕ × ℕ) × (ℕ × ℕ)) :
    stepW f (e.2, e.1) = - stepW f e := by
  unfold stepW
  simp only
  split_ifs <;> omega

private theorem wind_steps_reverse (P : List (ℕ × ℕ)) (f : ℤ × ℤ) :
    wind (steps P.reverse) f = - wind (steps P) f := by
  unfold wind
  rw [steps_reverse, List.map_reverse, List.sum_reverse, List.map_map]
  have : (stepW f ∘ fun e : (ℕ × ℕ) × (ℕ × ℕ) => (e.2, e.1)) = fun e => - stepW f e := by
    funext e; exact stepW_swap f e
  rw [this]
  induction steps P with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem common_face {c d : ℕ × ℕ} (h : GridAdj c d) : ∃ f, Around c f ∧ Around d f := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  simp only [GridAdj] at h
  rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
  · exact ⟨((c1 : ℤ), (c2 : ℤ)), by simp [Around], by simp [Around]; omega⟩
  · exact ⟨((c1 : ℤ), (d2 : ℤ)), by simp [Around]; omega, by simp [Around]⟩
  · exact ⟨((c1 : ℤ), (c2 : ℤ)), by simp [Around], by simp [Around]; omega⟩
  · exact ⟨((d1 : ℤ), (c2 : ℤ)), by simp [Around]; omega, by simp [Around]⟩

/- Along a chain of points avoiding a closed walk, its winding number is constant on the faces
around the points. -/
private theorem wind_chain {S : List ((ℕ × ℕ) × (ℕ × ℕ))} (hc : Closed S) (hu : UnitSteps S) :
    ∀ (L : List (ℕ × ℕ)) (x : ℕ × ℕ), (x :: L).IsChain GridAdj →
      (∀ c ∈ x :: L, ∀ e ∈ S, e.1 ≠ c ∧ e.2 ≠ c) →
      ∀ c ∈ x :: L, ∀ f, Around c f → wind S f = wind S (x.1, x.2)
  | [], x, _, hav, c, hc', f, hf => by
    simp only [List.mem_singleton] at hc'; subst hc'
    exact wind_around hc hu (hav c (by simp)) hf
  | y :: L, x, hch, hav, c, hc', f, hf => by
    obtain ⟨hxy, hch'⟩ := List.isChain_cons_cons.mp hch
    have ih := wind_chain hc hu L y hch' (fun c hc => hav c (List.mem_cons_of_mem _ hc))
    obtain ⟨g, hgx, hgy⟩ := common_face hxy
    have e1 : wind S (y.1, y.2) = wind S (x.1, x.2) := by
      rw [← ih y List.mem_cons_self g hgy, wind_around hc hu (hav x List.mem_cons_self) hgx]
    rcases List.mem_cons.mp hc' with rfl | hc''
    · exact wind_around hc hu (hav c List.mem_cons_self) hf
    · rw [ih c hc'' f hf, e1]

/- Around the first point of each step of a simple closed walk there are two faces whose winding
numbers differ by one. -/
theorem side_faces {l : List (ℕ × ℕ)} (h : SimpleLoop l) {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ csteps l) : ∃ f g : ℤ × ℤ, Around e.1 f ∧ Around e.1 g ∧
      (wind (csteps l) f - wind (csteps l) g = 1 ∨ wind (csteps l) f - wind (csteps l) g = -1) := by
  have hadj := h.adj e he
  have hnd := csteps_sym_nodup h
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := e
  simp only [GridAdj] at hadj
  rcases hadj with ⟨rfl, hb | hb⟩ | ⟨rfl, hb | hb⟩
  · refine ⟨((a1 : ℤ) - 1, a2), ((a1 : ℤ), a2), by simp [Around], by simp [Around], ?_⟩
    have := wind_sub_right (csteps l) ((a1 : ℤ) - 1, (a2 : ℤ))
    simp only [sub_add_cancel] at this
    rw [this]; left
    unfold vcross
    rw [sum_single hnd _ (E := s((a1, a2), (a1, b2))) _ he rfl]
    · simp; omega
    · intro e he; split_ifs with c1 c2
      · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at c1; rw [Sym2.eq_iff]; left; simp only [Prod.mk.injEq]; omega
      · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at c2; rw [Sym2.eq_iff]; right; simp only [Prod.mk.injEq]; omega
      · rfl
  · refine ⟨((a1 : ℤ) - 1, b2),
      ((a1 : ℤ), b2), by simp [Around]; omega, by simp [Around]; omega, ?_⟩
    have := wind_sub_right (csteps l) ((a1 : ℤ) - 1, (b2 : ℤ))
    simp only [sub_add_cancel] at this
    rw [this]; right
    unfold vcross
    rw [sum_single hnd _ (E := s((a1, a2), (a1, b2))) _ he rfl]
    · simp; omega
    · intro e he; split_ifs with c1 c2
      · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at c1; rw [Sym2.eq_iff]; right; simp only [Prod.mk.injEq]; omega
      · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at c2; rw [Sym2.eq_iff]; left; simp only [Prod.mk.injEq]; omega
      · rfl
  · refine ⟨((a1 : ℤ), (a2 : ℤ) - 1), ((a1 : ℤ), a2), by simp [Around], by simp [Around], ?_⟩
    have := wind_sub_up h.adj ((a1 : ℤ), (a2 : ℤ) - 1)
    simp only [sub_add_cancel] at this
    rw [this]; right
    rw [hcross_eq, sum_single hnd _ (E := s((a1, a2), (b1, a2))) _ he rfl]
    · simp [hstep]; omega
    · intro e he; unfold hstep; split_ifs with c1 c2
      · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at c1; rw [Sym2.eq_iff]; left; simp only [Prod.mk.injEq]; omega
      · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at c2; rw [Sym2.eq_iff]; right; simp only [Prod.mk.injEq]; omega
      · rfl
  · refine ⟨((b1 : ℤ), (a2 : ℤ) - 1), ((b1 : ℤ), a2), by simp [Around]; omega,
      by simp [Around]; omega, ?_⟩
    have := wind_sub_up h.adj ((b1 : ℤ), (a2 : ℤ) - 1)
    simp only [sub_add_cancel] at this
    rw [this]; left
    rw [hcross_eq, sum_single hnd _ (E := s((a1, a2), (b1, a2))) _ he rfl]
    · simp [hstep]; omega
    · intro e he; unfold hstep; split_ifs with c1 c2
      · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at c1; rw [Sym2.eq_iff]; right; simp only [Prod.mk.injEq]; omega
      · exfalso; apply he; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at c2; rw [Sym2.eq_iff]; left; simp only [Prod.mk.injEq]; omega
      · rfl

private theorem zero_around {l : List (ℕ × ℕ)} (h : SimpleLoop l) {x : ℕ × ℕ} (hx : x ∈ l) :
    ∃ f, Around x f ∧ wind (csteps l) f = 0 := by
  have hl : l ≠ [] := by intro h'; simp [h'] at hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨f, g, hf, hg, hd⟩ := side_faces h ((mem_csteps_iff hl).mpr ⟨k, hk, rfl⟩)
  obtain ⟨σ, hσ, two, -, -⟩ := jordan h
  have tf := two ![f.1, f.2]
  have tg := two ![g.1, g.2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at tf tg
  rcases tf with tf | tf
  · exact ⟨f, hf, tf⟩
  · rcases tg with tg | tg
    · exact ⟨g, hg, tg⟩
    · exfalso; rw [tf, tg] at hd; omega

/- A closed list of unit steps whose steps are steps of a simple closed walk or touch a point
strictly inside it has winding number zero on the faces outside the walk. -/
private theorem wind_zero_outside {l : List (ℕ × ℕ)} (h : SimpleLoop l)
    {T : List ((ℕ × ℕ) × (ℕ × ℕ))} (hTc : Closed T) (hTu : UnitSteps T)
    (hT : ∀ e ∈ T, e ∈ csteps l ∨
      ∃ c, (c = e.1 ∨ c = e.2) ∧ c ∉ l ∧ wind (csteps l) ((c.1 : ℤ), (c.2 : ℤ)) ≠ 0)
    {f : ℤ × ℤ} (hf : wind (csteps l) f = 0) : wind T f = 0 := by
  obtain ⟨σ, hσ, two, reach, -⟩ := jordan h
  -- the far face
  have hfar : wind T ((bound l : ℤ) + 1, (bound l : ℤ) + 1) = 0 := by
    unfold wind
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have hx1 : (e.1.1 : ℤ) ≤ bound l + 1 := by
      rcases hT e he with he' | ⟨c, hc, hcl, hcw⟩
      · have := le_bound (mem_csteps he').1; omega
      · -- a point with nonzero winding is not exterior
        have hu := hTu e he
        by_contra hgt
        push Not at hgt
        have hext : ![(c.1 : ℤ), (c.2 : ℤ)] ∈ exterior 2 (bound l) := by
          rw [mem_exterior]; refine ⟨0, ?_⟩
          simp only [Matrix.cons_val_zero]
          obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only [GridAdj] at hu
          rcases hc with rfl | rfl <;> simp only at hgt ⊢ <;> omega
        have := wind_eq_reachable h (exterior_reachable h hext)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
        apply hcw; rw [this]; exact wind_far (by simp [beacon])
    unfold stepW; simp only; split_ifs <;> omega
  -- a step of `T` beside a face with winding number `0` is a step of the walk
  have noStep : ∀ e ∈ T, ∀ g : ℤ × ℤ, Around e.1 g → Around e.2 g → wind (csteps l) g = 0 →
      e ∈ csteps l := by
    intro e he g hg1 hg2 hg
    rcases hT e he with he' | ⟨c, hc, hcl, hcw⟩
    · exact he'
    · exfalso
      have hcS : ∀ e' ∈ csteps l, e'.1 ≠ c ∧ e'.2 ≠ c := fun e' he'' =>
        ⟨fun h' => hcl (h' ▸ (mem_csteps he'').1), fun h' => hcl (h' ▸ (mem_csteps he'').2)⟩
      have := wind_around (closed_csteps l) h.adj hcS (f := g)
        (by rcases hc with rfl | rfl <;> assumption)
      exact hcw (by rw [← this, hg])
  -- along a path of the face-region graph through faces with winding number `0`
  have stepEq : ∀ a b : Site 2, (whb_faceRegion (imageGraph (loopGraph l h))).Adj a b →
      wind (csteps l) (a 0, a 1) = 0 → wind T (a 0, a 1) = wind T (b 0, b 1) := by
    intro a b hab ha
    obtain ⟨hlat, hnot⟩ := hab
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at hlat
    have edgeOf : ∀ e ∈ csteps l, sharedPrimalEdge a b = s(nsite e.1, nsite e.2) → False :=
      fun e he heq => hnot (heq ▸ image_adj_of_step h he)
    rw [site_eta a, site_eta b] at hnot edgeOf
    set a0 := a 0
    set a1 := a 1
    rcases (show (b 0 = a0 + 1 ∧ b 1 = a1) ∨ (b 0 = a0 - 1 ∧ b 1 = a1) ∨
        (b 0 = a0 ∧ b 1 = a1 + 1) ∨ (b 0 = a0 ∧ b 1 = a1 - 1) by omega)
      with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at edgeOf ⊢
    · rw [sharedPrimalEdge_right] at edgeOf
      have hv : vcross T (a0, a1) = 0 := vcross_eq_zero fun e he hE => by
        obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at hE
        refine edgeOf _ (noStep _ he (a0, a1) ?_ ?_ ha) ?_ <;>
          simp only [Around, faceCorner10, faceCorner11, nsite] at * <;>
          first | omega | (rw [Sym2.eq_iff]; rcases hE with ⟨h1, h2, h3 | h3⟩ <;>
            [left; right] <;> constructor <;> funext i <;> fin_cases i <;> simp <;> omega)
      have := wind_sub_right T (a0, a1)
      rw [hv] at this; linarith
    · rw [sharedPrimalEdge_left] at edgeOf
      have hv : vcross T (a0 - 1, a1) = 0 := vcross_eq_zero fun e he hE => by
        obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at hE
        refine edgeOf _ (noStep _ he (a0, a1) ?_ ?_ ha) ?_ <;>
          simp only [Around, faceCorner00, faceCorner01, nsite] at * <;>
          first | omega | (rw [Sym2.eq_iff]; rcases hE with ⟨h1, h2, h3 | h3⟩ <;>
            [left; right] <;> constructor <;> funext i <;> fin_cases i <;> simp <;> omega)
      have := wind_sub_right T (a0 - 1, a1)
      rw [hv] at this; simp only [sub_add_cancel] at this; linarith
    · rw [sharedPrimalEdge_top] at edgeOf
      have hv : hcross T (a0, a1) = 0 := hcross_eq_zero fun e he hE => by
        obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at hE
        refine edgeOf _ (noStep _ he (a0, a1) ?_ ?_ ha) ?_ <;>
          simp only [Around, faceCorner01, faceCorner11, nsite] at * <;>
          first | omega | (rw [Sym2.eq_iff]; rcases hE with ⟨h1, h2, h3 | h3⟩ <;>
            [left; right] <;> constructor <;> funext i <;> fin_cases i <;> simp <;> omega)
      have := wind_sub_up' hTc hTu (a0, a1)
      rw [hv] at this; linarith
    · rw [sharedPrimalEdge_bottom] at edgeOf
      have hv : hcross T (a0, a1 - 1) = 0 := hcross_eq_zero fun e he hE => by
        obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at hE
        refine edgeOf _ (noStep _ he (a0, a1) ?_ ?_ ha) ?_ <;>
          simp only [Around, faceCorner00, faceCorner10, nsite] at * <;>
          first | omega | (rw [Sym2.eq_iff]; rcases hE with ⟨h1, h2, h3 | h3⟩ <;>
            [left; right] <;> constructor <;> funext i <;> fin_cases i <;> simp <;> omega)
      have := wind_sub_up' hTc hTu (a0, a1 - 1)
      rw [hv] at this; simp only [sub_add_cancel] at this; linarith
  have chain : ∀ (a b : Site 2), (whb_faceRegion (imageGraph (loopGraph l h))).Walk a b →
      wind (csteps l) (a 0, a 1) = 0 → wind T (a 0, a 1) = wind T (b 0, b 1) := by
    intro a b w
    induction w with
    | nil => intro _; rfl
    | cons hadj w ih =>
      intro ha
      rw [stepEq _ _ hadj ha]
      exact ih ((wind_eq_of_faceRegion_adj h hadj).symm.trans ha)
  obtain ⟨w⟩ := reach ![f.1, f.2] (by simpa using hf)
  have := chain _ _ w (by simpa using hf)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [this]
  simpa [beacon] using hfar

/- A closed list of unit steps made of steps of a simple loop and of steps touching a point off the
loop on the side other than `ω` has constant winding number on the `ω` side. -/
private theorem wind_const_side {l : List (ℕ × ℕ)} (h : SimpleLoop l) {ω : ℤ}
    {T : List ((ℕ × ℕ) × (ℕ × ℕ))} (hTc : Closed T) (hTu : UnitSteps T)
    (hT : ∀ e ∈ T, e ∈ csteps l ∨
      ∃ c, (c = e.1 ∨ c = e.2) ∧ c ∉ l ∧ wind (csteps l) ((c.1 : ℤ), (c.2 : ℤ)) ≠ ω)
    {f g : Site 2} (hf : wind (csteps l) (f 0, f 1) = ω) (hg : wind (csteps l) (g 0, g 1) = ω) :
    wind T (f 0, f 1) = wind T (g 0, g 1) := by
  obtain ⟨σ, hσ, two, reach, reachσ⟩ := jordan h
  -- a step of `T` beside a face with winding number `ω` is a step of the walk
  have noStep : ∀ e ∈ T, ∀ g : ℤ × ℤ, Around e.1 g → Around e.2 g → wind (csteps l) g = ω →
      e ∈ csteps l := by
    intro e he g hg1 hg2 hg
    rcases hT e he with he' | ⟨c, hc, hcl, hcw⟩
    · exact he'
    · exfalso
      have hcS : ∀ e' ∈ csteps l, e'.1 ≠ c ∧ e'.2 ≠ c := fun e' he'' =>
        ⟨fun h' => hcl (h' ▸ (mem_csteps he'').1), fun h' => hcl (h' ▸ (mem_csteps he'').2)⟩
      have := wind_around (closed_csteps l) h.adj hcS (f := g)
        (by rcases hc with rfl | rfl <;> assumption)
      exact hcw (by rw [← this, hg])
  -- along a path of the face-region graph through faces with winding number `ω`
  have stepEq : ∀ a b : Site 2, (whb_faceRegion (imageGraph (loopGraph l h))).Adj a b →
      wind (csteps l) (a 0, a 1) = ω → wind T (a 0, a 1) = wind T (b 0, b 1) := by
    intro a b hab ha
    obtain ⟨hlat, hnot⟩ := hab
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at hlat
    have edgeOf : ∀ e ∈ csteps l, sharedPrimalEdge a b = s(nsite e.1, nsite e.2) → False :=
      fun e he heq => hnot (heq ▸ image_adj_of_step h he)
    rw [site_eta a, site_eta b] at hnot edgeOf
    set a0 := a 0
    set a1 := a 1
    rcases (show (b 0 = a0 + 1 ∧ b 1 = a1) ∨ (b 0 = a0 - 1 ∧ b 1 = a1) ∨
        (b 0 = a0 ∧ b 1 = a1 + 1) ∨ (b 0 = a0 ∧ b 1 = a1 - 1) by omega)
      with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at edgeOf ⊢
    · rw [sharedPrimalEdge_right] at edgeOf
      have hv : vcross T (a0, a1) = 0 := vcross_eq_zero fun e he hE => by
        obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at hE
        refine edgeOf _ (noStep _ he (a0, a1) ?_ ?_ ha) ?_ <;>
          simp only [Around, faceCorner10, faceCorner11, nsite] at * <;>
          first | omega | (rw [Sym2.eq_iff]; rcases hE with ⟨h1, h2, h3 | h3⟩ <;>
            [left; right] <;> constructor <;> funext i <;> fin_cases i <;> simp <;> omega)
      have := wind_sub_right T (a0, a1)
      rw [hv] at this; linarith
    · rw [sharedPrimalEdge_left] at edgeOf
      have hv : vcross T (a0 - 1, a1) = 0 := vcross_eq_zero fun e he hE => by
        obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at hE
        refine edgeOf _ (noStep _ he (a0, a1) ?_ ?_ ha) ?_ <;>
          simp only [Around, faceCorner00, faceCorner01, nsite] at * <;>
          first | omega | (rw [Sym2.eq_iff]; rcases hE with ⟨h1, h2, h3 | h3⟩ <;>
            [left; right] <;> constructor <;> funext i <;> fin_cases i <;> simp <;> omega)
      have := wind_sub_right T (a0 - 1, a1)
      rw [hv] at this; simp only [sub_add_cancel] at this; linarith
    · rw [sharedPrimalEdge_top] at edgeOf
      have hv : hcross T (a0, a1) = 0 := hcross_eq_zero fun e he hE => by
        obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at hE
        refine edgeOf _ (noStep _ he (a0, a1) ?_ ?_ ha) ?_ <;>
          simp only [Around, faceCorner01, faceCorner11, nsite] at * <;>
          first | omega | (rw [Sym2.eq_iff]; rcases hE with ⟨h1, h2, h3 | h3⟩ <;>
            [left; right] <;> constructor <;> funext i <;> fin_cases i <;> simp <;> omega)
      have := wind_sub_up' hTc hTu (a0, a1)
      rw [hv] at this; linarith
    · rw [sharedPrimalEdge_bottom] at edgeOf
      have hv : hcross T (a0, a1 - 1) = 0 := hcross_eq_zero fun e he hE => by
        obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
        simp only at hE
        refine edgeOf _ (noStep _ he (a0, a1) ?_ ?_ ha) ?_ <;>
          simp only [Around, faceCorner00, faceCorner10, nsite] at * <;>
          first | omega | (rw [Sym2.eq_iff]; rcases hE with ⟨h1, h2, h3 | h3⟩ <;>
            [left; right] <;> constructor <;> funext i <;> fin_cases i <;> simp <;> omega)
      have := wind_sub_up' hTc hTu (a0, a1 - 1)
      rw [hv] at this; simp only [sub_add_cancel] at this; linarith
  have chain : ∀ (a b : Site 2), (whb_faceRegion (imageGraph (loopGraph l h))).Walk a b →
      wind (csteps l) (a 0, a 1) = ω → wind T (a 0, a 1) = wind T (b 0, b 1) := by
    intro a b w
    induction w with
    | nil => intro _; rfl
    | cons hadj w ih =>
      intro ha
      rw [stepEq _ _ hadj ha]
      exact ih ((wind_eq_of_faceRegion_adj h hadj).symm.trans ha)
  have hr : (whb_faceRegion (imageGraph (loopGraph l h))).Reachable f g := by
    by_cases hω : ω = 0
    · subst hω; exact (reach f hf).trans (reach g hg).symm
    · exact reachσ f g (hf ▸ hω) (hg ▸ hω)
  obtain ⟨w⟩ := hr
  exact chain _ _ w hf

private theorem closed_steps_pair {X Y : List (ℕ × ℕ)} {p p' : ℕ × ℕ} (hXh : X.head? = some p)
    (hXl : X.getLast? = some p') (hYh : Y.head? = some p') (hYl : Y.getLast? = some p) :
    Closed (steps X ++ steps Y) := by
  intro g
  have hX : X ≠ [] := by rintro rfl; simp at hXh
  have hY : Y ≠ [] := by rintro rfl; simp at hYh
  obtain ⟨x, X', rfl⟩ := List.exists_cons_of_ne_nil hX
  obtain ⟨y, Y', rfl⟩ := List.exists_cons_of_ne_nil hY
  simp only [List.head?_cons, Option.some.injEq] at hXh hYh
  subst hXh hYh
  rw [List.map_append, List.sum_append, steps_telescope, steps_telescope]
  rw [List.getLastD_eq_getLast?, hXl, List.getLastD_eq_getLast?, hYl]
  simp

private theorem mem_of_mem_steps {L : List (ℕ × ℕ)} {e : (ℕ × ℕ) × (ℕ × ℕ)} (h : e ∈ steps L) :
    e.1 ∈ L ∧ e.2 ∈ L :=
  ⟨(List.of_mem_zip h).1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩

private theorem steps_concat : ∀ (L : List (ℕ × ℕ)) (hL : L ≠ []) (y : ℕ × ℕ),
    steps (L ++ [y]) = steps L ++ [(L.getLast hL, y)]
  | [], hL, _ => absurd rfl hL
  | [x], _, y => by simp [steps]
  | x :: z :: L, _, y => by
    have ih := steps_concat (z :: L) (by simp) y
    simp only [steps, List.cons_append, List.tail_cons, List.zip_cons_cons] at ih ⊢
    rw [ih, List.getLast_cons_cons]

/- Each step of `p :: N ++ [p']` with `N` nonempty has an end in `N`. -/
private theorem step_end_inner {p p' : ℕ × ℕ} {N : List (ℕ × ℕ)} (hN : N ≠ [])
    {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ steps (p :: N ++ [p'])) : e.1 ∈ N ∨ e.2 ∈ N := by
  obtain ⟨n, N', rfl⟩ := List.exists_cons_of_ne_nil hN
  rw [List.cons_append, List.cons_append] at he
  simp only [steps, List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
  rcases he with rfl | he
  · right; exact List.mem_cons_self
  · have he' : e ∈ steps ((n :: N') ++ [p']) := he
    rw [steps_concat _ (by simp), List.mem_append, List.mem_singleton] at he'
    rcases he' with he' | rfl
    · exact .inl (mem_of_mem_steps he').1
    · exact .inl (List.getLast_mem _)

private theorem reverse_inner (p p' : ℕ × ℕ) (N : List (ℕ × ℕ)) :
    (p :: N ++ [p']).reverse = p' :: N.reverse ++ [p] := by
  simp

/- **Hex in a room.** Let a simple closed grid walk be the union of an arc `A` from `p` to `p'`
and an arc `B` from `p'` back to `p`. A grid path from `p` to `p'` and a grid path from a point of
`A` (not on `B`) to a point of `B` (not on `A`), whose inner points lie strictly inside the walk,
cannot have disjoint inner points, if both have some. -/
theorem hex_loop {l : List (ℕ × ℕ)} (h : SimpleLoop l) {A B : List (ℕ × ℕ)} {p p' : ℕ × ℕ}
    (hΓ : (csteps l).Perm (steps A ++ steps B))
    (hAh : A.head? = some p) (hAl : A.getLast? = some p') (hBh : B.head? = some p')
    (hBl : B.getLast? = some p) (hAc : A.IsChain GridAdj) (hBc : B.IsChain GridAdj)
    (hAsub : ∀ c ∈ A, c ∈ l) (hBsub : ∀ c ∈ B, c ∈ l) {N : List (ℕ × ℕ)} (hN : N ≠ [])
      (hPc : (p :: N ++ [p']).IsChain GridAdj)
    (hNin : ∀ c ∈ N, c ∉ l ∧ wind (csteps l) ((c.1 : ℤ), (c.2 : ℤ)) ≠ 0)
    {q q' : ℕ × ℕ} {M : List (ℕ × ℕ)} (hM : M ≠ []) (hQc : (q :: M ++ [q']).IsChain GridAdj)
    (hql : q ∈ l) (hq'l : q' ∈ l) (hqB : q ∉ B) (hq'A : q' ∉ A)
    (hMin : ∀ c ∈ M, c ∉ l ∧ wind (csteps l) ((c.1 : ℤ), (c.2 : ℤ)) ≠ 0)
    (hdisj : ∀ c ∈ M, c ∉ N) : False := by
  set P := p :: N ++ [p']
  set Γ1 := steps A ++ steps P.reverse
  set Γ2 := steps P ++ steps B
  have hPh : P.head? = some p := rfl
  have hPl : P.getLast? = some p' := by
    simp only [P]; rw [List.cons_append, ← List.cons_append, List.getLast?_concat]
  have hRh : P.reverse.head? = some p' := by
    simp only [P]; rw [reverse_inner]; rfl
  have hRl : P.reverse.getLast? = some p := by
    simp only [P]; rw [reverse_inner, List.cons_append, ← List.cons_append, List.getLast?_concat]
  have c1 : Closed Γ1 := closed_steps_pair hAh hAl hRh hRl
  have c2 : Closed Γ2 := closed_steps_pair hPh hPl hBh hBl
  have u1 : UnitSteps Γ1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact unit_steps hAc e he
    · exact unit_steps (List.isChain_reverse.mpr (hPc.imp fun a b h =>
        (by simp only [GridAdj] at h ⊢; omega : GridAdj b a))) e he
  have u2 : UnitSteps Γ2 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact unit_steps hPc e he
    · exact unit_steps hBc e he
  have additive : ∀ f, wind (csteps l) f = wind Γ1 f + wind Γ2 f := by
    intro f
    have hp : wind (csteps l) f = wind (steps A ++ steps B) f := (hΓ.map _).sum_eq
    rw [hp, wind_append, wind_append, wind_append, wind_steps_reverse]
    ring
  -- steps of `Γ1` and `Γ2` are steps of the walk or touch an inner point of `P`
  have inner : ∀ e ∈ steps P, ∃ c, (c = e.1 ∨ c = e.2) ∧ c ∉ l ∧
      wind (csteps l) ((c.1 : ℤ), (c.2 : ℤ)) ≠ 0 := by
    intro e he
    rcases step_end_inner hN he with h1 | h1
    · exact ⟨e.1, .inl rfl, hNin _ h1⟩
    · exact ⟨e.2, .inr rfl, hNin _ h1⟩
  have z1 : ∀ f, wind (csteps l) f = 0 → wind Γ1 f = 0 := by
    intro f hf
    refine wind_zero_outside h c1 u1 (fun e he => ?_) hf
    rcases List.mem_append.mp he with he | he
    · exact .inl (hΓ.mem_iff.mpr (List.mem_append_left _ he))
    · right
      rw [steps_reverse, List.mem_reverse, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      obtain ⟨c, hc, hcl, hcw⟩ := inner e' he'
      exact ⟨c, by rcases hc with rfl | rfl <;> simp, hcl, hcw⟩
  have z2 : ∀ f, wind (csteps l) f = 0 → wind Γ2 f = 0 := by
    intro f hf
    refine wind_zero_outside h c2 u2 (fun e he => ?_) hf
    rcases List.mem_append.mp he with he | he
    · exact .inr (inner e he)
    · exact .inl (hΓ.mem_iff.mpr (List.mem_append_right _ he))
  -- points off `Γ1`, `Γ2`
  have pB : p ∈ B := List.mem_of_getLast? hBl
  have p'B : p' ∈ B := List.mem_of_head? hBh
  have pA : p ∈ A := List.mem_of_head? hAh
  have p'A : p' ∈ A := List.mem_of_getLast? hAl
  have offP : ∀ c, c ∈ l → c ∉ B → c ∉ P := by
    intro c hc hcB hcP
    simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hcP
    rcases hcP with (rfl | hcN) | rfl
    · exact hcB pB
    · exact (hNin c hcN).1 hc
    · exact hcB p'B
  have offP' : ∀ c, c ∈ l → c ∉ A → c ∉ P := by
    intro c hc hcA hcP
    simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hcP
    rcases hcP with (rfl | hcN) | rfl
    · exact hcA pA
    · exact (hNin c hcN).1 hc
    · exact hcA p'A
  have avoid2 : ∀ c, c ∉ P → c ∉ B → ∀ e ∈ Γ2, e.1 ≠ c ∧ e.2 ≠ c := by
    intro c hcP hcB e he
    rcases List.mem_append.mp he with he | he
    · exact ⟨fun h' => hcP (h' ▸ (mem_of_mem_steps he).1),
        fun h' => hcP (h' ▸ (mem_of_mem_steps he).2)⟩
    · exact ⟨fun h' => hcB (h' ▸ (mem_of_mem_steps he).1),
        fun h' => hcB (h' ▸ (mem_of_mem_steps he).2)⟩
  have avoid1 : ∀ c, c ∉ P → c ∉ A → ∀ e ∈ Γ1, e.1 ≠ c ∧ e.2 ≠ c := by
    intro c hcP hcA e he
    rcases List.mem_append.mp he with he | he
    · exact ⟨fun h' => hcA (h' ▸ (mem_of_mem_steps he).1),
        fun h' => hcA (h' ▸ (mem_of_mem_steps he).2)⟩
    · have := mem_of_mem_steps he
      rw [List.mem_reverse, List.mem_reverse] at this
      exact ⟨fun h' => hcP (h' ▸ this.1), fun h' => hcP (h' ▸ this.2)⟩
  -- inner points of `Q` avoid both walks
  have Mavoid : ∀ c ∈ M, c ∉ P ∧ c ∉ A ∧ c ∉ B := by
    intro c hc
    have hcl := (hMin c hc).1
    refine ⟨fun hcP => ?_, fun hcA => ?_, fun hcB => ?_⟩
    · simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hcP
      rcases hcP with (rfl | hcN) | rfl
      · exact hcl (hAsub _ pA)
      · exact hdisj c hc hcN
      · exact hcl (hAsub _ p'A)
    · exact hcl (hAsub c hcA)
    · exact hcl (hBsub c hcB)
  obtain ⟨m, M', rfl⟩ := List.exists_cons_of_ne_nil hM
  have hqm : GridAdj q m := (List.isChain_cons_cons.mp (by simpa using hQc)).1
  have hMc : (m :: M').IsChain GridAdj := by
    have := hQc
    rw [List.cons_append] at this
    exact (List.isChain_cons.mp this).2.left_of_append
  have hlast : GridAdj ((m :: M').getLast (by simp)) q' := by
    have := hQc
    rw [List.cons_append] at this
    have h2 := (List.isChain_cons.mp this).2
    rw [List.isChain_append] at h2
    exact h2.2.2 _ (List.getLast?_eq_some_getLast (by simp)) q' rfl
  have av2 : ∀ c ∈ m :: M', ∀ e ∈ Γ2, e.1 ≠ c ∧ e.2 ≠ c := fun c hc =>
    avoid2 c (Mavoid c hc).1 (Mavoid c hc).2.2
  have av1 : ∀ c ∈ m :: M', ∀ e ∈ Γ1, e.1 ≠ c ∧ e.2 ≠ c := fun c hc =>
    avoid1 c (Mavoid c hc).1 (Mavoid c hc).2.1
  -- near `q`, the winding number of `Γ2` vanishes
  have w2 : wind Γ2 ((m.1 : ℤ), (m.2 : ℤ)) = 0 := by
    obtain ⟨fq, hfq, hz⟩ := zero_around h hql
    have hq2 : ∀ {f}, Around q f → wind Γ2 f = wind Γ2 ((q.1 : ℤ), (q.2 : ℤ)) :=
      fun hf => wind_around c2 u2 (avoid2 q (offP q hql hqB) hqB) hf
    obtain ⟨g, hgq, hgm⟩ := common_face hqm
    have := wind_chain c2 u2 M' m hMc av2 m List.mem_cons_self g hgm
    rw [← this, hq2 hgq, ← hq2 hfq, z2 fq hz]
  -- near `q'`, the winding number of `Γ1` vanishes
  have w1 : wind Γ1 ((m.1 : ℤ), (m.2 : ℤ)) = 0 := by
    obtain ⟨fq, hfq, hz⟩ := zero_around h hq'l
    have hq1 : ∀ {f}, Around q' f → wind Γ1 f = wind Γ1 ((q'.1 : ℤ), (q'.2 : ℤ)) :=
      fun hf => wind_around c1 u1 (avoid1 q' (offP' q' hq'l hq'A) hq'A) hf
    obtain ⟨g, hgm, hgq⟩ := common_face hlast
    have := wind_chain c1 u1 M' m hMc av1 _ (List.getLast_mem _) g hgm
    rw [← this, hq1 hgq, ← hq1 hfq, z1 fq hz]
  exact (hMin m List.mem_cons_self).2 (by rw [additive, w1, w2]; rfl)

/- `hex_loop` for two paths outside the walk. -/
theorem hex_loop_out {l : List (ℕ × ℕ)} (h : SimpleLoop l) {A B : List (ℕ × ℕ)} {p p' : ℕ × ℕ}
    (hΓ : (csteps l).Perm (steps A ++ steps B))
    (hAh : A.head? = some p) (hAl : A.getLast? = some p') (hBh : B.head? = some p')
    (hBl : B.getLast? = some p) (hAc : A.IsChain GridAdj) (hBc : B.IsChain GridAdj)
    (hAsub : ∀ c ∈ A, c ∈ l) (hBsub : ∀ c ∈ B, c ∈ l) {N : List (ℕ × ℕ)} (hN : N ≠ [])
      (hPc : (p :: N ++ [p']).IsChain GridAdj)
    (hNin : ∀ c ∈ N, c ∉ l ∧ wind (csteps l) ((c.1 : ℤ), (c.2 : ℤ)) = 0)
    {q q' : ℕ × ℕ} {M : List (ℕ × ℕ)} (hM : M ≠ []) (hQc : (q :: M ++ [q']).IsChain GridAdj)
    (hql : q ∈ l) (hq'l : q' ∈ l) (hqB : q ∉ B) (hq'A : q' ∉ A)
    (hMin : ∀ c ∈ M, c ∉ l ∧ wind (csteps l) ((c.1 : ℤ), (c.2 : ℤ)) = 0)
    (hdisj : ∀ c ∈ M, c ∉ N) : False := by
  set P := p :: N ++ [p']
  set Γ1 := steps A ++ steps P.reverse
  set Γ2 := steps P ++ steps B
  have hPh : P.head? = some p := rfl
  have hPl : P.getLast? = some p' := by
    simp only [P]; rw [List.cons_append, ← List.cons_append, List.getLast?_concat]
  have hRh : P.reverse.head? = some p' := by
    simp only [P]; rw [reverse_inner]; rfl
  have hRl : P.reverse.getLast? = some p := by
    simp only [P]; rw [reverse_inner, List.cons_append, ← List.cons_append, List.getLast?_concat]
  have c1 : Closed Γ1 := closed_steps_pair hAh hAl hRh hRl
  have c2 : Closed Γ2 := closed_steps_pair hPh hPl hBh hBl
  have u1 : UnitSteps Γ1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact unit_steps hAc e he
    · exact unit_steps (List.isChain_reverse.mpr (hPc.imp fun a b h =>
        (by simp only [GridAdj] at h ⊢; omega : GridAdj b a))) e he
  have u2 : UnitSteps Γ2 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact unit_steps hPc e he
    · exact unit_steps hBc e he
  have additive : ∀ f, wind (csteps l) f = wind Γ1 f + wind Γ2 f := by
    intro f
    have hp : wind (csteps l) f = wind (steps A ++ steps B) f := (hΓ.map _).sum_eq
    rw [hp, wind_append, wind_append, wind_append, wind_steps_reverse]
    ring
  obtain ⟨σ, hσ, two, -, -⟩ := jordan h
  have inner : ∀ e ∈ steps P, ∃ c, (c = e.1 ∨ c = e.2) ∧ c ∉ l ∧
      wind (csteps l) ((c.1 : ℤ), (c.2 : ℤ)) ≠ σ := by
    intro e he
    rcases step_end_inner hN he with h1 | h1
    · exact ⟨e.1, .inl rfl,
        (hNin _ h1).1, by rw [(hNin _ h1).2]; rcases hσ with rfl | rfl <;> omega⟩
    · exact ⟨e.2, .inr rfl,
        (hNin _ h1).1, by rw [(hNin _ h1).2]; rcases hσ with rfl | rfl <;> omega⟩
  have z1 : ∀ f g : Site 2, wind (csteps l) (f 0, f 1) = σ → wind (csteps l) (g 0, g 1) = σ →
      wind Γ1 (f 0, f 1) = wind Γ1 (g 0, g 1) := by
    intro f g hf hg
    refine wind_const_side h c1 u1 (fun e he => ?_) hf hg
    rcases List.mem_append.mp he with he | he
    · exact .inl (hΓ.mem_iff.mpr (List.mem_append_left _ he))
    · right
      rw [steps_reverse, List.mem_reverse, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      obtain ⟨c, hc, hcl, hcw⟩ := inner e' he'
      exact ⟨c, by rcases hc with rfl | rfl <;> simp, hcl, hcw⟩
  have z2 : ∀ f g : Site 2, wind (csteps l) (f 0, f 1) = σ → wind (csteps l) (g 0, g 1) = σ →
      wind Γ2 (f 0, f 1) = wind Γ2 (g 0, g 1) := by
    intro f g hf hg
    refine wind_const_side h c2 u2 (fun e he => ?_) hf hg
    rcases List.mem_append.mp he with he | he
    · exact .inr (inner e he)
    · exact .inl (hΓ.mem_iff.mpr (List.mem_append_right _ he))
  -- points off `Γ1`, `Γ2`
  have pB : p ∈ B := List.mem_of_getLast? hBl
  have p'B : p' ∈ B := List.mem_of_head? hBh
  have pA : p ∈ A := List.mem_of_head? hAh
  have p'A : p' ∈ A := List.mem_of_getLast? hAl
  have offP : ∀ c, c ∈ l → c ∉ B → c ∉ P := by
    intro c hc hcB hcP
    simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hcP
    rcases hcP with (rfl | hcN) | rfl
    · exact hcB pB
    · exact (hNin c hcN).1 hc
    · exact hcB p'B
  have offP' : ∀ c, c ∈ l → c ∉ A → c ∉ P := by
    intro c hc hcA hcP
    simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hcP
    rcases hcP with (rfl | hcN) | rfl
    · exact hcA pA
    · exact (hNin c hcN).1 hc
    · exact hcA p'A
  have avoid2 : ∀ c, c ∉ P → c ∉ B → ∀ e ∈ Γ2, e.1 ≠ c ∧ e.2 ≠ c := by
    intro c hcP hcB e he
    rcases List.mem_append.mp he with he | he
    · exact ⟨fun h' => hcP (h' ▸ (mem_of_mem_steps he).1),
        fun h' => hcP (h' ▸ (mem_of_mem_steps he).2)⟩
    · exact ⟨fun h' => hcB (h' ▸ (mem_of_mem_steps he).1),
        fun h' => hcB (h' ▸ (mem_of_mem_steps he).2)⟩
  have avoid1 : ∀ c, c ∉ P → c ∉ A → ∀ e ∈ Γ1, e.1 ≠ c ∧ e.2 ≠ c := by
    intro c hcP hcA e he
    rcases List.mem_append.mp he with he | he
    · exact ⟨fun h' => hcA (h' ▸ (mem_of_mem_steps he).1),
        fun h' => hcA (h' ▸ (mem_of_mem_steps he).2)⟩
    · have := mem_of_mem_steps he
      rw [List.mem_reverse, List.mem_reverse] at this
      exact ⟨fun h' => hcP (h' ▸ this.1), fun h' => hcP (h' ▸ this.2)⟩
  -- inner points of `Q` avoid both walks
  have Mavoid : ∀ c ∈ M, c ∉ P ∧ c ∉ A ∧ c ∉ B := by
    intro c hc
    have hcl := (hMin c hc).1
    refine ⟨fun hcP => ?_, fun hcA => ?_, fun hcB => ?_⟩
    · simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hcP
      rcases hcP with (rfl | hcN) | rfl
      · exact hcl (hAsub _ pA)
      · exact hdisj c hc hcN
      · exact hcl (hAsub _ p'A)
    · exact hcl (hAsub c hcA)
    · exact hcl (hBsub c hcB)
  obtain ⟨m, M', rfl⟩ := List.exists_cons_of_ne_nil hM
  have hqm : GridAdj q m := (List.isChain_cons_cons.mp (by simpa using hQc)).1
  have hMc : (m :: M').IsChain GridAdj := by
    have := hQc
    rw [List.cons_append] at this
    exact (List.isChain_cons.mp this).2.left_of_append
  have hlast : GridAdj ((m :: M').getLast (by simp)) q' := by
    have := hQc
    rw [List.cons_append] at this
    have h2 := (List.isChain_cons.mp this).2
    rw [List.isChain_append] at h2
    exact h2.2.2 _ (List.getLast?_eq_some_getLast (by simp)) q' rfl
  have av2 : ∀ c ∈ m :: M', ∀ e ∈ Γ2, e.1 ≠ c ∧ e.2 ≠ c := fun c hc =>
    avoid2 c (Mavoid c hc).1 (Mavoid c hc).2.2
  have av1 : ∀ c ∈ m :: M', ∀ e ∈ Γ1, e.1 ≠ c ∧ e.2 ≠ c := fun c hc =>
    avoid1 c (Mavoid c hc).1 (Mavoid c hc).2.1
  -- an inside face next to `q` and one next to `q'`
  have insideAround : ∀ c ∈ l, ∃ F : ℤ × ℤ, Around c F ∧ wind (csteps l) F = σ := by
    intro c hc
    have hl : l ≠ [] := by intro h'; simp [h'] at hc
    obtain ⟨kk, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨f, g, hf, hg, hd⟩ := side_faces h ((mem_csteps_iff hl).mpr ⟨kk, hk, rfl⟩)
    have tf := two ![f.1, f.2]
    have tg := two ![g.1, g.2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at tf tg
    rcases tf with tf | tf
    · rcases tg with tg | tg
      · exfalso; rw [tf, tg] at hd; omega
      · exact ⟨g, hg, tg⟩
    · exact ⟨f, hf, tf⟩
  obtain ⟨Fq, hFq, hFqσ⟩ := insideAround q hql
  obtain ⟨Fq', hFq', hFq'σ⟩ := insideAround q' hq'l
  have w2 : wind Γ2 ((m.1 : ℤ), (m.2 : ℤ)) = wind Γ2 Fq := by
    have hq2 : ∀ {f}, Around q f → wind Γ2 f = wind Γ2 ((q.1 : ℤ), (q.2 : ℤ)) :=
      fun hf => wind_around c2 u2 (avoid2 q (offP q hql hqB) hqB) hf
    obtain ⟨g, hgq, hgm⟩ := common_face hqm
    have := wind_chain c2 u2 M' m hMc av2 m List.mem_cons_self g hgm
    rw [← this, hq2 hgq, ← hq2 hFq]
  have w1 : wind Γ1 ((m.1 : ℤ), (m.2 : ℤ)) = wind Γ1 Fq' := by
    have hq1 : ∀ {f}, Around q' f → wind Γ1 f = wind Γ1 ((q'.1 : ℤ), (q'.2 : ℤ)) :=
      fun hf => wind_around c1 u1 (avoid1 q' (offP' q' hq'l hq'A) hq'A) hf
    obtain ⟨g, hgm, hgq⟩ := common_face hlast
    have := wind_chain c1 u1 M' m hMc av1 _ (List.getLast_mem _) g hgm
    rw [← this, hq1 hgq, ← hq1 hFq']
  have e1 := z1 ![Fq'.1, Fq'.2] ![Fq.1, Fq.2] (by simpa using hFq'σ) (by simpa using hFqσ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e1
  have hsum := additive Fq
  rw [hFqσ] at hsum
  have hm := (hMin m List.mem_cons_self).2
  rw [additive, w1, w2, e1, ← hsum] at hm
  rcases hσ with rfl | rfl <;> simp at hm

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
