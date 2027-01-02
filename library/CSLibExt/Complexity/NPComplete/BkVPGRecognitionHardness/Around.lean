/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Parity
import Mathlib.Tactic.NormNum

/-!
# The four faces around a point of two loops

Crossing a lattice edge changes the winding number of a simple loop exactly when the loop has a step
along it. So at a point with positive coordinates on two simple loops that have the same steps
there, the four faces around the point are cut the same way by both loops; if the chosen sides of
the two loops are disjoint, each of these faces lies on one of them. This is how a path passes from
one face of a mesh to its neighbour through a door.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition
open StatMech.Lattice

/- The signed number of steps of a simple loop along a vertical lattice edge is not `0` exactly when
the edge carries a step. -/
private theorem vcross_step {L : List (ℕ × ℕ)} (h : SimpleLoop L) (x y : ℕ) :
    (vcross (csteps L) ((x : ℤ) - 1, (y : ℤ)) ≠ 0) ↔
      (((x, y), (x, y + 1)) ∈ csteps L ∨ ((x, y + 1), (x, y)) ∈ csteps L) := by
  have hnd := csteps_sym_nodup h
  constructor
  · intro hv
    by_contra hno
    push Not at hno
    apply hv
    refine vcross_eq_zero fun e he hE => ?_
    obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
    simp only at hE
    rcases hE with ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
    · have : ((e1, e2), (e3, e4)) = ((x, y), (x, y + 1)) := by
        simp only [Prod.mk.injEq]; omega
      exact hno.1 (this ▸ he)
    · have : ((e1, e2), (e3, e4)) = ((x, y + 1), (x, y)) := by
        simp only [Prod.mk.injEq]; omega
      exact hno.2 (this ▸ he)
  · rintro (he | he)
    · unfold vcross
      rw [sum_single hnd _ (E := s((x, y), (x, y + 1))) _ he rfl]
      · simp
      · intro e he' ; split_ifs with c1 c2
        · exfalso; apply he'; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c1; rw [Sym2.eq_iff]; left; simp only [Prod.mk.injEq]; omega
        · exfalso; apply he'; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c2; rw [Sym2.eq_iff]; right; simp only [Prod.mk.injEq]; omega
        · rfl
    · unfold vcross
      rw [sum_single hnd _ (E := s((x, y + 1), (x, y))) _ he rfl]
      · simp
      · intro e he' ; split_ifs with c1 c2
        · exfalso; apply he'; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c1; rw [Sym2.eq_iff]; right; simp only [Prod.mk.injEq]; omega
        · exfalso; apply he'; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c2; rw [Sym2.eq_iff]; left; simp only [Prod.mk.injEq]; omega
        · rfl

/- `vcross_step` for horizontal edges. -/
private theorem hcross_step {L : List (ℕ × ℕ)} (h : SimpleLoop L) (x y : ℕ) :
    (hcross (csteps L) ((x : ℤ), (y : ℤ) - 1) ≠ 0) ↔
      (((x, y), (x + 1, y)) ∈ csteps L ∨ ((x + 1, y), (x, y)) ∈ csteps L) := by
  have hnd := csteps_sym_nodup h
  rw [hcross_eq]
  constructor
  · intro hv
    by_contra hno
    push Not at hno
    apply hv
    rw [← hcross_eq]
    refine hcross_eq_zero fun e he hE => ?_
    obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
    simp only at hE
    rcases hE with ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
    · have : ((e1, e2), (e3, e4)) = ((x, y), (x + 1, y)) := by
        simp only [Prod.mk.injEq]; omega
      exact hno.1 (this ▸ he)
    · have : ((e1, e2), (e3, e4)) = ((x + 1, y), (x, y)) := by
        simp only [Prod.mk.injEq]; omega
      exact hno.2 (this ▸ he)
  · rintro (he | he)
    · rw [sum_single hnd _ (E := s((x, y), (x + 1, y))) _ he rfl]
      · simp [hstep]
      · intro e he' ; unfold hstep; split_ifs with c1 c2
        · exfalso; apply he'; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c1; rw [Sym2.eq_iff]; left; simp only [Prod.mk.injEq]; omega
        · exfalso; apply he'; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c2; rw [Sym2.eq_iff]; right; simp only [Prod.mk.injEq]; omega
        · rfl
    · rw [sum_single hnd _ (E := s((x + 1, y), (x, y))) _ he rfl]
      · simp [hstep]
      · intro e he' ; unfold hstep; split_ifs with c1 c2
        · exfalso; apply he'; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c1; rw [Sym2.eq_iff]; right; simp only [Prod.mk.injEq]; omega
        · exfalso; apply he'; obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
          simp only at c2; rw [Sym2.eq_iff]; left; simp only [Prod.mk.injEq]; omega
        · rfl

/- Propositional core of the four faces around a point on two loops with the same steps there. -/
private theorem four_faces_logic : ∀ A0 A1 A2 A3 B0 B1 B2 B3 : Bool,
    ((A0 == A1) == (B0 == B1)) = true → ((A1 == A2) == (B1 == B2)) = true →
    ((A2 == A3) == (B2 == B3)) = true → ((A3 == A0) == (B3 == B0)) = true →
    (A0 && B0) = false → (A1 && B1) = false → (A2 && B2) = false → (A3 && B3) = false →
    (A0 || A1 || A2 || A3) = true →
    (A0 || B0) = true ∧ (A1 || B1) = true ∧ (A2 || B2) = true ∧ (A3 || B3) = true := by
  decide

/- A two-valued function: equality of values is equality of the test `= ω`. -/
private theorem eq_iff_test {σ ω a b : ℤ} (ha : a = 0 ∨ a = σ) (hb : b = 0 ∨ b = σ) (hσ : σ ≠ 0)
    (hω : ω = 0 ∨ ω = σ) : a = b ↔ (a = ω ↔ b = ω) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hω with rfl | rfl <;>
    simp_all [eq_comm]

/- At a point with positive coordinates, the steps of a simple loop decide which neighbouring faces
around the point have equal winding numbers. -/
private theorem edge_facts {L : List (ℕ × ℕ)} (h : SimpleLoop L) {x y : ℕ} (hx : 1 ≤ x)
    (hy : 1 ≤ y) :
    (wind (csteps L) ((x : ℤ) - 1, (y : ℤ) - 1) = wind (csteps L) ((x : ℤ), (y : ℤ) - 1) ↔
      ¬(((x, y - 1), (x, y)) ∈ csteps L ∨ ((x, y), (x, y - 1)) ∈ csteps L)) ∧
    (wind (csteps L) ((x : ℤ), (y : ℤ) - 1) = wind (csteps L) ((x : ℤ), (y : ℤ)) ↔
      ¬(((x, y), (x + 1, y)) ∈ csteps L ∨ ((x + 1, y), (x, y)) ∈ csteps L)) ∧
    (wind (csteps L) ((x : ℤ), (y : ℤ)) = wind (csteps L) ((x : ℤ) - 1, (y : ℤ)) ↔
      ¬(((x, y), (x, y + 1)) ∈ csteps L ∨ ((x, y + 1), (x, y)) ∈ csteps L)) ∧
    (wind (csteps L) ((x : ℤ) - 1, (y : ℤ)) = wind (csteps L) ((x : ℤ) - 1, (y : ℤ) - 1) ↔
      ¬(((x - 1, y), (x, y)) ∈ csteps L ∨ ((x, y), (x - 1, y)) ∈ csteps L)) := by
  have hcl := closed_csteps L
  have v1 := wind_sub_right (csteps L) ((x : ℤ) - 1, (y : ℤ) - 1)
  have v2 := wind_sub_right (csteps L) ((x : ℤ) - 1, (y : ℤ))
  have u1 := wind_sub_up' hcl h.adj ((x : ℤ), (y : ℤ) - 1)
  have u2 := wind_sub_up' hcl h.adj ((x : ℤ) - 1, (y : ℤ) - 1)
  simp only [sub_add_cancel] at v1 v2 u1 u2
  have s1 := vcross_step h x (y - 1)
  have s2 := vcross_step h x y
  have s3 := hcross_step h x y
  have s4 := hcross_step h (x - 1) y
  have cy : ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 := by omega
  have cx : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
  rw [cy, show y - 1 + 1 = y by omega] at s1
  rw [cx, show x - 1 + 1 = x by omega] at s4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← s1, ← v1]; constructor <;> intro hh <;> omega
  · rw [← s3]; constructor <;> intro hh <;> omega
  · rw [← s2]; constructor <;> intro hh <;> omega
  · rw [← s4]; constructor <;> intro hh <;> omega

/- **Faces around a point on two loops.** Let a point `c` with positive coordinates lie on two
simple loops that have the same steps at `c`, and choose a side of each loop, given by its winding
number `ω1` or `ω2`. If no face is on both chosen sides, then each of the four faces around `c` is
on one of them. -/
theorem four_faces {L1 L2 : List (ℕ × ℕ)} (h1 : SimpleLoop L1) (h2 : SimpleLoop L2) {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) {ω1 ω2 : ℤ}
    (same : ∀ d : ℕ × ℕ, GridAdj (x, y) d →
      (((x, y), d) ∈ csteps L1 ∨ (d, (x, y)) ∈ csteps L1 ↔
        ((x, y), d) ∈ csteps L2 ∨ (d, (x, y)) ∈ csteps L2))
    (hc1 : ∃ d, ((x, y), d) ∈ csteps L1)
    (hω1 : ∃ σ, (σ = 1 ∨ σ = -1) ∧ (∀ f : Site 2, wind (csteps L1) (f 0, f 1) = 0 ∨
      wind (csteps L1) (f 0, f 1) = σ) ∧ (ω1 = 0 ∨ ω1 = σ))
    (hω2 : ∃ σ, (σ = 1 ∨ σ = -1) ∧ (∀ f : Site 2, wind (csteps L2) (f 0, f 1) = 0 ∨
      wind (csteps L2) (f 0, f 1) = σ) ∧ (ω2 = 0 ∨ ω2 = σ))
    (disj : ∀ f : ℤ × ℤ, ¬(wind (csteps L1) f = ω1 ∧ wind (csteps L2) f = ω2)) :
    ∀ f : ℤ × ℤ, Around (x, y) f → wind (csteps L1) f = ω1 ∨ wind (csteps L2) f = ω2 := by
  obtain ⟨σ1, hσ1, two1, hw1⟩ := hω1
  obtain ⟨σ2, hσ2, two2, hw2⟩ := hω2
  have t1 : ∀ f : ℤ × ℤ, wind (csteps L1) f = 0 ∨ wind (csteps L1) f = σ1 := fun f => by
    simpa using two1 ![f.1, f.2]
  have t2 : ∀ f : ℤ × ℤ, wind (csteps L2) f = 0 ∨ wind (csteps L2) f = σ2 := fun f => by
    simpa using two2 ![f.1, f.2]
  have n1 : σ1 ≠ 0 := by rcases hσ1 with rfl | rfl <;> norm_num
  have n2 : σ2 ≠ 0 := by rcases hσ2 with rfl | rfl <;> norm_num
  obtain ⟨E1, E2, E3, E4⟩ := edge_facts h1 hx hy
  obtain ⟨F1, F2, F3, F4⟩ := edge_facts h2 hx hy
  have g1 := same (x, y - 1) (.inl ⟨rfl, .inr (by simp only; omega)⟩)
  have g2 := same (x + 1, y) (.inr ⟨rfl, .inl rfl⟩)
  have g3 := same (x, y + 1) (.inl ⟨rfl, .inl rfl⟩)
  have g4 := same (x - 1, y) (.inr ⟨rfl, .inr (by simp only; omega)⟩)
  set q0 : ℤ × ℤ := ((x : ℤ) - 1, (y : ℤ) - 1)
  set q1 : ℤ × ℤ := ((x : ℤ), (y : ℤ) - 1)
  set q2 : ℤ × ℤ := ((x : ℤ), (y : ℤ))
  set q3 : ℤ × ℤ := ((x : ℤ) - 1, (y : ℤ))
  have T1 := fun a b => eq_iff_test (t1 a) (t1 b) n1 hw1
  have T2 := fun a b => eq_iff_test (t2 a) (t2 b) n2 hw2
  have hab01 : wind (csteps L1) q0 = wind (csteps L1) q1 ↔
    wind (csteps L2) q0 = wind (csteps L2) q1 := by
    rw [E1, F1]; exact not_congr (or_comm.trans (g1.trans or_comm))
  have hab12 : wind (csteps L1) q1 = wind (csteps L1) q2 ↔
    wind (csteps L2) q1 = wind (csteps L2) q2 := by
    rw [E2, F2]; exact not_congr g2
  have hab23 : wind (csteps L1) q2 = wind (csteps L1) q3 ↔
    wind (csteps L2) q2 = wind (csteps L2) q3 := by
    rw [E3, F3]; exact not_congr g3
  have hab30 : wind (csteps L1) q3 = wind (csteps L1) q0 ↔
    wind (csteps L2) q3 = wind (csteps L2) q0 := by
    rw [E4, F4]; exact not_congr (or_comm.trans (g4.trans or_comm))
  rw [T1, T2] at hab01 hab12 hab23 hab30
  -- one of the four faces is on the `ω₁` side
  have hA : wind (csteps L1) q0 = ω1 ∨ wind (csteps L1) q1 = ω1 ∨ wind (csteps L1) q2 = ω1 ∨
      wind (csteps L1) q3 = ω1 := by
    by_contra hno
    push Not at hno
    obtain ⟨n0, n1', n2', n3⟩ := hno
    have all : ∀ q ∈ [q0, q1, q2, q3], wind (csteps L1) q ≠ ω1 := by simp [n0, n1', n2', n3]
    -- all four faces then have the same winding, so `L1` has no step at the point
    have e0 : wind (csteps L1) q0 = wind (csteps L1) q1 := (T1 _ _).mpr (iff_of_false n0 n1')
    have e1 : wind (csteps L1) q1 = wind (csteps L1) q2 := (T1 _ _).mpr (iff_of_false n1' n2')
    have e2 : wind (csteps L1) q2 = wind (csteps L1) q3 := (T1 _ _).mpr (iff_of_false n2' n3)
    have e3 : wind (csteps L1) q3 = wind (csteps L1) q0 := (T1 _ _).mpr (iff_of_false n3 n0)
    obtain ⟨d, hd⟩ := hc1
    have hadj := h1.adj _ hd
    simp only at hadj
    obtain ⟨d1, d2⟩ := d
    simp only [GridAdj] at hadj
    rcases hadj with ⟨rfl, h' | h'⟩ | ⟨rfl, h' | h'⟩
    · exact (E3.mp e2) (.inl (by rw [h']; exact hd))
    · exact (E1.mp e0) (.inr (by rw [show y - 1 = d2 by omega]; exact hd))
    · exact (E2.mp e1) (.inl (by rw [h']; exact hd))
    · exact (E4.mp e3) (.inr (by rw [show x - 1 = d1 by omega]; exact hd))
  have key := four_faces_logic (decide (wind (csteps L1) q0 = ω1))
    (decide (wind (csteps L1) q1 = ω1))
    (decide (wind (csteps L1) q2 = ω1)) (decide (wind (csteps L1) q3 = ω1))
    (decide (wind (csteps L2) q0 = ω2)) (decide (wind (csteps L2) q1 = ω2))
    (decide (wind (csteps L2) q2 = ω2)) (decide (wind (csteps L2) q3 = ω2))
    (by simpa using hab01) (by simpa using hab12) (by simpa using hab23) (by simpa using hab30)
    (by simpa using disj q0) (by simpa using disj q1) (by simpa using disj q2)
      (by simpa using disj q3)
    (by simpa [or_assoc] using hA)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at key
  intro f hf
  obtain ⟨k0, k1, k2, k3⟩ := key
  obtain ⟨f1, f2⟩ := f
  simp only [Around] at hf
  rcases hf with ⟨rfl | rfl, rfl | rfl⟩
  · exact k2
  · exact k1
  · exact k3
  · exact k0

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
