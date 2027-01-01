/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Max

/-!
# Recovering a Boolean assignment from the markers

Four mutually nonadjacent neighbours fill the two sides of both pieces of a pivot or
junction. The output markers fix the pairings at the junctions. Each variable marker
then forces one of the two adjacent pivots to continue through that junction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Switch

open Role

variable {S : Type} {W : Wiring S} (D : Realization W)

private def Uses (s : S) (b : Bool) : Prop :=
  ∃ i j, Near (D.loc (s, input) (0 : Fin 1)) (D.loc (s, pivot) i) ∧
    Near (D.loc (s, pivot) i) (D.loc (port W s b, joint) j)

private theorem toward {x : S × Role} {P : S × Role → Prop} (h : Filled D x P)
    {i} {z y : ℝ} (hx : Near z (D.loc x i)) (hy : Near z y) (hne : ¬ Near (D.loc x i) y) :
    ∃ u j, P u ∧ Near (D.loc x i) (D.loc u j) ∧ Near z (D.loc u j) ∧
      ((D.loc x i < D.loc u j ∧ D.loc u j < y) ∨ (y < D.loc u j ∧ D.loc u j < D.loc x i)) := by
  obtain ⟨u, v, j, l, hu, hv, _, hj, hl, hju, hlv⟩ := h.sides i
  unfold Near at hx hy hne hj hl
  rw [not_and_or] at hne
  rcases hne with hlt | hgt
  · refine ⟨u, j, hu, hj, ?_, .inr ⟨?_, hju⟩⟩
    · constructor <;> linarith
    · linarith
  · refine ⟨v, l, hv, hl, ?_, .inl ⟨hlv, ?_⟩⟩
    · constructor <;> linarith
    · linarith

-- A marker reaching a distant piece forces the first two steps of the path whenever
-- there is just one possible continuation at each of the first two vertices.
private theorem force {x v w m : S × Role} {P Q : S × Role → Prop}
    (h : Filled D x P) (g : Filled D v Q) (hp : P v)
    (one : ∀ u, P u → m ≠ u ∧ (Edge W m u → u = v))
    (two : ∀ u, Q u → m ≠ u ∧ (Edge W m u → u = x ∨ u = w))
    {i k} {y : ℝ} (hx : Near (D.loc m k) (D.loc x i)) (hy : Near (D.loc m k) y)
    (hfar : ¬ Near (D.loc x i) y)
    (he : ∀ j, Near (D.loc v j) y → ∃ l, Near (D.loc v j) (D.loc w l)) :
    ∃ j l, Near (D.loc x i) (D.loc v j) ∧ Near (D.loc v j) (D.loc w l) := by
  obtain ⟨u, j, hu, huj, hm, hlt⟩ := toward D h hx hy hfar
  obtain ⟨hne, hj⟩ := one u hu
  have hu' := hj (D.sound hne hm)
  subst u
  by_cases hyj : Near (D.loc v j) y
  · obtain ⟨l, hl⟩ := he j hyj
    exact ⟨j, l, huj, hl⟩
  obtain ⟨u, l, hu, hl, hmu, hlt'⟩ := toward D g hm hy hyj
  obtain ⟨hne', he'⟩ := two u hu
  rcases he' (D.sound hne' hmu) with heq | heq <;> subst u
  · obtain rfl := h.unique hp huj hl.symm
    rcases hlt with hlt | hlt <;> rcases hlt' with hlt' | hlt' <;> linarith
  · exact ⟨j, l, huj, hl⟩

private def atPivot (W : Wiring S) (s : S) (u : S × Role) : Prop :=
  u = (s, input) ∨ u = (s, spare) ∨ u = (s, joint) ∨ u = (W.var.symm s, joint)

private def atJoint (W : Wiring S) (s : S) (u : S × Role) : Prop :=
  u = (s, pivot) ∨ u = (W.var s, pivot) ∨ u = (s, out true) ∨ u = (W.var s, out false)

private def atInput (W : Wiring S) (s : S) (u : S × Role) : Prop :=
  u = (s, pivot) ∨ u = (W.step.symm s, out (W.bad (W.step.symm s)))

private theorem prev_ne (W : Wiring S) (s : S) : W.var.symm s ≠ s := by
  intro h
  exact W.moves s (by simpa only [h] using W.var.apply_symm_apply s)

private theorem pivot_filled (s : S) : Filled D (s, pivot) (atPivot W s) := by
  let n : Bool × Bool → S × Role
    | (false, false) => (s, input)
    | (false, true) => (s, spare)
    | (true, false) => (s, joint)
    | (true, true) => (W.var.symm s, joint)
  apply filled D n
  · simp [slots]
  · intro u
    simp [atPivot, n, Prod.exists, Bool.exists_bool, eq_comm, or_assoc]
  · rintro ⟨_ | _, _ | _⟩ <;> simp [n, Edge, wire]
  · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;>
      simp [n, Edge, wire, prev_ne W s, (prev_ne W s).symm]

private theorem joint_filled (s : S) : Filled D (s, joint) (atJoint W s) := by
  let n : Bool × Bool → S × Role
    | (false, false) => (s, pivot)
    | (false, true) => (W.var s, pivot)
    | (true, false) => (s, out true)
    | (true, true) => (W.var s, out false)
  apply filled D n
  · simp [slots]
  · intro u
    simp [atJoint, n, Prod.exists, Bool.exists_bool, eq_comm, or_assoc]
  · rintro ⟨_ | _, _ | _⟩ <;> simp [n, Edge, wire, port]
  · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;>
      simp [n, Edge, wire, W.moves s, (W.moves s).symm]

private theorem input_filled (s : S) : Filled D (s, input) (atInput W s) := by
  let n : Bool → S × Role
    | false => (s, pivot)
    | true => (W.step.symm s, out (W.bad (W.step.symm s)))
  apply filled D n
  · simp [slots]
  · intro u
    simp [atInput, n, Bool.exists_bool, eq_comm]
  · rintro (_ | _) <;> simp [n, Edge, wire]
  · rintro (_ | _) (_ | _) <;> simp [n, Edge, wire]

private theorem far {x y : S × Role} (hne : x ≠ y) (he : ¬ Edge W x y) {i j} :
    ¬ Near (D.loc x i) (D.loc y j) := fun h => he (D.sound hne h)

private theorem incompatible (s : S) : ¬(Uses D s true ∧ Uses D s false) := by
  rintro ⟨⟨i, j, hi, hj⟩, l, k, hl, hk⟩
  obtain rfl := (pivot_filled D s).unique (u := (s, input)) (.inl rfl) hi.symm hl.symm
  have ha := far D (x := (s, input)) (y := (port W s true, joint)) (i := (0 : Fin 1))
    (j := j) (by simp) (by simp [Edge, wire])
  have hb := far D (x := (s, input)) (y := (port W s false, joint)) (i := (0 : Fin 1))
    (j := k) (by simp) (by simp [Edge, wire])
  have hc := far D (x := (port W s true, joint)) (y := (port W s false, joint))
    (i := j) (j := k) (by simp [port, (prev_ne W s).symm]) (by simp [Edge, wire])
  unfold Near at *
  rw [not_and_or] at ha hb hc
  rcases ha with h | h <;> rcases hb with h' | h' <;> rcases hc with h'' | h'' <;> linarith

private theorem tag_forces (s : S) (b : Bool) {i} {y : ℝ}
    (hx : Near (D.loc (port W s b, tag) i) (D.loc (s, input) (0 : Fin 1)))
    (hy : Near (D.loc (port W s b, tag) i) y)
    (hfar : ¬ Near (D.loc (s, input) (0 : Fin 1)) y)
    (he : ∀ j, Near (D.loc (s, pivot) j) y →
      ∃ l, Near (D.loc (s, pivot) j) (D.loc (port W s b, joint) l)) : Uses D s b := by
  refine force D (input_filled D s) (pivot_filled D s) (.inl rfl) ?_ ?_ hx hy hfar he
  · rintro u (rfl | rfl) <;> simp [Edge, wire]
  · rintro u (rfl | rfl | rfl | rfl) <;> simp [Edge, wire, eq_comm]

private theorem marker (s : S) : Uses D s true ∨ Uses D (W.var s) false := by
  obtain ⟨i, a, ha⟩ := D.hit (u := (s, tag)) (v := (s, input)) (by simp [Edge, wire])
  obtain ⟨j, a', ha'⟩ := D.hit (u := (s, tag)) (v := (W.var s, input)) (by simp [Edge, wire])
  obtain ⟨k, l, hl⟩ := D.hit (u := (s, tag)) (v := (s, joint)) (by simp [Edge, wire])
  have ea : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have ea' : a' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst a a'
  by_cases hij : i = j
  · subst j
    left
    apply tag_forces D s true ha ha'
    · exact far D (by simp [(W.moves s).symm]) (by simp [Edge, wire])
    · intro p hp
      exact (far D (by simp) (by simp [Edge, wire, (W.moves s).symm]) hp).elim
  by_cases hik : i = k
  · subst k
    exact .inl (tag_forces D s true ha hl (far D (by simp) (by simp [Edge, wire]))
      fun _ h => ⟨l, h⟩)
  have hjk : j = k := by
    have : slots (s, tag).2 = 2 := rfl
    omega
  subst k
  right
  have hport : port W (W.var s) false = s := by simp [port]
  apply tag_forces D (W.var s) false (i := j) (y := D.loc (s, joint) l)
  · rwa [hport]
  · rwa [hport]
  · exact far D (by simp) (by simp [Edge, wire])
  · intro p hp
    rw [hport]
    exact ⟨l, hp⟩

private theorem choices [Finite S] :
    ∃ b : S → Bool, (∀ s, b s = b (W.var s)) ∧ ∀ s, Uses D s (b s) := by
  classical
  let K := {s | ¬ Uses D s true}
  have jump (s : S) (hs : s ∈ K) : Uses D (W.var s) false := (marker D s).resolve_left hs
  have maps : Set.MapsTo W.var K K := fun s hs h => incompatible D _ ⟨h, jump s hs⟩
  have onto := ((Set.toFinite K).injOn_iff_bijOn_of_mapsTo maps).mp W.var.injective.injOn
  have prev (s : S) (hs : W.var s ∈ K) : s ∈ K := by
    obtain ⟨t, ht, he⟩ := onto.2.2 hs
    rwa [← W.var.injective he]
  refine ⟨fun s => if s ∈ K then false else true, fun s => ?_, fun s => ?_⟩
  · simp only [show W.var s ∈ K ↔ s ∈ K from ⟨prev s, fun hs => maps hs⟩]
  · dsimp only
    split
    · rename_i hs
      obtain ⟨t, ht, rfl⟩ := onto.2.2 hs
      exact jump t ht
    · rename_i hs
      exact not_not.mp hs

private theorem exit_pair (s : S) (b : Bool) :
    ∃ i j, Near (D.loc (s, pivot) i) (D.loc (port W s b, joint) j) ∧
      Near (D.loc (port W s b, joint) j) (D.loc (s, out b) (0 : Fin 1)) := by
  obtain ⟨k, i, hi⟩ := D.hit (u := (s, mark b)) (v := (s, pivot)) (by simp [Edge, wire])
  obtain ⟨k', l, hl⟩ := D.hit (u := (s, mark b)) (v := (s, out b)) (by simp [Edge, wire])
  have hk : k' = k := Subsingleton.elim (α := Fin 1) _ _
  have hl' : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst k' l
  refine ⟨i, ?_⟩
  have hp : atPivot W s (port W s b, joint) := by cases b <;> simp [atPivot, port]
  obtain ⟨j, r, hj, hr⟩ := force D (w := (s, out b)) (pivot_filled D s)
    (joint_filled D (port W s b)) hp (by
      rintro u (rfl | rfl | rfl | rfl) <;> simp [Edge, wire, eq_comm]) (by
      rintro u (rfl | rfl | rfl | rfl) <;> simp [Edge, wire, eq_comm] <;> tauto) hi hl
    (far D (by simp) (by simp [Edge, wire])) (fun _ h => ⟨_, h⟩)
  have hr' : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst r
  exact ⟨j, hj, hr⟩

private theorem monotone_path {a b c d e : ℝ} (hab : Near a b) (hbc : Near b c)
    (hcd : Near c d) (hde : Near d e) (hac : ¬ Near a c) (hbd : ¬ Near b d)
    (hce : ¬ Near c e) : (a < b ∧ d < e ∧ a < e) ∨ (b < a ∧ e < d ∧ e < a) := by
  unfold Near at *
  rw [not_and_or] at hac hbd hce
  rcases hbd with h | h
  · right
    rcases hac with h' | h' <;> rcases hce with h'' | h'' <;> exact ⟨by linarith,
      by linarith, by linarith⟩
  · left
    rcases hac with h' | h' <;> rcases hce with h'' | h'' <;> exact ⟨by linarith,
      by linarith, by linarith⟩

private abbrev start (s : S) := D.loc (s, input) (0 : Fin 1)
private abbrev finish (s : S) := D.loc (s, out (W.bad s)) (0 : Fin 1)

private theorem continuation (s : S) (hs : Uses D s (W.bad s)) :
    ∃ i, Near (start D s) (D.loc (s, pivot) i) ∧ Near (finish D s) (start D (W.step s)) ∧
      ((start D s < D.loc (s, pivot) i ∧ finish D s < start D (W.step s) ∧
        start D s < start D (W.step s)) ∨ (D.loc (s, pivot) i < start D s ∧
        start D (W.step s) < finish D s ∧ start D (W.step s) < start D s)) := by
  obtain ⟨i, j, hi, hj⟩ := hs
  obtain ⟨p, q, hp, hq⟩ := exit_pair D s (W.bad s)
  have hport : atPivot W s (port W s (W.bad s), joint) := by
    cases W.bad s <;> simp [atPivot, port]
  have hvar : atJoint W (port W s (W.bad s)) (s, pivot) := by
    cases W.bad s <;> simp [atJoint, port]
  obtain rfl := (pivot_filled D s).unique hport hj hp
  obtain rfl := (joint_filled D _).unique hvar hj.symm hp.symm
  obtain ⟨l, m, hm⟩ := D.hit (u := (s, out (W.bad s))) (v := (W.step s, input))
    (by simp [Edge, wire])
  have hl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have hm' : m = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst l m
  exact ⟨i, hi, hm, monotone_path hi hj hq hm (far D (by simp) (by simp [Edge, wire]))
    (far D (by simp) (by simp [Edge, wire])) (far D (by simp) (by simp [Edge, wire]))⟩

private theorem breaks [Finite S] (b : S → Bool) (h : ∀ s, Uses D s (b s)) :
    Breaks W b := by
  classical
  let _ := Fintype.ofFinite S
  intro K hK closed
  by_contra! no
  have use (s : S) (hs : s ∈ K) : Uses D s (W.bad s) := by rw [← no s hs]; exact h s
  obtain ⟨s, hs, hm⟩ := Finset.exists_max_image (K.toFinite.toFinset) (start D)
    (by obtain ⟨x, hx⟩ := hK; exact ⟨x, by simpa using hx⟩)
  simp only [Set.Finite.mem_toFinset] at hs hm
  have onto := ((Set.toFinite K).injOn_iff_bijOn_of_mapsTo
    (f := W.step) (fun {x} hx => closed x hx)).mp W.step.injective.injOn
  obtain ⟨t, ht, rfl⟩ := onto.2.2 hs
  obtain ⟨_, _, h₁, h₂⟩ := continuation D t (use t ht)
  obtain ⟨i, h₃, _, h₄⟩ := continuation D (W.step t) (use _ hs)
  have hl := (h₂.resolve_right fun h' => (hm t ht).not_gt h'.2.2).2.1
  have hr := (h₄.resolve_left fun h' => (hm _ (closed _ hs)).not_gt h'.2.2).1
  have hn : ¬ Near (finish D t) (D.loc (W.step t, pivot) i) :=
    far D (by simp) (by simp [Edge, wire])
  apply hn
  unfold Near at h₁ h₃
  constructor <;> linarith

/-- For a finite set of switches, a drawing with the specified piece counts determines
consistent choices and breaks all clause cycles. -/
public theorem extract [Finite S] (D : Realization W) : Accepts W := by
  obtain ⟨b, hv, hb⟩ := choices D
  exact ⟨b, hv, breaks D b hb⟩

end MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Switch
