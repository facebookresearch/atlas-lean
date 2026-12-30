/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.Automorphism.GraphMap
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Exponential growth from a weighted train track

Between successive edges of positive weight we retain the group element of the intervening
zero-weight path. If no such turn in an edge image ever becomes degenerate, substitution
preserves this property, and free reduction can remove only edges of weight zero.

In a sufficiently long iterate of an expanding edge some oriented edge of positive weight
occurs twice. The intervening circuit, including the first occurrence but not the second,
can be repeated arbitrarily often: its closing turn is already present in the iterate.
Applying the weight calculation to all these powers gives a lower bound unaffected by
conjugation, and the marking compares it with cyclically reduced length in the free group.
-/

open FreeGroup (GraphRepresentative IsEdgePath)

variable {G : Type} [Group G] {φ : MulAut G}

/-- **Weighted train-track condition.** In a graph representative of an automorphism, give
all edges nonnegative real weights $w$, the same in both directions. The weight of a path
is the sum of its edge weights with multiplicities. For a real factor $t$ and a set $L$ of
edges, require that the image of each $x$ in $L$ uses only edges in $L$ and weighs $t w(x)$.
For every direction $d$ of positive weight in $L$, the image of $d$ must have a first edge
$D(d)$ of positive weight, preceded by a prefix $P(d)$ of weight zero. The image of a reverse
direction is the reverse path with orientations reversed.

In each edge image from $L$, take every pair $a,b$ of successive positive-weight directions
with intervening word $u$ of weight zero. Starting with the reverse of $a$, the free group
element of $u$, and $b$, iterate the following rule on triples, where $f_*$ denotes edge
substitution in the free group and prefixes stand for their group elements:

$$(d,g,e) ↦ (D(d), P(d)^{-1} f_*(g) P(e), D(e)).$$

No iterate, including the initial triple, may be of the form $(d,1,d)$. The condition alone
allows $L$ empty or all weights zero.

See also M. Bestvina and M. Handel, Train tracks and automorphisms of free groups, Ann. of Math. 135
(1992). -/
@[expose] public def FreeGroup.GraphRepresentative.IsWeightedTrainTrack
    (R : GraphRepresentative φ) (t : ℝ) (w : R.X → ℝ) (L : Set R.X) : Prop :=
  let weight (l : List (R.X × Bool)) := (l.map fun a => w a.1).sum
  let image (d : R.X × Bool) := if d.2 then R.f d.1 else FreeGroup.invRev (R.f d.1)
  let σ := FreeGroup.lift fun x => FreeGroup.mk (R.f x)
  (∀ x, 0 ≤ w x) ∧ (∀ x ∈ L, ∀ a ∈ R.f x, a.1 ∈ L) ∧
    (∀ x ∈ L, weight (R.f x) = t * w x) ∧
    ∃ (P : R.X × Bool → List (R.X × Bool)) (D : R.X × Bool → R.X × Bool),
      (∀ d : R.X × Bool, d.1 ∈ L → 0 < w d.1 →
        ∃ rest, image d = P d ++ D d :: rest ∧ weight (P d) = 0 ∧ 0 < w (D d).1) ∧
      let turn (z : (R.X × Bool) × FreeGroup R.X × (R.X × Bool)) :=
        (D z.1, (FreeGroup.mk (P z.1))⁻¹ * σ z.2.1 * FreeGroup.mk (P z.2.2), D z.2.2)
      ∀ x ∈ L, ∀ p a u b q, R.f x = p ++ a :: (u ++ b :: q) →
        0 < w a.1 → weight u = 0 → 0 < w b.1 → ∀ (k : ℕ) (d : R.X × Bool),
          turn^[k] ((a.1, !a.2), FreeGroup.mk u, b) ≠ (d, 1, d)

namespace MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal

section Turns

variable {X : Type} [DecidableEq X] {w : X → ℝ}

omit [DecidableEq X] in
/- For nonnegative letter weights, a word has weight zero exactly when all its letters do. -/
private theorem wt_eq_zero (hw : ∀ x, 0 ≤ w x) {l : List (X × Bool)} :
    wt w l = 0 ↔ ∀ a ∈ l, w a.1 = 0 := by
  induction l with
  | nil => simp [wt]
  | cons a l ih =>
    rw [wt_cons, add_eq_zero_iff_of_nonneg (hw _) (wt_nonneg hw _), ih, List.forall_mem_cons]

/- The opposite direction. -/
private def dflip (d : X × Bool) : X × Bool := (d.1, !d.2)

end Turns

/- Send `(d, g, e)` to the directions chosen by `D`, joining them by the image of `g`
adjusted by the two prefixes chosen by `P`. In the train track conditions, `D` selects the
first positive letter after a prefix of weight zero. -/
private def graphTurn (R : GraphRepresentative φ) (P : R.X × Bool → List (R.X × Bool))
    (D : R.X × Bool → R.X × Bool) (z : (R.X × Bool) × FreeGroup R.X × (R.X × Bool)) :
    (R.X × Bool) × FreeGroup R.X × (R.X × Bool) :=
  (D z.1, (FreeGroup.mk (P z.1))⁻¹ * wordHom R.f z.2.1 * FreeGroup.mk (P z.2.2), D z.2.2)

noncomputable section TurnChecks

variable {X : Type} {w : X → ℝ}

/- The cursor records the reverse of the last positive letter and the group element
read since it. Before any positive letter the cursor is empty. -/
private abbrev Cursor (X : Type) := Option ((X × Bool) × FreeGroup X)

private theorem dflip_twice (a : X × Bool) : dflip (dflip a) = a := by
  simp [dflip]

private def crossLetter (w : X → ℝ) (s : Cursor X) (a : X × Bool) : Cursor X :=
  if 0 < w a.1 then some (dflip a, 1)
  else s.map fun z => (z.1, z.2 * FreeGroup.mk [a])

private def readPath (w : X → ℝ) (s : Cursor X) (l : List (X × Bool)) : Cursor X :=
  l.foldl (crossLetter w) s

private def Admissible (w : X → ℝ) (P : X × Bool → FreeGroup X → X × Bool → Prop) :
    Cursor X → List (X × Bool) → Prop
  | _, [] => True
  | s, a :: l => (∀ d g, s = some (d, g) → 0 < w a.1 → P d g a) ∧
        Admissible w P (crossLetter w s a) l

variable {P : X × Bool → FreeGroup X → X × Bool → Prop}

private theorem admissible_append (s : Cursor X) (l q : List (X × Bool)) :
    Admissible w P s (l ++ q) ↔ Admissible w P s l ∧ Admissible w P (readPath w s l) q := by
  induction l generalizing s with
  | nil => simp [Admissible, readPath]
  | cons a l ih =>
    rw [List.cons_append, Admissible, Admissible, ih, and_assoc]
    rfl

private theorem read_zero (hw : ∀ x, 0 ≤ w x) (s : Cursor X) {l : List (X × Bool)}
    (hl : wt w l = 0) : readPath w s l = s.map fun z => (z.1, z.2 * FreeGroup.mk l) := by
  induction l generalizing s with
  | nil => simp [readPath, ← FreeGroup.one_eq_mk]
  | cons a l ih =>
    rw [wt_cons] at hl
    have ha := hw a.1
    have hb := wt_nonneg hw l
    have hz : ¬ 0 < w a.1 := by linarith
    change readPath w (crossLetter w s a) l = _
    rw [ih _ (by linarith), crossLetter, ite_eq_right hz,
      show FreeGroup.mk (a :: l) = FreeGroup.mk [a] * FreeGroup.mk l from rfl]
    cases s <;> simp [mul_assoc]

private theorem read_last (hw : ∀ x, 0 ≤ w x) (s : Cursor X) {q l : List (X × Bool)}
    {a : X × Bool} (ha : 0 < w a.1) (hl : wt w l = 0) :
    readPath w s (q ++ a :: l) = some (dflip a, FreeGroup.mk l) := by
  rw [readPath, List.foldl_append, List.foldl_cons]
  change readPath w (crossLetter w _ _) _ = _
  rw [read_zero hw _ hl, crossLetter, ite_eq_left ha, Option.map_some, one_mul]

private theorem admissible_of_turns (hw : ∀ x, 0 ≤ w x) {l : List (X × Bool)} {s : Cursor X}
    (ht : ∀ p a u b q, l = p ++ a :: (u ++ b :: q) → 0 < w a.1 → wt w u = 0 → 0 < w b.1 →
      P (dflip a) (FreeGroup.mk u) b)
    (hf : ∀ d g u b q, s = some (d, g) → l = u ++ b :: q → wt w u = 0 → 0 < w b.1 →
      P d (g * FreeGroup.mk u) b) : Admissible w P s l := by
  induction l generalizing s with
  | nil => exact trivial
  | cons a l ih =>
    constructor
    · intro d g he ha
      simpa only [← FreeGroup.one_eq_mk, mul_one] using hf d g [] a l he rfl rfl ha
    apply ih
    · intro p c u b q he
      exact ht (a :: p) c u b q (by rw [he]; rfl)
    intro d g u b q hd hl hz hb
    rw [crossLetter] at hd
    split at hd
    next ha =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
      rw [one_mul]
      exact ht [] a u b q (by rw [hl]; rfl) ha hz hb
    next ha =>
      rcases s with _ | ⟨c, x⟩
      · simp at hd
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
      have he : wt w (a :: u) = 0 := by rw [wt_cons]; linarith [hw a.1]
      rw [mul_assoc, FreeGroup.mul_mk]
      exact hf _ _ (a :: u) b q rfl (by rw [hl]; rfl) he hb

private theorem admissible_step (hw : ∀ x, 0 ≤ w x) (hp : ∀ d, ¬ P d 1 d)
    {l l' : List (X × Bool)} (h : Admissible w P none l) (hstep : FreeGroup.Red.Step l l') :
    Admissible w P none l' ∧ wt w l' = wt w l := by
  obtain ⟨p, q, i, b⟩ := hstep
  rename_i p q i b
  rw [admissible_append] at h
  obtain ⟨h1, _, h2, h3⟩ := h
  have hz : w i = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (hw i) (Ne.symm hne)
    exact hp (i, !b) (h2 _ _ (by simp [crossLetter, hpos, dflip]) hpos)
  rw [admissible_append, wt_append, wt_append, wt_cons, wt_cons]
  refine ⟨⟨h1, ?_⟩, by simp [hz]⟩
  let s := readPath w none p
  have he : crossLetter w (crossLetter w s (i, b)) (i, !b) = s := by
    cases s <;> cases b <;> simp [crossLetter, hz, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of]
  change Admissible w P s q
  rw [← he]
  exact h3

private theorem admissible_length [DecidableEq X] (hw : ∀ x, 0 ≤ w x)
    (hp : ∀ d, ¬ P d 1 d) {l : List (X × Bool)} (h : Admissible w P none l) :
    len w (FreeGroup.mk l) = wt w l := by
  rw [len, FreeGroup.toWord_mk]
  have hr : FreeGroup.Red l (FreeGroup.reduce l) := FreeGroup.reduce.red
  generalize FreeGroup.reduce l = l' at *
  suffices Admissible w P none l' ∧ wt w l' = wt w l from this.2
  induction hr with
  | refl => exact ⟨h, rfl⟩
  | tail _ hs ih =>
    obtain ⟨ha, he⟩ := admissible_step hw hp ih.1 hs
    exact ⟨ha, he.trans ih.2⟩

end TurnChecks

section MovingTurns

variable {R : GraphRepresentative φ} {t : ℝ} {w : R.X → ℝ} {L : Set R.X}
    {P : R.X × Bool → List (R.X × Bool)} {D : R.X × Bool → R.X × Bool}

private def SafeTurn (R : GraphRepresentative φ) (P : R.X × Bool → List (R.X × Bool))
    (D : R.X × Bool → R.X × Bool) (a : R.X × Bool) (g : FreeGroup R.X) (b : R.X × Bool) : Prop :=
  ∀ (k : ℕ) (d : R.X × Bool), (graphTurn R P D)^[k] (a, g, b) ≠ (d, 1, d)

private theorem SafeTurn.reversed {a b : R.X × Bool} {g : FreeGroup R.X}
    (h : SafeTurn R P D a g b) : SafeTurn R P D b g⁻¹ a := by
  let rev (z : (R.X × Bool) × FreeGroup R.X × (R.X × Bool)) := (z.2.2, z.2.1⁻¹, z.1)
  have hc : Function.Commute rev (graphTurn R P D) := by
    intro z
    simp [rev, graphTurn, mul_assoc]
  intro k d he
  apply h k d
  have hs := hc.iterate_right k (b, g⁻¹, a)
  rw [he] at hs
  simpa [rev] using hs.symm

private theorem SafeTurn.next {a b : R.X × Bool} {g : FreeGroup R.X}
    (h : SafeTurn R P D a g b) : SafeTurn R P D (D a)
      ((FreeGroup.mk (P a))⁻¹ * wordHom R.f g * FreeGroup.mk (P b)) (D b) := by
  intro k d
  have hn := h (k + 1) d
  rw [Function.iterate_succ_apply] at hn
  exact hn

private def InternalTurns (R : GraphRepresentative φ) (w : R.X → ℝ)
    (P : R.X × Bool → List (R.X × Bool)) (D : R.X × Bool → R.X × Bool)
    (l : List (R.X × Bool)) : Prop :=
  ∀ p a u b q, l = p ++ a :: (u ++ b :: q) → 0 < w a.1 → wt w u = 0 → 0 < w b.1 →
    SafeTurn R P D (dflip a) (FreeGroup.mk u) b

private theorem InternalTurns.rev {l : List (R.X × Bool)} (h : InternalTurns R w P D l) :
    InternalTurns R w P D (FreeGroup.invRev l) := by
  intro p a u b q he ha hu hb
  have hl : l = FreeGroup.invRev q ++ dflip b ::
      (FreeGroup.invRev u ++ dflip a :: FreeGroup.invRev p) := by
    rw [← FreeGroup.invRev_invRev (L₁ := l), he]
    rw [FreeGroup.invRev_append, FreeGroup.invRev_cons, FreeGroup.invRev_append,
      FreeGroup.invRev_cons (a := b)]
    simp only [List.append_assoc]
    rfl
  have ht := h _ _ _ _ _ hl hb (by rw [wt_invRev]; exact hu) ha
  rw [dflip_twice, ← FreeGroup.inv_mk] at ht
  simpa only [inv_inv] using ht.reversed

private theorem subst_scale (hc : ∀ x ∈ L, ∀ a ∈ R.f x, a.1 ∈ L)
    (hs : ∀ x ∈ L, wt w (R.f x) = t * w x) {a : R.X × Bool} (ha : a.1 ∈ L) :
    (∀ b ∈ dirWord R.f a, b.1 ∈ L) ∧ wt w (dirWord R.f a) = t * w a.1 := by
  rw [dirWord]
  split
  · exact ⟨hc _ ha, hs _ ha⟩
  refine ⟨?_, by rw [wt_invRev, hs _ ha]⟩
  intro b hb
  simp only [FreeGroup.invRev, List.mem_map, List.mem_reverse] at hb
  obtain ⟨c, h, rfl⟩ := hb
  exact hc _ ha c h

/- If the weights of the images of the letters of a closed set are scaled by `t`, so are those of
the images of the words in these letters. -/
private theorem subst_weight (hc : ∀ x ∈ L, ∀ a ∈ R.f x, a.1 ∈ L)
    (hs : ∀ x ∈ L, wt w (R.f x) = t * w x) {l : List (R.X × Bool)}
    (hl : ∀ a ∈ l, a.1 ∈ L) : (∀ a ∈ l.flatMap (dirWord R.f), a.1 ∈ L) ∧
      wt w (l.flatMap (dirWord R.f)) = t * wt w l := by
  induction l with
  | nil => simp [wt]
  | cons a l ih =>
    obtain ⟨hm, he⟩ := ih fun b hb => hl _ (List.mem_cons_of_mem _ hb)
    obtain ⟨ha, he'⟩ := subst_scale (R := R) hc hs (hl a List.mem_cons_self)
    rw [List.flatMap_cons, wt_append, he, he', wt_cons, mul_add]
    exact ⟨fun b hb => (List.mem_append.mp hb).elim (ha b) (hm b), rfl⟩

private def mapCursor (R : GraphRepresentative φ) (P : R.X × Bool → List (R.X × Bool))
    (D : R.X × Bool → R.X × Bool) (s : Cursor R.X) : Cursor R.X :=
  s.map fun z => (D z.1, (FreeGroup.mk (P z.1))⁻¹ * wordHom R.f z.2)

/- With nonnegative weights, the first positive letter and the prefix preceding it
are uniquely determined. -/
private theorem first_pos_unique {X : Type} {u : X → ℝ} (hu : ∀ i, 0 ≤ u i)
    {l r p q : List (X × Bool)} {a b : X × Bool} (hl : wt u l = 0) (hr : wt u r = 0)
    (ha : 0 < u a.1) (hb : 0 < u b.1) (he : l ++ a :: p = r ++ b :: q) : l = r ∧ a = b := by
  classical
  let P := fun i : X × Bool => decide (u i.1 = 0)
  have h : l = r := by
    have h1 : ∀ i ∈ l, P i = true := fun i hi => decide_eq_true ((wt_eq_zero hu).mp hl i hi)
    have h2 : ∀ i ∈ r, P i = true := fun i hi => decide_eq_true ((wt_eq_zero hu).mp hr i hi)
    have hz := congrArg (List.takeWhile P) he
    rw [List.takeWhile_append_of_pos h1, List.takeWhile_append_of_pos h2] at hz
    simpa [P, List.takeWhile, ha.ne', hb.ne'] using hz
  subst r
  exact ⟨rfl, (List.cons.inj (List.append_cancel_left he)).1⟩

private def LeadsWith (R : GraphRepresentative φ) (w : R.X → ℝ) (L : Set R.X)
    (P : R.X × Bool → List (R.X × Bool)) (D : R.X × Bool → R.X × Bool) : Prop :=
  ∀ d : R.X × Bool, d.1 ∈ L → 0 < w d.1 →
    ∃ rest, dirWord R.f d = P d ++ D d :: rest ∧ wt w (P d) = 0 ∧ 0 < w (D d).1

private theorem read_substitution (hw : ∀ x, 0 ≤ w x) (h : LeadsWith R w L P D)
    {a : R.X × Bool} (ha : a.1 ∈ L) (hs : wt w (dirWord R.f a) = t * w a.1)
    (s : Cursor R.X) : readPath w (mapCursor R P D s) (dirWord R.f a) =
      mapCursor R P D (crossLetter w s a) := by
  rw [crossLetter]
  split
  next hp =>
    obtain ⟨r, hr, hz, hd⟩ := h (dflip a) ha hp
    have he : dirWord R.f a = FreeGroup.invRev r ++ dflip (D (dflip a)) ::
        FreeGroup.invRev (P (dflip a)) := by
      have hh : dirWord R.f a = FreeGroup.invRev (dirWord R.f (dflip a)) := by
        rcases a with ⟨i, _ | _⟩ <;> simp [dirWord, dflip]
      rw [hh, hr, FreeGroup.invRev_append, FreeGroup.invRev_cons, List.append_assoc]
      rfl
    rw [he, read_last hw _ (a := dflip (D (dflip a))) hd
      (l := FreeGroup.invRev (P (dflip a))) (by rwa [wt_invRev]), dflip_twice,
      ← FreeGroup.inv_mk]
    simp [mapCursor]
  next hn =>
    have hz : wt w (dirWord R.f a) = 0 := by
      rw [hs, le_antisymm (le_of_not_gt hn) (hw _), mul_zero]
    rw [read_zero hw _ hz, dirWord_mk]
    cases s <;> simp [mapCursor, mul_assoc]

end MovingTurns

section TrackLength

variable {R : GraphRepresentative φ} {t : ℝ} {w : R.X → ℝ} {L : Set R.X}
    {P : R.X × Bool → List (R.X × Bool)} {D : R.X × Bool → R.X × Bool}

private theorem admissible_image (hw : ∀ x, 0 ≤ w x) (h : LeadsWith R w L P D)
    {a : R.X × Bool} (ha : a.1 ∈ L) (hs : wt w (dirWord R.f a) = t * w a.1)
    (htr : InternalTurns R w P D (R.f a.1)) {s : Cursor R.X}
    (hfront : ∀ d g, s = some (d, g) → 0 < w a.1 → SafeTurn R P D d g a) :
    Admissible w (SafeTurn R P D) (mapCursor R P D s) (dirWord R.f a) := by
  apply admissible_of_turns hw
  · rw [dirWord]
    split
    · exact htr
    · exact htr.rev
  intro d g u b q he hu hz hb
  have hp : 0 < w a.1 := by
    rw [hu, wt_append, wt_cons, hz] at hs
    by_contra! hn
    rw [hn.antisymm (hw _), mul_zero] at hs
    linarith [wt_nonneg hw q]
  obtain ⟨l, hl, hP, hD⟩ := h a ha hp
  obtain ⟨rfl, rfl⟩ := first_pos_unique hw hz hP hb hD (hu.symm.trans hl)
  rcases s with _ | ⟨c, z⟩
  · simp [mapCursor] at he
  simp only [mapCursor, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact (hfront c z rfl hp).next

private theorem admissible_subst (hw : ∀ x, 0 ≤ w x) (h : LeadsWith R w L P D)
    (hc : ∀ x ∈ L, ∀ a ∈ R.f x, a.1 ∈ L) (hs : ∀ x ∈ L, wt w (R.f x) = t * w x)
    (htr : ∀ x ∈ L, InternalTurns R w P D (R.f x)) {l : List (R.X × Bool)} {s : Cursor R.X}
    (hl : ∀ a ∈ l, a.1 ∈ L) (hv : Admissible w (SafeTurn R P D) s l) :
    Admissible w (SafeTurn R P D) (mapCursor R P D s) (l.flatMap (dirWord R.f)) := by
  induction l generalizing s with
  | nil => exact trivial
  | cons a l ih =>
    have ha := hl _ List.mem_cons_self
    have he := (subst_scale (R := R) hc hs ha).2
    rw [List.flatMap_cons, admissible_append, read_substitution hw h ha he]
    exact ⟨admissible_image hw h ha he (htr _ ha) hv.1,
      ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) hv.2⟩


/- Fix the choices of first positive directions and prefixes for the whole iteration. -/
private structure TrackData (R : GraphRepresentative φ) (t : ℝ) (w : R.X → ℝ) (L : Set R.X)
    (P : R.X × Bool → List (R.X × Bool)) (D : R.X × Bool → R.X × Bool) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  closed : ∀ x ∈ L, ∀ a ∈ R.f x, a.1 ∈ L
  scale : ∀ x ∈ L, wt w (R.f x) = t * w x
  first : LeadsWith R w L P D
  turns : ∀ x ∈ L, InternalTurns R w P D (R.f x)

private def edgeIter {X : Type} (f : X → List (X × Bool)) (k : ℕ) (l : List (X × Bool)) :=
  (fun p : List (X × Bool) => p.flatMap (dirWord f))^[k] l

private theorem edgeIter_succ {X : Type} (f : X → List (X × Bool)) (k : ℕ)
    (l : List (X × Bool)) : edgeIter f (k + 1) l = (edgeIter f k l).flatMap (dirWord f) :=
  Function.iterate_succ_apply' ..

private theorem TrackData.iterate (h : TrackData R t w L P D) {l : List (R.X × Bool)}
    (hl : ∀ a ∈ l, a.1 ∈ L) (hv : Admissible w (SafeTurn R P D) none l) (k : ℕ) :
    (∀ a ∈ edgeIter R.f k l, a.1 ∈ L) ∧ wt w (edgeIter R.f k l) = t ^ k * wt w l ∧
      Admissible w (SafeTurn R P D) none (edgeIter R.f k l) := by
  induction k with
  | zero => exact ⟨hl, by simp [edgeIter], hv⟩
  | succ k ih =>
    obtain ⟨hm, hwt, ha⟩ := ih
    obtain ⟨hm', he⟩ := subst_weight (R := R) h.closed h.scale hm
    rw [edgeIter_succ]
    exact ⟨hm', by rw [he, hwt, pow_succ', mul_assoc],
      admissible_subst h.nonneg h.first h.closed h.scale h.turns hm ha⟩

private theorem TrackData.length (h : TrackData R t w L P D) {l : List (R.X × Bool)}
    (hl : ∀ a ∈ l, a.1 ∈ L) (hv : Admissible w (SafeTurn R P D) none l) (k : ℕ) :
    len w ((wordHom R.f)^[k] (FreeGroup.mk l)) = t ^ k * wt w l := by
  have he : FreeGroup.mk (edgeIter R.f k l) = (wordHom R.f)^[k] (FreeGroup.mk l) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [edgeIter_succ, wordHom_mk, ih, Function.iterate_succ_apply']
  obtain ⟨_, hwt, ha⟩ := h.iterate hl hv k
  rw [← he, admissible_length h.nonneg (fun d hd => hd 0 d rfl) ha, hwt]

end TrackLength

section RepeatedEdges

variable {X : Type} [DecidableEq X] {u : X → ℝ}

private theorem len_pow_bound (hu : ∀ i, 0 ≤ u i) (x : FreeGroup X) (n : ℕ) :
    len u (x ^ n) ≤ n * len u x := by
  induction n with
  | zero => simp [len, wt]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (len_mul_le hu _ _).trans (add_le_add_left ih _)

private theorem len_of_cyclic (hu : ∀ i, 0 ≤ u i) {x y : FreeGroup X}
    (hx : ∀ n : ℕ, len u (x ^ n) = n * len u x) (h : IsConj x y) : len u x ≤ len u y := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h.symm
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * len u c / (len u x - len u y))
  rw [div_lt_iff₀ (sub_pos.mpr hlt)] at hn
  have he : x ^ n = c * y ^ n * c⁻¹ := by
    rw [← hc, ← MulAut.conj_apply, ← map_pow, MulAut.conj_apply]
  have hi := len_mul_le hu (c * y ^ n) c⁻¹
  rw [← he, hx, len_inv] at hi
  linarith [len_mul_le hu c (y ^ n), len_pow_bound hu y n]

private theorem len_under_map {n : ℕ} (j : FreeGroup (Fin n) →* FreeGroup X)
    (hu : ∀ i, 0 ≤ u i) :
    ∃ M : ℝ, 0 < M ∧ ∀ l : List (Fin n × Bool), len u (j (FreeGroup.mk l)) ≤ M * l.length := by
  let f (s : Fin n × Bool) := len u (j (FreeGroup.mk [s]))
  obtain ⟨A, hA⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 A, lt_of_lt_of_le one_pos (le_max_left _ _), fun l => ?_⟩
  induction l with
  | nil => simp [← FreeGroup.one_eq_mk, len, wt]
  | cons a l ih =>
    rw [show FreeGroup.mk (a :: l) = FreeGroup.mk [a] * FreeGroup.mk l from rfl,
      map_mul, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
    exact (len_mul_le hu _ _).trans (add_le_add ((hA ⟨a, rfl⟩).trans (le_max_right _ _)) ih)

private theorem repeated_letter (a : X × Bool) (l : List (X × Bool)) (h : 2 ≤ l.count a) :
    ∃ p b q, l = p ++ (a :: b) ++ a :: q := by
  have hs : [a, a].Sublist l := List.replicate_sublist_iff.mpr h
  obtain ⟨u, v, rfl, ha, hb⟩ := List.cons_sublist_iff.mp hs
  obtain ⟨p, b, rfl⟩ := List.append_of_mem ha
  obtain ⟨s, q, rfl⟩ := List.append_of_mem (List.singleton_sublist.mp hb)
  exact ⟨p, b ++ s, q, by simp⟩

/- Compute a sum of real weights from multiplicities in the list. -/
private theorem weighted_count {X : Type} [Fintype X] [DecidableEq X] (l : List X) (w : X → ℝ) :
    (l.map w).sum = ∑ x, (l.count x : ℝ) * w x := by
  rw [Finset.sum_list_map_count]
  simp_rw [nsmul_eq_mul]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  simp [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hx)]

omit [DecidableEq X] in
private theorem wt_repeat [Fintype X] (hu : ∀ i, 0 ≤ u i) (l : List (X × Bool))
    (hl : (∑ a : X × Bool, u a.1) < wt u l) :
    ∃ (a : X × Bool) (p b q : List (X × Bool)), 0 < u a.1 ∧ l = p ++ (a :: b) ++ a :: q := by
  classical
  have he : wt u l = ∑ a : X × Bool, (l.count a : ℝ) * u a.1 :=
    weighted_count l fun a => u a.1
  rw [he] at hl
  obtain ⟨a, _, ha⟩ := Finset.exists_lt_of_sum_lt hl
  have hp : 0 < u a.1 := lt_of_le_of_ne (hu _) fun hz => by
    rw [← hz, mul_zero] at ha
    exact ha.false
  have hc : 2 ≤ l.count a := by
    have ht : (1 : ℝ) < l.count a := lt_of_mul_lt_mul_right (by simpa using ha) hp.le
    change 1 < l.count a
    exact_mod_cast ht
  obtain ⟨p, b, q, hh⟩ := repeated_letter a l hc
  exact ⟨a, p, b, q, hp, hh⟩

end RepeatedEdges

section Circuits

/- After reading the same positive direction twice, the cursor is in the same state. Thus
any number of copies of the segment from the first occurrence up to the second is allowed. -/
private theorem admissible_powers {X : Type} {w : X → ℝ}
    {Q : X × Bool → FreeGroup X → X × Bool → Prop} {s : Cursor X}
    {a : X × Bool} {b q : List (X × Bool)} (ha : 0 < w a.1)
    (h : Admissible w Q s ((a :: b) ++ a :: q)) (n : ℕ) :
    Admissible w Q none (List.replicate n (a :: b)).flatten := by
  obtain ⟨h₁, h₂⟩ := (admissible_append _ _ _).mp h
  let r := readPath w s (a :: b)
  have reset (u : Cursor X) : readPath w u (a :: b) = r := by
    simp [r, readPath, crossLetter, ha]
  have step (u : Cursor X) (hu : u = none ∨ u = r) : Admissible w Q u (a :: b) := by
    refine ⟨?_, ?_⟩
    · rcases hu with rfl | rfl
      · simp
      · exact h₂.1
    · simpa [crossLetter, ha] using h₁.2
  suffices ∀ u, u = none ∨ u = r → Admissible w Q u (List.replicate n (a :: b)).flatten from
    this none (.inl rfl)
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    intro u hu
    rw [List.replicate_succ, List.flatten_cons, admissible_append, reset]
    exact ⟨step u hu, ih _ (.inr rfl)⟩

variable {R : GraphRepresentative φ} {t : ℝ} {w : R.X → ℝ} {L : Set R.X}
    {P : R.X × Bool → List (R.X × Bool)} {D : R.X × Bool → R.X × Bool}

private theorem TrackData.loop (h : TrackData R t w L P D) (ht : 1 < t)
    {e : R.X} (he : e ∈ L) (hw : 0 < w e) :
    ∃ (l : List (R.X × Bool)) (v : R.V), 0 < wt w l ∧ IsEdgePath R.ι R.τ v l v ∧
      ∀ k n : ℕ, len w (((wordHom R.f)^[k] (FreeGroup.mk l)) ^ n) = n * (t ^ k * wt w l) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((∑ a : R.X × Bool, w a.1) / w e) ht
  rw [div_lt_iff₀ hw] at hm
  have hv : Admissible w (SafeTurn R P D) none [(e, true)] := ⟨by simp, trivial⟩
  obtain ⟨hl, hwt, hs⟩ := h.iterate (by simp [he]) hv m
  have hwalk : IsEdgePath R.ι R.τ (R.F^[m] (R.ι e)) (edgeIter R.f m [(e, true)])
      (R.F^[m] (R.τ e)) := by
    clear hl hwt hs hm
    induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      rw [edgeIter_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact walk_map (g := R.f) (π := R.F) R.walk ih
  rw [show wt w [(e, true)] = w e by simp [wt]] at hwt
  obtain ⟨a, p, b, q, ha, hq⟩ := wt_repeat h.nonneg _ (hm.trans_eq hwt.symm)
  rw [hq, List.append_assoc] at hwalk hs hl
  obtain ⟨v, _, hwalk⟩ := walk_split hwalk
  obtain ⟨v', h₁, h₂⟩ := walk_split hwalk
  have heq : v = v' := by rcases a with ⟨x, _ | _⟩ <;> exact h₁.1.trans h₂.1.symm
  subst v'
  refine ⟨a :: b, v, ?_, h₁, fun k n => ?_⟩
  · rw [wt_cons]; exact add_pos_of_pos_of_nonneg ha (wt_nonneg h.nonneg _)
  have hn := admissible_powers ha ((admissible_append _ _ _).mp hs).2 n
  have hc : ∀ d ∈ (List.replicate n (a :: b)).flatten, d.1 ∈ L := by
    intro d hd
    obtain ⟨l, hl', hd⟩ := List.mem_flatten.mp hd
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hl'
    exact hl _ (List.mem_append_right _ (List.mem_append_left _ hd))
  rw [← iterate_map_pow, FreeGroup.pow_mk, h.length hc hn]
  simp [wt, List.map_flatten, nsmul_eq_mul, mul_left_comm]

private theorem loop_conj {v : R.V} {p : List (R.X × Bool)} (hp : IsEdgePath R.ι R.τ v p v) :
    ∃ g, ∀ k : ℕ, IsConj ((wordHom R.f)^[k] (FreeGroup.mk p)) (R.j ((φ ^ k) g)) := by
  obtain ⟨q, hq⟩ := R.conn v
  obtain ⟨g, hg⟩ := R.surj _ (walk_append (walk_append hq hp) (walk_rev hq))
  refine ⟨g, ?_⟩
  intro k
  induction k with
  | zero =>
    rw [pow_zero, MulAut.one_apply, hg, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
      ← FreeGroup.inv_mk]
    exact isConj_iff.mpr ⟨FreeGroup.mk q, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', MulAut.mul_apply]
    apply ((wordHom R.f).map_isConj ih).trans
    exact (isConj_iff.mpr ⟨_, (R.equi _).symm⟩).symm

end Circuits

/- The cyclic reduction of an element of a free group is conjugate to it. -/
private theorem isConj_reduceCyclically {α : Type} [DecidableEq α] (x : FreeGroup α) :
    IsConj (FreeGroup.mk (FreeGroup.reduceCyclically x.toWord)) x := by
  have := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord
  refine isConj_iff.mpr ⟨FreeGroup.mk (FreeGroup.reduceCyclically.conjugator x.toWord), ?_⟩
  conv_rhs => rw [← FreeGroup.mk_toWord (x := x), ← this]
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]

end MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal

open MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal

/-- **Exponential growth from a weighted train track.** Let $φ$ be an automorphism of the free
group of finite rank $n$. Suppose a graph representative of $φ$ satisfies the weighted
train-track condition on a set of edges $L$ with factor $t > 1$, and at least one edge of
$L$ has positive weight. Then there are a group element $g$ and a real constant $C > 0$
such that, for every integer $k ≥ 0$, the cyclically reduced length of $φ^k(g)$ with respect
to the standard basis of $F_n$ is at least $C t^k$.

See also M. Bestvina and M. Handel, Train tracks and automorphisms of free groups, Ann. of Math. 135
(1992). -/
public theorem FreeGroup.exists_exponential_cyclicLength_of_trainTrack {n : ℕ}
    {φ : MulAut (FreeGroup (Fin n))} (R : GraphRepresentative φ) {t : ℝ} (ht : 1 < t)
    {w : R.X → ℝ} {L : Set R.X} (h : R.IsWeightedTrainTrack t w L)
    {e : R.X} (he : e ∈ L) (hw : 0 < w e) :
    ∃ g, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      C * t ^ k ≤ ((FreeGroup.reduceCyclically ((φ ^ k) g).toWord).length : ℝ) := by
  obtain ⟨hw₀, hc, hs, P, D, hp, htr⟩ := h
  have hT : TrackData R t w L P D := ⟨hw₀, hc, hs, hp, htr⟩
  obtain ⟨l, v, hpos, hwalk, hlen⟩ := hT.loop ht he hw
  obtain ⟨g, hg⟩ := loop_conj (R := R) hwalk
  obtain ⟨M, hM, hbound⟩ := len_under_map R.j hw₀
  refine ⟨g, wt w l / M, div_pos hpos hM, fun k => ?_⟩
  have hconj := (hg k).trans (R.j.map_isConj (isConj_reduceCyclically ((φ ^ k) g))).symm
  have h₁ := hlen k 1
  rw [pow_one, Nat.cast_one, one_mul] at h₁
  have hl := (len_of_cyclic hw₀ (fun m => by rw [hlen, h₁]) hconj).trans (hbound _)
  rw [h₁] at hl
  rw [div_mul_eq_mul_div, div_le_iff₀ hM, mul_comm, mul_comm _ M]
  exact hl
