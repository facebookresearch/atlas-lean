/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GeneralizedInstantInsanityDefs
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.GroupTheory.Perm.List
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to generalized instant insanity

The theorem `satDec_polyManyOneRed_generalizedInstantInsanity` composes the SAT reduction to
3-coloring with a polynomial-time construction of a cube puzzle. Exact-one constraints enforce
a color choice at each vertex and distinct colors across each edge. A cycle links the occurrences
of each variable. Each pair of identical cubes shares a private color, and Hall's theorem
orients the selected edges so that each ordinary color appears once on each side.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedInstantInsanity

open Finset

private def Balanced {α β : Type} [Fintype α] [DecidableEq β] (endpt : α → β) : Prop :=
  ∀ c, (univ.filter (fun p => endpt p = c)).card = 2

private theorem balanced_iff {α β : Type} [Fintype α] [DecidableEq β] {f : α → β} :
    Balanced f ↔ ∀ c, ∃ x y, x ≠ y ∧ ∀ z, f z = c ↔ z = x ∨ z = y := by
  classical
  unfold Balanced
  apply forall_congr'
  intro c
  rw [Finset.card_eq_two]
  simp only [Finset.ext_iff, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]

private theorem oriented {n : ℕ} (endpt : Fin n × Bool → Fin n)
    (h : Balanced endpt) :
    ∃ s : Fin n → Bool, Function.Bijective (fun i => endpt (i, s i)) ∧
      Function.Bijective (fun i => endpt (i, !s i)) := by
  classical
  let neighbors (i : Fin n) : Finset (Fin n) := {endpt (i, false), endpt (i, true)}
  have hall (A : Finset (Fin n)) : A.card ≤ (A.biUnion neighbors).card := by
    let B := A.biUnion neighbors
    let P := A ×ˢ (univ : Finset Bool)
    have hmaps (p : Fin n × Bool) (hp : p ∈ P) : endpt p ∈ B := by
      have hi := (mem_product.mp hp).1
      apply mem_biUnion.mpr
      refine ⟨p.1, hi, ?_⟩
      rcases p with ⟨i, b⟩
      cases b <;> simp [neighbors]
    have le : ∑ c ∈ B, (P.filter (fun p => endpt p = c)).card ≤ ∑ _c ∈ B, 2 := by
      apply sum_le_sum
      intro c _
      rw [← h c]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    rw [← card_eq_sum_card_fiberwise hmaps, card_product] at le
    simp at le
    omega
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective neighbors).mp hall
  have hb : Function.Bijective f := ⟨hf, Finite.surjective_of_injective hf⟩
  let s (i : Fin n) : Bool := decide (endpt (i, false) ≠ f i)
  have hs (i : Fin n) : endpt (i, s i) = f i := by
    have hm := hmem i
    simp only [neighbors, mem_insert, mem_singleton] at hm
    by_cases hi : endpt (i, false) = f i
    · simp [s, hi]
    · simpa [s, hi] using (hm.resolve_left (Ne.symm hi)).symm
  refine ⟨s, ?_, ?_⟩
  · convert hb using 1
    exact funext hs
  · apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, rfl⟩
    intro i j hij
    obtain ⟨k, hk⟩ := hb.2 (endpt (i, !s i))
    obtain ⟨x, y, hxy, hxy'⟩ := balanced_iff.mp h _
    have hi := (hxy' (i, !s i)).mp rfl
    have hj := (hxy' (j, !s j)).mp hij.symm
    have hk' := (hxy' (k, s k)).mp ((hs k).trans hk)
    have ne (a : Fin n) : (a, !s a) ≠ (k, s k) := by
      intro he
      have ha := congrArg Prod.fst he
      change a = k at ha
      subst a
      have he' := congrArg Prod.snd he
      change (!s k) = s k at he'
      cases s k <;> simp_all
    have he : (i, !s i) = (j, !s j) := by
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> rcases hk' with hk' | hk' <;>
        grind [ne i, ne j]
    exact congrArg Prod.fst he

private def doubleColor {n : ℕ} (i : Fin n ⊕ Fin n) : Fin (n + n) :=
  finSumFinEquiv i

private def edgeCube {n : ℕ} (edge : Fin n → Bool → Fin n × Fin n) (i : Fin n) : Cube :=
  let number (j : Fin n) := (doubleColor (.inl j)).val
  let pin := (doubleColor (.inr i)).val
  let axis (b : Bool) := (number (edge i b).1, number (edge i b).2)
  (axis false, axis true, (pin, pin))

private def pairedCubes {n : ℕ} (edge : Fin n → Bool → Fin n × Fin n) :
    GeneralizedInstantInsanityInstance :=
  (n + n, List.ofFn fun i : Fin (n + n) =>
    edgeCube edge (Sum.elim id id (finSumFinEquiv.symm i)))

private theorem pairedCubes_wellFormed {n : ℕ} (edge : Fin n → Bool → Fin n × Fin n) :
    WellFormed (pairedCubes edge) := by
  refine ⟨by simp [pairedCubes], ?_⟩
  intro c hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  exact ⟨Fin.isLt _, Fin.isLt _, Fin.isLt _, Fin.isLt _, Fin.isLt _, Fin.isLt _⟩

private def cubeIndex {n : ℕ} (edge : Fin n → Bool → Fin n × Fin n) :
    Fin n ⊕ Fin n ≃ Fin (pairedCubes edge).2.length :=
  finSumFinEquiv.trans (finCongr (by simp [pairedCubes]))

private theorem cubeIndex_get {n : ℕ} (edge : Fin n → Bool → Fin n × Fin n)
    (i : Fin n ⊕ Fin n) :
    (pairedCubes edge).2.get (cubeIndex edge i) = edgeCube edge (Sum.elim id id i) := by
  let f (j : Fin (n + n)) := edgeCube edge (Sum.elim id id (finSumFinEquiv.symm j))
  let j : Fin (List.ofFn f).length := ⟨(finSumFinEquiv i).val, by simp⟩
  change (List.ofFn f).get j = _
  rw [List.get_ofFn]
  have hj : Fin.cast List.length_ofFn j = finSumFinEquiv i := Fin.ext rfl
  rw [hj]
  simp [f]

private def axisChoice (b : Bool) : Fin 3 := if b then 1 else 0

private def chooseEnd {n : ℕ} (edge : Fin n → Bool → Fin n × Fin n) (pick : Fin n → Bool)
    (p : Fin n × Bool) : Fin n :=
  if p.2 then (edge p.1 (pick p.1)).2 else (edge p.1 (pick p.1)).1

private theorem face_axisChoice {n : ℕ} (edge : Fin n → Bool → Fin n × Fin n)
    (i : Fin n) (b s : Bool) :
    faceColor (edgeCube edge i) (axisChoice b) s =
      (doubleColor (.inl (chooseEnd edge (fun _ => b) (i, s)))).val := by
  cases b <;> cases s <;> rfl

private theorem face_pin {n : ℕ} (edge : Fin n → Bool → Fin n × Fin n)
    (i : Fin n) (s : Bool) :
    faceColor (edgeCube edge i) 2 s = (doubleColor (.inr i)).val := by
  cases s <;> rfl

private theorem axis_ne_pin (b : Bool) : axisChoice b ≠ 2 := by
  cases b <;> decide

private theorem exactlyOnce_iff {n m : ℕ} (e : Fin n ⊕ Fin n ≃ Fin m)
    (f : Fin n ⊕ Fin n → Fin n ⊕ Fin n) (side : Fin m → ℕ)
    (hs : ∀ i, side (e i) = (doubleColor (f i)).val) :
    ExactlyOnce (n + n) side ↔ Function.Bijective f := by
  have eq (i c : Fin n ⊕ Fin n) : side (e i) = (doubleColor c).val ↔ f i = c := by
    rw [hs, Fin.val_inj]
    exact (finSumFinEquiv (m := n) (n := n)).injective.eq_iff
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro u v huv
      obtain ⟨_, _, hu⟩ := h (doubleColor (f v)).val (Fin.isLt _)
      exact e.injective ((hu _ ((eq u _).mpr huv)).trans (hu _ ((eq v _).mpr rfl)).symm)
    · intro c
      obtain ⟨q, hq, -⟩ := h (doubleColor c).val (Fin.isLt _)
      exact ⟨e.symm q, (eq _ _).mp (by simpa using hq)⟩
  · intro h c hc
    let col := (finSumFinEquiv (m := n) (n := n)).symm ⟨c, hc⟩
    have hcol : (doubleColor col).val = c := by simp [doubleColor, col]
    obtain ⟨i, hi⟩ := h.surjective col
    refine ⟨e i, hcol ▸ (eq _ _).mpr hi, ?_⟩
    intro q hq
    obtain ⟨j, rfl⟩ := e.surjective q
    rw [← hcol] at hq
    exact congrArg e (h.injective (((eq _ _).mp hq).trans hi.symm))

private theorem pairedCubes_of_balanced {n : ℕ} (edge : Fin n → Bool → Fin n × Fin n)
    (pick : Fin n → Bool) (h : Balanced (chooseEnd edge pick)) :
    GeneralizedInstantInsanityFeasible (pairedCubes edge) := by
  obtain ⟨s, hf, hb⟩ := oriented _ h
  let e := cubeIndex edge
  let axis : Fin n ⊕ Fin n → Fin 3 := Sum.elim (fun i => axisChoice (pick i)) (fun _ => 2)
  let other : Fin n ⊕ Fin n → Fin 3 := Sum.elim (fun _ => 2) (fun i => axisChoice (pick i))
  let sign : Fin n ⊕ Fin n → Bool := Sum.elim s s
  have faces (back : Bool) :
      ExactlyOnce (n + n) (fun q => faceColor ((pairedCubes edge).2.get q)
        (axis (e.symm q)) (if back then !sign (e.symm q) else sign (e.symm q))) := by
    let es (i : Fin n) := chooseEnd edge pick (i, if back then !s i else s i)
    have he : Function.Bijective es := by cases back <;> assumption
    apply (exactlyOnce_iff e (Sum.map es id) _ ?_).mpr
      (Equiv.sumCongr (Equiv.ofBijective es he) (Equiv.refl _)).bijective
    intro i
    simp only [e, Equiv.symm_apply_apply, cubeIndex_get]
    cases i with
    | inl i => exact face_axisChoice edge i _ _
    | inr i => exact face_pin edge i _
  have faces' (back : Bool) :
      ExactlyOnce (n + n) (fun q => faceColor ((pairedCubes edge).2.get q)
        (other (e.symm q)) (if back then !sign (e.symm q) else sign (e.symm q))) := by
    let es (i : Fin n) := chooseEnd edge pick (i, if back then !s i else s i)
    have he : Function.Bijective es := by cases back <;> assumption
    apply (exactlyOnce_iff e (Sum.map es id ∘ Sum.swap) _ ?_).mpr
      ((Equiv.sumCongr (Equiv.ofBijective es he) (Equiv.refl _)).bijective.comp
        (Equiv.sumComm _ _).bijective)
    intro i
    simp only [e, Equiv.symm_apply_apply, cubeIndex_get]
    cases i with
    | inl i => exact face_pin edge i _
    | inr i => exact face_axisChoice edge i _ _
  refine ⟨axis ∘ e.symm, other ∘ e.symm, sign ∘ e.symm, sign ∘ e.symm, ?_,
    faces false, faces true, faces' false, faces' true⟩
  intro q
  cases hq : e.symm q with
  | inl i => simpa [axis, other, hq] using axis_ne_pin (pick i)
  | inr i => simpa [axis, other, hq] using (axis_ne_pin (pick i)).symm

private def coloredEnd {n : ℕ} (edge : Fin n → Bool → Fin n × Fin n)
    (i : Fin n) (a : Fin 3) (b : Bool) : Fin n ⊕ Fin n :=
  if a = 2 then .inr i else .inl (chooseEnd edge (fun _ => decide (a = 1)) (i, b))

private theorem face_coloredEnd {n : ℕ} (edge : Fin n → Bool → Fin n × Fin n)
    (i : Fin n) (a : Fin 3) (b : Bool) :
    faceColor (edgeCube edge i) a b = (doubleColor (coloredEnd edge i a b)).val := by
  fin_cases a <;> cases b <;> rfl

private theorem balanced_of_pairedCubes {n : ℕ} (edge : Fin n → Bool → Fin n × Fin n)
    (h : GeneralizedInstantInsanityFeasible (pairedCubes edge)) :
    ∃ pick : Fin n → Bool, Balanced (chooseEnd edge pick) := by
  classical
  obtain ⟨fb, _, sf, _, _, front, back, _, _⟩ := h
  let e := cubeIndex edge
  let owner : Fin n ⊕ Fin n → Fin n := Sum.elim id id
  let F (sign : Fin (pairedCubes edge).2.length → Bool) (q : Fin n ⊕ Fin n) :=
    coloredEnd edge (owner q) (fb (e q)) (sign (e q))
  have bij (sign : Fin (pairedCubes edge).2.length → Bool)
      (hf : ExactlyOnce (n + n) (fun q => faceColor ((pairedCubes edge).2.get q)
        (fb q) (sign q))) : Function.Bijective (F sign) := by
    apply (exactlyOnce_iff e (F sign) _ ?_).mp hf
    intro i
    rw [cubeIndex_get]
    exact face_coloredEnd edge ..
  have hf := bij sf front
  have hb := bij (fun q => !sf q) back
  have pin (q : Fin n ⊕ Fin n) (j : Fin n) :
      F sf q = .inr j ↔ fb (e q) = 2 ∧ owner q = j := by
    by_cases ha : fb (e q) = 2 <;> simp [F, coloredEnd, ha]
  have split (i : Fin n) : (fb (e (.inl i)) = 2) ↔ fb (e (.inr i)) ≠ 2 := by
    constructor
    · intro hl hr
      have hl' := (pin (.inl i) i).mpr ⟨hl, rfl⟩
      have hr' := (pin (.inr i) i).mpr ⟨hr, rfl⟩
      cases hf.injective (hl'.trans hr'.symm)
    · intro hr
      obtain ⟨q, hq⟩ := hf.surjective (.inr i)
      obtain ⟨ha, hi⟩ := (pin q i).mp hq
      cases q with
      | inl j => exact hi ▸ ha
      | inr j => exact (hr (hi ▸ ha)).elim
  let row (i : Fin n) := if fb (e (.inl i)) = 2 then Sum.inr i else Sum.inl i
  have ho (i : Fin n) : owner (row i) = i := by
    by_cases ha : fb (e (.inl i)) = 2 <;> simp [row, owner, ha]
  have ha (i : Fin n) : fb (e (row i)) ≠ 2 := by
    by_cases h : fb (e (.inl i)) = 2
    · simpa [row, h] using (split i).mp h
    · simp [row, h]
  have only (q : Fin n ⊕ Fin n) (hq : fb (e q) ≠ 2) : row (owner q) = q := by
    cases q with
    | inl i => simp [owner, row, hq]
    | inr i => simp [owner, row, (split i).mpr hq]
  let pick (i : Fin n) := decide (fb (e (row i)) = 1)
  let s (i : Fin n) := sf (e (row i))
  have frow (flip : Bool) (i : Fin n) :
      F (fun q => if flip then !sf q else sf q) (row i) =
        .inl (chooseEnd edge pick (i, if flip then !s i else s i)) := by
    simp [F, coloredEnd, ho i, ha i, pick, s, chooseEnd]
  have rowBij (flip : Bool) :
      Function.Bijective (fun i => chooseEnd edge pick (i, if flip then !s i else s i)) := by
    have hbij : Function.Bijective (F (fun q => if flip then !sf q else sf q)) := by
      cases flip <;> assumption
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hrow : row i = row j :=
        hbij.injective (by simpa only [frow] using congrArg Sum.inl hij)
      simpa only [ho] using congrArg owner hrow
    · intro c
      obtain ⟨q, hq⟩ := hbij.surjective (.inl c)
      have hq' : fb (e q) ≠ 2 := by
        intro he
        simp [F, coloredEnd, he] at hq
      rw [← only q hq', frow, Sum.inl.injEq] at hq
      exact ⟨owner q, hq⟩
  refine ⟨pick, balanced_iff.mpr (fun c => ?_)⟩
  obtain ⟨i, hi⟩ := (rowBij false).surjective c
  obtain ⟨j, hj⟩ := (rowBij true).surjective c
  change chooseEnd edge pick (i, s i) = c at hi
  change chooseEnd edge pick (j, !s j) = c at hj
  refine ⟨(i, s i), (j, !s j), ?_, ?_⟩
  · intro he
    have hij := congrArg Prod.fst he
    change i = j at hij
    subst j
    have hsign := congrArg Prod.snd he
    change s i = !s i at hsign
    have ne : ∀ b : Bool, b ≠ !b := by decide
    exact ne _ hsign
  · rintro ⟨k, b⟩
    constructor
    · intro hk
      by_cases he : b = s k
      · subst b
        exact .inl (by rw [(rowBij false).injective (hk.trans hi.symm)])
      · have hn : b = !s k := by cases b <;> simpa using he
        subst b
        exact .inr (by rw [(rowBij true).injective (hk.trans hj.symm)])
    · rintro (he | he) <;> rw [he] <;> assumption

/-! ### Exact-one constraints -/

private abbrev Occ (m : ℕ) := Fin m × Fin 3
private abbrev RowEdge (m : ℕ) := Occ m ⊕ (Fin m × Fin 2)
private abbrev RowColor (m : ℕ) := Occ m ⊕ (Fin m × Fin 2)

-- The right summand supplies two fixed edges in each row. They cover each occurrence color
-- once and also supply the second incidence of the row's true color.
private def rowEdges {m : ℕ} (next : Equiv.Perm (Occ m)) :
    RowEdge m → Bool → RowColor m × RowColor m
  | .inl p, b => (.inl (if b then next p else p), .inr (p.1, if b then 0 else 1))
  | .inr (j, k), _ =>
    if k = 0 then (.inl (j, 0), .inl (j, 1)) else (.inl (j, 2), .inr (j, 0))

private def rowEndpoint {m : ℕ} (next : Equiv.Perm (Occ m)) (u : Occ m → Bool)
    (p : RowEdge m × Bool) : RowColor m :=
  let e := rowEdges next p.1 ((Sum.elim u (fun _ => false)) p.1)
  if p.2 then e.2 else e.1

private def anchor {m : ℕ} (p : Occ m) : RowEdge m × Bool :=
  ![(Sum.inr (p.1, 0), false), (Sum.inr (p.1, 0), true), (Sum.inr (p.1, 1), false)] p.2

private theorem occEndpoints {m : ℕ} (next : Equiv.Perm (Occ m)) (u : Occ m → Bool)
    (v : Occ m) (p : RowEdge m × Bool) :
    rowEndpoint next u p = .inl v ↔ p = anchor v ∨
      (p = (.inl v, false) ∧ u v = false) ∨
      (p = (.inl (next.symm v), false) ∧ u (next.symm v) = true) := by
  rcases p with ⟨p, b⟩
  rcases p with p | ⟨j, k⟩
  · have ha : (Sum.inl p, b) ≠ anchor v := by obtain ⟨i, v⟩ := v; fin_cases v <;> simp [anchor]
    cases h : u p <;> cases b <;>
      simp [rowEndpoint, rowEdges, h, ha, ← next.eq_symm_apply] <;> grind
  · obtain ⟨i, v⟩ := v
    fin_cases k <;> fin_cases v <;> cases b <;> simp [rowEndpoint, rowEdges, anchor]

private theorem clauseEndpoints {m : ℕ} (next : Equiv.Perm (Occ m)) (u : Occ m → Bool)
    (j : Fin m) (k : Fin 2) (p : RowEdge m × Bool) :
    rowEndpoint next u p = .inr (j, k) ↔
      (k = 0 ∧ p = (.inr (j, 1), true)) ∨
      ∃ t : Fin 3, p = (.inl (j, t), true) ∧ u (j, t) = decide (k = 0) := by
  rcases p with ⟨p, b⟩
  rcases p with ⟨i, t⟩ | ⟨i, l⟩
  · fin_cases k <;> cases h : u (i, t) <;> cases b <;>
      simp [rowEndpoint, rowEdges, h] <;> grind
  · fin_cases k <;> fin_cases l <;> cases b <;> simp [rowEndpoint, rowEdges]

private theorem two_with_fixed {α : Type} {P : α → Prop} (a : α) (ha : P a) :
    (∃ x y, x ≠ y ∧ ∀ z, P z ↔ z = x ∨ z = y) ↔ ∃! z, P z ∧ z ≠ a := by
  classical
  constructor
  · rintro ⟨x, y, hxy, h⟩
    rcases (h a).mp ha with rfl | rfl
    · exact ⟨y, ⟨(h y).mpr (.inr rfl), hxy.symm⟩, fun z hz =>
        ((h z).mp hz.1).resolve_left hz.2⟩
    · exact ⟨x, ⟨(h x).mpr (.inl rfl), hxy⟩, fun z hz =>
        ((h z).mp hz.1).resolve_right hz.2⟩
  · rintro ⟨x, hx, hu⟩
    exact ⟨x, a, hx.2, fun z => ⟨fun hz => if he : z = a then .inr he
      else .inl (hu z ⟨hz, he⟩), fun he => he.elim (· ▸ hx.1) (· ▸ ha)⟩⟩

private theorem two_of_three (u : Fin 3 → Bool) :
    (∃! t, u t = true) ↔
      ∃ x y, x ≠ y ∧ ∀ z, u z = false ↔ z = x ∨ z = y := by
  have eq : u = ![u 0, u 1, u 2] := by funext i; fin_cases i <;> rfl
  rw [eq]
  generalize u 0 = a, u 1 = b, u 2 = c
  simp only [ExistsUnique]
  revert a b c
  decide

private theorem rowBalanced {m : ℕ} (next : Equiv.Perm (Occ m)) (u : Occ m → Bool) :
    Balanced (rowEndpoint next u) ↔
      (∀ p, u (next p) = u p) ∧ ∀ j : Fin m, ∃! t : Fin 3, u (j, t) = true := by
  classical
  have occ (v : Occ m) :
      (∃ x y, x ≠ y ∧ ∀ z, rowEndpoint next u z = .inl v ↔ z = x ∨ z = y) ↔
        u v = u (next.symm v) := by
    rw [two_with_fixed (anchor v) ((occEndpoints next u v _).mpr (.inl rfl))]
    let x : RowEdge m × Bool := (.inl v, false)
    let y : RowEdge m × Bool := (.inl (next.symm v), false)
    have hx : x ≠ anchor v := by obtain ⟨i, v⟩ := v; fin_cases v <;> simp [x, anchor]
    have hy : y ≠ anchor v := by obtain ⟨i, v⟩ := v; fin_cases v <;> simp [y, anchor]
    have iff (z : RowEdge m × Bool) :
        (rowEndpoint next u z = .inl v ∧ z ≠ anchor v) ↔
          (z = x ∧ u v = false) ∨ (z = y ∧ u (next.symm v) = true) := by
      rw [occEndpoints]
      exact ⟨fun h => h.1.resolve_left h.2, fun h =>
        ⟨.inr h, h.elim (fun hz => hz.1 ▸ hx) (fun hz => hz.1 ▸ hy)⟩⟩
    simp only [iff]
    cases ha : u v <;> cases hb : u (next.symm v)
    · simp
    · simp only [and_true, Bool.false_eq_true, iff_false]
      have hne : x ≠ y := by
        intro h
        have he : v = next.symm v := Sum.inl.inj (congrArg Prod.fst h)
        exact Bool.false_ne_true (ha.symm.trans ((congrArg u he).trans hb))
      exact fun ⟨z, _, hz⟩ => hne ((hz x (.inl rfl)).trans (hz y (.inr rfl)).symm)
    · simp
    · simp
  let emb (j : Fin m) (t : Fin 3) : RowEdge m × Bool := (.inl (j, t), true)
  have inj (j : Fin m) : Function.Injective (emb j) := by simp [Function.Injective, emb]
  have target (j : Fin m) :
      (∃ x y, x ≠ y ∧ ∀ z, rowEndpoint next u z = .inr (j, 0) ↔ z = x ∨ z = y) ↔
        ∃! t : Fin 3, u (j, t) = true := by
    let a : RowEdge m × Bool := (.inr (j, 1), true)
    rw [two_with_fixed a ((clauseEndpoints next u j 0 a).mpr (.inl ⟨rfl, rfl⟩))]
    have iff (z : RowEdge m × Bool) :
        (rowEndpoint next u z = .inr (j, 0) ∧ z ≠ a) ↔
          ∃ t, z = emb j t ∧ u (j, t) = true := by
      simp only [clauseEndpoints, decide_true, true_and, emb, a]
      constructor
      · exact fun ⟨h, hn⟩ => h.resolve_left hn
      · rintro ⟨t, rfl, ht⟩
        exact ⟨.inr ⟨t, rfl, ht⟩, by simp⟩
    simp only [iff]
    constructor
    · rintro ⟨z, ⟨t, rfl, ht⟩, hz⟩
      exact ⟨t, ht, fun v hv => inj j (hz _ ⟨v, rfl, hv⟩)⟩
    · rintro ⟨t, ht, hu⟩
      exact ⟨emb j t, ⟨t, rfl, ht⟩, fun z ⟨v, hz, hv⟩ =>
        hz.trans (congrArg (emb j) (hu v hv))⟩
  rw [balanced_iff]
  constructor
  · intro h
    exact ⟨fun p => by simpa using (occ (next p)).mp (h (.inl (next p))),
      fun j => (target j).mp (h (.inr (j, 0)))⟩
  · rintro ⟨hc, ht⟩ (p | ⟨j, k⟩)
    · exact (occ p).mpr (by simpa using hc (next.symm p))
    · fin_cases k
      · exact (target j).mpr (ht j)
      · obtain ⟨x, y, hxy, hu⟩ := (two_of_three (fun t => u (j, t))).mp (ht j)
        refine ⟨emb j x, emb j y, fun e => hxy (inj j e), fun z => ?_⟩
        rw [clauseEndpoints]
        change ((1 : Fin 2) = 0 ∧ z = _) ∨
            (∃ t, z = emb j t ∧ u (j, t) = decide ((1 : Fin 2) = 0)) ↔ _
        simp only [show (1 : Fin 2) ≠ 0 by decide, decide_false, false_and, false_or, hu]
        constructor
        · rintro ⟨v, hz, hv | hv⟩
          · exact .inl (hv ▸ hz)
          · exact .inr (hv ▸ hz)
        · rintro (rfl | rfl)
          · exact ⟨x, rfl, .inl rfl⟩
          · exact ⟨y, rfl, .inr rfl⟩

private def numbering (m : ℕ) : RowEdge m ≃ Fin (m * 3 + m * 2) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

private theorem balanced_reindex {α β γ δ : Type} [Fintype α] [Fintype β]
    [DecidableEq γ] [DecidableEq δ] (e : α ≃ β) (f : γ ≃ δ) (p : α → γ) :
    Balanced (fun b => f (p (e.symm b))) ↔ Balanced p := by
  rw [balanced_iff, balanced_iff]
  constructor
  · intro h c
    obtain ⟨x, y, hne, hxy⟩ := h (f c)
    refine ⟨e.symm x, e.symm y, fun he => hne (e.symm.injective he), fun z => ?_⟩
    simpa only [e.symm_apply_apply, f.injective.eq_iff, ← e.eq_symm_apply]
      using hxy (e z)
  · intro h d
    obtain ⟨x, y, hne, hxy⟩ := h (f.symm d)
    refine ⟨e x, e y, fun he => hne (e.injective he), fun z => ?_⟩
    simpa only [← e.symm_apply_eq, ← f.eq_symm_apply] using hxy (e.symm z)

private def rowCubes {m : ℕ} (next : Equiv.Perm (Occ m)) : GeneralizedInstantInsanityInstance :=
  let e := numbering m
  pairedCubes fun i b => Prod.map e e (rowEdges next (e.symm i) b)

private theorem rowCubes_wellFormed {m : ℕ} (next : Equiv.Perm (Occ m)) :
    WellFormed (rowCubes next) :=
  pairedCubes_wellFormed _

private theorem rowCubes_iff {m : ℕ} (next : Equiv.Perm (Occ m)) :
    GeneralizedInstantInsanityFeasible (rowCubes next) ↔
      ∃ u : Occ m → Bool, (∀ p, u (next p) = u p) ∧ ∀ j, ∃! t, u (j, t) = true := by
  let e := numbering m
  let edges := fun i b => Prod.map e e (rowEdges next (e.symm i) b)
  let E := Equiv.prodCongr e (Equiv.refl Bool)
  change GeneralizedInstantInsanityFeasible (pairedCubes edges) ↔ _
  constructor
  · intro h
    obtain ⟨pick, hp⟩ := balanced_of_pairedCubes edges h
    let u (p : Occ m) := pick (e (.inl p))
    refine ⟨u, rowBalanced next u |>.mp ((balanced_reindex E e _).mp ?_)⟩
    have eq (i : Fin (m * 3 + m * 2) × Bool) :
        e (rowEndpoint next u (E.symm i)) = chooseEnd edges pick i := by
      rcases i with ⟨i, b⟩
      have hi := e.apply_symm_apply i
      cases he : e.symm i <;> cases b <;>
        simp_all [E, rowEndpoint, chooseEnd, edges, rowEdges, u]
    simpa only [eq] using hp
  · rintro ⟨u, hu⟩
    let pick (i : Fin (m * 3 + m * 2)) :=
      Sum.elim u (fun _ => false) (e.symm i)
    apply pairedCubes_of_balanced edges pick
    have eq (i : Fin (m * 3 + m * 2) × Bool) :
        e (rowEndpoint next u (E.symm i)) = chooseEnd edges pick i := by
      rcases i with ⟨i, b⟩
      cases b <;> rfl
    simpa only [eq] using (balanced_reindex E e _).mpr ((rowBalanced next u).mpr hu)

private def occurrences {m : ℕ} (key : Occ m → ℕ) (k : ℕ) : List (Occ m) :=
  ((List.finRange (m * 3)).map finProdFinEquiv.symm).filter (fun i => decide (key i = k))

private theorem mem_occurrences {m : ℕ} (key : Occ m → ℕ) (k : ℕ) (p : Occ m) :
    p ∈ occurrences key k ↔ key p = k := by
  rw [occurrences, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨List.mem_map.mpr ⟨finProdFinEquiv p, by simp,
    finProdFinEquiv.symm_apply_apply p⟩, h⟩⟩

private theorem occurrences_nodup {m : ℕ} (key : Occ m → ℕ) (k : ℕ) :
    (occurrences key k).Nodup :=
  ((List.nodup_finRange _).map finProdFinEquiv.symm.injective).filter _

private def rotateOccurrence {m : ℕ} (key : Occ m → ℕ) (p : Occ m) : Occ m :=
  (occurrences key (key p)).formPerm p

private theorem rotateOccurrence_key {m : ℕ} (key : Occ m → ℕ) (p : Occ m) :
    key (rotateOccurrence key p) = key p :=
  (mem_occurrences ..).mp
    (List.formPerm_apply_mem_of_mem ((mem_occurrences ..).mpr rfl))

private noncomputable def variableCycle {m : ℕ} (key : Occ m → ℕ) : Equiv.Perm (Occ m) :=
  Equiv.ofBijective (rotateOccurrence key) <| by
    have h : Function.Injective (rotateOccurrence key) := by
      intro p q hpq
      have hk := rotateOccurrence_key key p
      rw [hpq, rotateOccurrence_key key q] at hk
      unfold rotateOccurrence at hpq
      rw [hk] at hpq
      exact (List.formPerm _).injective hpq
    exact ⟨h, Finite.surjective_of_injective h⟩

private theorem constant_on_occurrences {m : ℕ} (key : Occ m → ℕ) (u : Occ m → Bool)
    (hu : ∀ p, u (variableCycle key p) = u p) (p q : Occ m) (hpq : key p = key q) :
    u p = u q := by
  let l := occurrences key (key p)
  have hp : p ∈ l := (mem_occurrences ..).mpr rfl
  have hq : q ∈ l := (mem_occurrences ..).mpr hpq.symm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  have hlen : 0 < l.length := i.zero_le.trans_lt hi
  have hfix (j : ℕ) : u ((l.formPerm ^ j) l[0]) = u l[0] := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
      have hk : key ((l.formPerm ^ j) l[0]) = key p := by
        rw [List.formPerm_pow_apply_getElem _ (occurrences_nodup ..)]
        exact (mem_occurrences ..).mp (List.getElem_mem ..)
      have hc := hu ((l.formPerm ^ j) l[0])
      change u (rotateOccurrence key ((l.formPerm ^ j) l[0])) = _ at hc
      simpa only [rotateOccurrence, hk] using hc
  obtain ⟨j, hj, hp'⟩ := List.getElem_of_mem hp
  have H (j : ℕ) (hj : j < l.length) : u l[j] = u l[0] := by
    have HJ := hfix j
    have hd : l.Nodup := occurrences_nodup key (key p)
    rw [List.formPerm_pow_apply_getElem l hd j 0 hlen] at HJ
    simpa only [zero_add, Nat.mod_eq_of_lt hj] using HJ
  rw [← hp', H _ hj, H _ hi]

private theorem cycleCubes_iff {m : ℕ} (key : Occ m → ℕ) :
    GeneralizedInstantInsanityFeasible (rowCubes (variableCycle key)) ↔
      ∃ a : ℕ → Bool, ∀ j : Fin m, ∃! t : Fin 3, a (key (j, t)) = true := by
  classical
  rw [rowCubes_iff]
  constructor
  · rintro ⟨u, h, hu⟩
    let a (k : ℕ) := if hk : ∃ p, key p = k then u hk.choose else false
    have ha (p : Occ m) : a (key p) = u p := by
      have hk : ∃ q, key q = key p := ⟨p, rfl⟩
      simpa only [a, dite_eq_left hk] using
        constant_on_occurrences key u h hk.choose p hk.choose_spec
    exact ⟨a, fun j => by simpa only [ha] using hu j⟩
  · rintro ⟨a, ha⟩
    exact ⟨a ∘ key, fun p => congrArg a (rotateOccurrence_key key p), ha⟩

/-! ### Bounded output loops -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polyLengthLe polySize)

private theorem polySelf : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode

private def discardStep (s : Bits) : Bits :=
  let counter := afterFrame s
  let payload := firstFrame s
  delimit (if counter.isEmpty then payload else payload.tail) ++ counter.tail

private theorem discardStep_iter (a b : Bits) (k : ℕ) (hk : b.length ≤ k) :
    firstFrame (discardStep^[k] (delimit a ++ b)) = a.drop b.length := by
  induction b generalizing a k with
  | nil =>
    have hf : discardStep (delimit a ++ []) = delimit a ++ [] := by
      simp only [discardStep, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil,
        ite_true, List.tail_nil]
    rw [Function.iterate_fixed hf, firstFrame_delimit, List.length_nil, List.drop_zero]
  | cons c b ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply]
      simp only [discardStep, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_cons]
      rw [ih _ _ (by simpa using hk), List.drop_tail]

private theorem polyDropLength {src cnt : Bits → Bits}
    (hs : IsPolyTime src) (hc : IsPolyTime cnt) :
    IsPolyTime (fun s => (src s).drop (cnt s).length) := by
  have hp : IsPolyTime discardStep :=
    polyPack (polyIte (polyAfterFrame.comp polyIsEmpty) polyFirstFrame
      (polyFirstFrame.comp polyTail)) (polyAfterFrame.comp polyTail)
  have hi := hp.iterate 3 fun s => by
    have h := length_frames s
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [discardStep, List.length_append, length_delimit, List.length_tail]
    split
    · omega
    · rw [List.length_tail]
      omega
  convert ((polyPack hs hc).comp hi).comp polyFirstFrame using 2 with s
  exact (discardStep_iter _ _ _ (by simp [length_bitEncode_bits, length_delimit]; omega)).symm

private def buffer (todo space out ctx : Bits) : Bits :=
  delimit todo ++ (delimit space ++ (delimit out ++ ctx))

private def bufferNext (write : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let t := afterFrame s
  let u := afterFrame t
  let todo := firstFrame s
  let space := firstFrame t
  let out := firstFrame u
  let ctx := afterFrame u
  let data := write ctx todo.tail.length
  if todo.isEmpty || !(decide (data.length ≤ space.length)) then s
  else buffer todo.tail (space.drop data.length) (data ++ out) ctx

private theorem bufferNext_bound (write : Bits → ℕ → Bits) (s : Bits) :
    (bufferNext write s).length ≤ s.length + 3 := by
  have h₀ := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  dsimp only [bufferNext]
  split
  · omega
  · rename_i h
    have hfit : (write (afterFrame (afterFrame (afterFrame s)))
        (firstFrame s).tail.length).length ≤ (firstFrame (afterFrame s)).length := by
      simp_all
    simp only [buffer, List.length_append, length_delimit, List.length_drop, List.length_tail]
    rw [List.length_tail] at hfit
    omega

private def bufferOutput (s : Bits) : Bits := firstFrame (afterFrame (afterFrame s))

private theorem buffer_iter (write : Bits → ℕ → Bits) (ctx todo space out : Bits)
    (k w : ℕ) (hk : todo.length ≤ k) (hw : ∀ i < todo.length, (write ctx i).length ≤ w)
    (hs : todo.length * w ≤ space.length) :
    bufferOutput ((bufferNext write)^[k] (buffer todo space out ctx)) =
      (List.range todo.length).flatMap (write ctx) ++ out := by
  induction todo generalizing space out k with
  | nil =>
    rw [Function.iterate_fixed (f := bufferNext write) (by simp [bufferNext, buffer])]
    simp [bufferOutput, buffer]
  | cons b todo ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have he := hw todo.length (by simp)
      rw [List.length_cons, Nat.succ_mul] at hs
      have hfit : (write ctx todo.length).length ≤ space.length := by omega
      rw [Function.iterate_succ_apply]
      simp only [bufferNext, buffer, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
        List.tail_cons, Bool.false_or, hfit, decide_true, Bool.not_true, Bool.false_eq_true,
        ite_false]
      rw [List.length_cons, List.range_succ, List.flatMap_append]
      simpa only [buffer, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
        using ih (space.drop (write ctx todo.length).length) (write ctx todo.length ++ out) k
          (by simpa using hk) (fun i hi => hw i (by simp; omega))
          (by rw [List.length_drop]; omega)

-- Each step transfers bits from a polynomial reserve to the result. This also bounds
-- the length change when a step receives a string that does not encode a loop state.
private theorem polyTabulate {ctx fuel : Bits → Bits}
    (hc : IsPolyTime ctx) (hf : IsPolyTime fuel) {write : Bits → ℕ → Bits}
    (hw : ∀ {c i : Bits → Bits}, IsPolyTime c → IsPolyTime i →
      IsPolyTime (fun s => write (c s) (i s).length)) :
    IsPolyTime (fun s => (List.range (fuel s).length).flatMap (write (ctx s))) := by
  let F := polyFirstFrame
  let A := polyAfterFrame
  have hp : IsPolyTime (bufferNext write) := by
    have hspace := A.comp F
    have hout := (A.comp A).comp F
    have hctx := (A.comp A).comp A
    have hdata := hw hctx (F.comp polyTail)
    have new := polyPack (F.comp polyTail)
      (polyPack (polyDropLength hspace hdata) (polyPack (polyAppend hdata hout) hctx))
    have guard := IsPolyTime.combine Bool.or (F.comp polyIsEmpty)
      (polyNotB ((polyPair hspace hdata).comp polyLengthLe))
    exact polyIte guard polySelf new
  have hi := hp.iterate 9 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := bufferNext_bound write s
    omega
  obtain ⟨q, hq⟩ := (hw A F).length_bound
  let base (s : Bits) := delimit (fuel s) ++ ctx s
  let reserve (s : Bits) := List.replicate ((Polynomial.X * q).eval (base s).length) false
  have hr : IsPolyTime reserve := (polyPack hf hc).comp (polySize (Polynomial.X * q))
  have hb : IsPolyTime (fun s => buffer (fuel s) (reserve s) [] (ctx s)) :=
    polyPack hf (polyPack hr (polyPack (polyConst []) hc))
  convert (hb.comp hi).comp ((A.comp A).comp F) using 2 with s
  have hlen : (fuel s).length ≤ (base s).length := by simp [base, length_delimit]; omega
  have hout (i : ℕ) (hi : i < (fuel s).length) :
      (write (ctx s) i).length ≤ q.eval (base s).length := by
    have h := hq (delimit (List.replicate i false) ++ ctx s)
    simp only [firstFrame_delimit, afterFrame_delimit, List.length_replicate] at h
    exact h.trans (TM2Composition.eval_mono q (by simp [base, length_delimit]; omega))
  have hreserve : (fuel s).length * q.eval (base s).length ≤ (reserve s).length := by
    simpa [reserve] using Nat.mul_le_mul_right (q.eval (base s).length) hlen
  have hiter : (fuel s).length ≤ (bitEncode (buffer (fuel s) (reserve s) [] (ctx s))).length + 1 :=
    by simp [buffer, length_bitEncode_bits, length_delimit]; omega
  simpa only [Function.comp_apply, List.append_nil, bufferOutput] using
    (buffer_iter write (ctx s) (fuel s) (reserve s) [] _ _ hiter hout hreserve).symm

open Cslib.Complexity.Karp

private def BinaryTime (f : Bits → ℕ) : Prop :=
  IsPolyTime (fun s => encodeNat (f s))

private theorem BinaryTime.const (n : ℕ) : BinaryTime (fun _ => n) := polyConst _

private theorem BinaryTime.length {f : Bits → Bits} (hf : IsPolyTime f) :
    BinaryTime (fun s => (f s).length) := by
  let oneFrame (_ : Unit) (_ : Bool) := ((), delimit (encodeNat 1))
  have ones (s : Bits) : scan oneFrame (fun _ => []) () s =
      bitEncode (List.replicate s.length (1 : ℕ)) := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (delimit (encodeNat 1) ++ ·) ih
  have sum := ((hf.comp (polyScan oneFrame (fun _ => []) ())).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame
  simpa [BinaryTime, Function.comp_def, ones, Partition.reduceToSubsetSum, encodeSS] using sum

private theorem BinaryTime.add {f g : Bits → ℕ} (hf : BinaryTime f) (hg : BinaryTime g) :
    BinaryTime (fun s => f s + g s) := by
  unfold BinaryTime at *
  simpa using polyEncodeAdd hf hg

private theorem BinaryTime.mul {f g : Bits → ℕ} (hf : BinaryTime f) (hg : BinaryTime g) :
    BinaryTime (fun s => f s * g s) := by
  unfold BinaryTime at *
  simpa using polyEncodeMul hf hg

/-! ### Exact-one constraints for a three-coloring -/

private def vertexVariable (v : ℕ) (c : Fin 3) := 2 * (c.val + 3 * v)

private def edgeVariable (e : ℕ) (c : Fin 3) := 2 * (c.val + 3 * e) + 1

private def vertexRow (v : ℕ) : Fin 3 → ℕ := vertexVariable v

private def edgeRow (ends : ℕ × ℕ) (j : ℕ) (c : Fin 3) : Fin 3 → ℕ :=
  ![vertexVariable ends.1 c, vertexVariable ends.2 c, edgeVariable j c]

private def graphKey (n : ℕ) (es : List (ℕ × ℕ))
    (p : Occ (n + es.length * 3)) : ℕ :=
  (Sum.elim (fun v : Fin n => vertexRow v)
    (fun q : Fin es.length × Fin 3 => edgeRow (es.get q.1) q.1 q.2)
    ((Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).symm
      (finSumFinEquiv.symm p.1))) p.2

private theorem graphKey_left {n : ℕ} {es : List (ℕ × ℕ)} (v : Fin n) (t : Fin 3) :
    graphKey n es (Fin.castAdd (es.length * 3) v, t) = vertexRow v t := by
  change graphKey n es (finSumFinEquiv (.inl v), t) = _
  simp only [graphKey, Equiv.symm_apply_apply, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_symm, Equiv.refl_apply, Sum.elim_inl]

private theorem graphKey_right {n : ℕ} {es : List (ℕ × ℕ)} (j : Fin es.length)
    (c t : Fin 3) :
    graphKey n es (Fin.natAdd n (finProdFinEquiv (j, c)), t) = edgeRow (es.get j) j c t := by
  change graphKey n es (finSumFinEquiv (.inr (finProdFinEquiv (j, c))), t) = _
  simp only [graphKey, Equiv.symm_apply_apply, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]

private theorem oneOfThree (a b c : Bool) :
    (∃! i : Fin 3, (![a, b, c] : Fin 3 → Bool) i = true) ↔
      (a = true ∧ b = false ∧ c = false) ∨ (a = false ∧ b = true ∧ c = false) ∨
        (a = false ∧ b = false ∧ c = true) := by
  simp only [ExistsUnique]
  revert a b c
  decide

private theorem graph_exact_one {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∃ a : ℕ → Bool, ∀ j, ∃! t, a (graphKey n es (j, t)) = true) ↔
      ∃ c, ColProper c es := by
  classical
  let E : Fin n ⊕ (Fin es.length × Fin 3) ≃ Fin (n + es.length * 3) :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
  have vkey (v : Fin n) (t : Fin 3) : graphKey n es (E (.inl v), t) = vertexRow v t := by
    simp [graphKey, E]
  have ekey (j : Fin es.length) (c t : Fin 3) :
      graphKey n es (E (.inr (j, c)), t) = edgeRow (es.get j) j c t := by
    simp [graphKey, E]
  have edgeTruth (a : ℕ → Bool) (j : Fin es.length) (c : Fin 3) :
      (fun t => a (graphKey n es (E (.inr (j, c)), t))) =
        ![a (vertexVariable (es.get j).1 c), a (vertexVariable (es.get j).2 c),
          a (edgeVariable j c)] := by
    funext t
    rw [ekey]
    fin_cases t <;> rfl
  constructor
  · rintro ⟨a, ha⟩
    have pick (v : Fin n) : ∃! t : Fin 3, a (vertexVariable v t) = true := by
      simpa only [vkey, vertexRow] using ha (E (.inl v))
    let c (v : ℕ) : Fin 3 := if hv : v < n then (pick ⟨v, hv⟩).exists.choose else 0
    have chosen (v : ℕ) (hv : v < n) : a (vertexVariable v (c v)) = true := by
      simpa only [c, dite_eq_left hv] using (pick ⟨v, hv⟩).exists.choose_spec
    refine ⟨c, ?_⟩
    intro e he eq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    let J : Fin es.length := ⟨j, hj⟩
    have hu := chosen (es[j]).1 (h _ he).1
    have hv := chosen (es[j]).2 (h _ he).2.1
    have ht := ha (E (.inr (J, c (es[j]).1)))
    change (∃! t, (fun t => a (graphKey n es (E (.inr (J, c (es[j]).1)), t))) t = true) at ht
    rw [edgeTruth] at ht
    have hx := (oneOfThree ..).mp ht
    change c (es.get J).1 = c (es.get J).2 at eq
    have hu' : a (vertexVariable (es.get J).1 (c (es.get J).1)) = true := hu
    have hv' : a (vertexVariable (es.get J).2 (c (es.get J).1)) = true := eq ▸ hv
    rcases hx with ⟨_, hf, _⟩ | ⟨hf, _, _⟩ | ⟨hf, _, _⟩
    · exact Bool.false_ne_true (hf.symm.trans hv')
    · exact Bool.false_ne_true (hf.symm.trans hu')
    · exact Bool.false_ne_true (hf.symm.trans hu')
  · rintro ⟨c, hc⟩
    let name : (ℕ × Fin 3) ⊕ (Fin es.length × Fin 3) → ℕ :=
      Sum.elim (fun p => vertexVariable p.1 p.2) (fun p => edgeVariable p.1 p.2)
    have hinj : Function.Injective name := by
      intro x y hxy
      rcases x with ⟨x, k⟩ | ⟨x, k⟩ <;> rcases y with ⟨y, l⟩ | ⟨y, l⟩
      all_goals simp only [name, Sum.elim_inl, Sum.elim_inr, vertexVariable, edgeVariable] at hxy
      · simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
        have := k.isLt
        have := l.isLt
        omega
      · omega
      · omega
      · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
        have := k.isLt
        have := l.isLt
        omega
    let b : (ℕ × Fin 3) ⊕ (Fin es.length × Fin 3) → Bool :=
      Sum.elim (fun p => decide (c p.1 = p.2))
        (fun p => decide (c (es.get p.1).1 ≠ p.2 ∧ c (es.get p.1).2 ≠ p.2))
    let a := Function.extend name b (fun _ => false)
    have av (v : ℕ) (t : Fin 3) : a (vertexVariable v t) = decide (c v = t) :=
      hinj.extend_apply b _ (.inl (v, t))
    have ae (j : Fin es.length) (t : Fin 3) :
        a (edgeVariable j t) = decide (c (es.get j).1 ≠ t ∧ c (es.get j).2 ≠ t) :=
      hinj.extend_apply b _ (.inr (j, t))
    refine ⟨a, fun r => ?_⟩
    obtain ⟨r, rfl⟩ := E.surjective r
    rcases r with v | ⟨j, t⟩
    · simp only [vkey, vertexRow, av, decide_eq_true_eq]
      exact ⟨c v, rfl, fun _ h => h.symm⟩
    · change ∃! k, (fun k => a (graphKey n es (E (.inr (j, t)), k))) k = true
      rw [edgeTruth]
      apply (oneOfThree ..).mpr
      have hn := hc _ (List.get_mem es j)
      by_cases hl : c (es.get j).1 = t <;> by_cases hr : c (es.get j).2 = t
      · exact (hn (hl.trans hr.symm)).elim
      all_goals simp only [av, ae, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq,
        hl, hr, not_false_eq_true, not_true_eq_false, and_false, and_true, false_or, or_false]

private def fieldTokens : Bits → Bits :=
  scan (fun (_ : Unit) b => ((), if b then [true, false] else [false])) (fun _ => []) ()

private theorem fieldTokens_spec (n : ℕ) (w : Bits) :
    fieldTokens (List.replicate n true ++ false :: w) =
      delimit (List.replicate n false) ++ fieldTokens w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [fieldTokens, scan, delimit, List.replicate_succ] using
      congrArg (fun x => true :: false :: x) ih

private theorem edgeBits_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    edgeBits (e :: es) = List.replicate e.1 true ++
      false :: (List.replicate e.2 true ++ false :: edgeBits es) := by
  simp [edgeBits, List.append_assoc]

-- The header is followed by alternating left and right endpoints. Each completed right
-- endpoint emits one edge's contribution to the requested count.
private def tallyStep (vertices : Bool) (perEdge : Bits) : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, if vertices then [false] else [])
  | none, false => (some false, [])
  | some right, true => (some right, [])
  | some right, false => (some (!right), if right then perEdge else [])

private def graphTally (vertices : Bool) (perEdge : Bits) : Bits → Bits :=
  scan (tallyStep vertices perEdge) (fun _ => []) none

private theorem graphTally_length (vertices : Bool) (perEdge : Bits) (n : ℕ)
    (es : List (ℕ × ℕ)) : (graphTally vertices perEdge (encodeE n es)).length =
      (if vertices then n else 0) + es.length * perEdge.length := by
  let read := scan (tallyStep vertices perEdge) (fun _ => [])
  have endpoint (right : Bool) (k : ℕ) (r : Bits) :
      read (some right) (List.replicate k true ++ false :: r) =
        (if right then perEdge else []) ++ read (some (!right)) r := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [List.replicate_succ, List.cons_append, read, scan, tallyStep,
        List.nil_append] using ih
  have pairs : (read (some false) (edgeBits es)).length = es.length * perEdge.length := by
    induction es with
    | nil => simp [read, edgeBits, scan]
    | cons e es ih =>
      rw [edgeBits_cons, endpoint, endpoint]
      simp [List.length_append, ih, Nat.succ_mul, Nat.add_comm]
  change (read none (List.replicate n true ++ false :: edgeBits es)).length = _
  induction n with
  | zero =>
    change (read (some false) (edgeBits es)).length =
      (if vertices then 0 else 0) + es.length * perEdge.length
    simpa using pairs
  | succ n ih =>
    rw [List.replicate_succ]
    change ((if vertices then [false] else []) ++
      read none (List.replicate n true ++ false :: edgeBits es)).length = _
    rw [List.length_append, ih]
    cases vertices
    · exact Nat.zero_add _
    · change 1 + (n + es.length * perEdge.length) = (n + 1) + es.length * perEdge.length
      omega

private def endFields (es : List (ℕ × ℕ)) : List Bits :=
  es.flatMap (fun (a, b) => [List.replicate a false, List.replicate b false])

private theorem fieldTokens_edgeBits (es : List (ℕ × ℕ)) :
    fieldTokens (edgeBits es) = (endFields es).flatMap delimit := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [edgeBits_cons, fieldTokens_spec, fieldTokens_spec, ih]
    simp [endFields]

private theorem endFields_get (es : List (ℕ × ℕ)) (i : Fin es.length) :
    (endFields es).getD (2 * i.val) [] = List.replicate (es.get i).1 false ∧
    (endFields es).getD (2 * i.val + 1) [] = List.replicate (es.get i).2 false := by
  induction es with
  | nil => exact Fin.elim0 i
  | cons e es ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [endFields]
    · change (endFields (e :: es)).getD (2 * j.val + 2) [] = _ ∧
        (endFields (e :: es)).getD (2 * j.val + 2 + 1) [] = _
      rw [show 2 * j.val + 2 + 1 = (2 * j.val + 1) + 2 by omega]
      have hj : (e :: es).get j.succ = es.get j := rfl
      rw [hj]
      simpa only [endFields, List.flatMap_cons, List.cons_append, List.nil_append,
        List.getD_cons_succ] using ih j

private theorem frameAt_flatMap (xs : List Bits) (i : ℕ) :
    frameAt (encodeNat i) (xs.flatMap delimit) = xs.getD i [] := by
  rw [frameAt, List.flatMap_def, undelimitBlocks_flatten_delimit]
  simp

private def codeNumber (n : ℕ) : Bits := delimit (encodeNat n)

private theorem BinaryTime.frame {f : Bits → ℕ} (h : BinaryTime f) :
    IsPolyTime fun s => codeNumber (f s) := h.comp polyDelimit

private def keysOfVertex (_ : Bits) (i : ℕ) : Bits :=
  codeNumber (vertexVariable i 0) ++ (codeNumber (vertexVariable i 1) ++
    codeNumber (vertexVariable i 2))

private def edgeInput (body : Bits) (i : ℕ) (second : Bool) : ℕ :=
  (frameAt (encodeNat (2 * i + second.toNat)) body).length

private theorem edgeInput_eq (es : List (ℕ × ℕ)) (i : Fin es.length) (b : Bool) :
    edgeInput (fieldTokens (edgeBits es)) i b =
      if b then (es.get i).2 else (es.get i).1 := by
  rw [edgeInput, fieldTokens_edgeBits, frameAt_flatMap]
  cases b
  · simpa using congrArg List.length (endFields_get es i).1
  · simpa using congrArg List.length (endFields_get es i).2

private def keysOfEdgeColor (body : Bits) (i : ℕ) (c : Fin 3) : Bits :=
  codeNumber (vertexVariable (edgeInput body i false) c) ++
    (codeNumber (vertexVariable (edgeInput body i true) c) ++ codeNumber (edgeVariable i c))

private def keysOfEdge (body : Bits) (i : ℕ) : Bits :=
  keysOfEdgeColor body i 0 ++ (keysOfEdgeColor body i 1 ++ keysOfEdgeColor body i 2)

private theorem polyKeysOfVertex {c i : Bits → Bits} (_ : IsPolyTime c) (hi : IsPolyTime i) :
    IsPolyTime (fun x => keysOfVertex (c x) (i x).length) := by
  have h (k : Fin 3) : IsPolyTime (fun x => codeNumber (vertexVariable (i x).length k)) :=
    ((BinaryTime.const 2).mul
      ((BinaryTime.const k.val).add ((BinaryTime.const 3).mul (BinaryTime.length hi)))).frame
  exact polyAppend (h 0) (polyAppend (h 1) (h 2))

private theorem polyKeysOfEdge {ctx i : Bits → Bits} (hc : IsPolyTime ctx)
    (hi : IsPolyTime i) : IsPolyTime (fun x => keysOfEdge (ctx x) (i x).length) := by
  have he (b : Bool) : BinaryTime (fun x => edgeInput (ctx x) (i x).length b) :=
    BinaryTime.length (polyFrameAt
      (((BinaryTime.const 2).mul (BinaryTime.length hi)).add (BinaryTime.const b.toNat)) hc)
  have hv (b : Bool) (k : Fin 3) :
      IsPolyTime (fun x => codeNumber (vertexVariable (edgeInput (ctx x) (i x).length b) k)) :=
    ((BinaryTime.const 2).mul
      ((BinaryTime.const k.val).add ((BinaryTime.const 3).mul (he b)))).frame
  have hs (k : Fin 3) : IsPolyTime (fun x => codeNumber (edgeVariable (i x).length k)) :=
    (((BinaryTime.const 2).mul
      ((BinaryTime.const k.val).add ((BinaryTime.const 3).mul (BinaryTime.length hi))))
      |>.add (BinaryTime.const 1)).frame
  have h (k : Fin 3) : IsPolyTime (fun x => keysOfEdgeColor (ctx x) (i x).length k) :=
    polyAppend (hv false k) (polyAppend (hv true k) (hs k))
  exact polyAppend (h 0) (polyAppend (h 1) (h 2))

private def graphLabels (s : Bits) : Bits :=
  let fields := fieldTokens s
  let vertices := (firstFrame fields).length
  let edges := (graphTally false [false] s).length
  (List.range vertices).flatMap (keysOfVertex []) ++
    (List.range edges).flatMap (keysOfEdge (afterFrame fields))

private theorem polyGraphLabels : IsPolyTime graphLabels := by
  have fields : IsPolyTime fieldTokens := polyScan _ _ _
  exact polyAppend
    (polyTabulate (polyConst []) (fields.comp polyFirstFrame) (@polyKeysOfVertex))
    (polyTabulate (fields.comp polyAfterFrame) (polyScan _ _ _) (@polyKeysOfEdge))

private theorem flatMap_range {α : Type} (w : ℕ → List α) (n : ℕ) :
    (List.range n).flatMap w = (List.ofFn fun i : Fin n => w i).flatten := by
  have hr : List.range n = List.ofFn (fun i : Fin n => i.val) := by
    apply List.ext_getElem
    · simp
    · intros
      simp
  rw [hr, List.flatMap_def, List.map_ofFn]
  rfl

private theorem ofFn_sum {α : Type} {m n : ℕ} (f : Fin (m + n) → α) :
    List.ofFn f = (List.ofFn fun i => f (finSumFinEquiv (.inl i))) ++
      (List.ofFn fun j => f (finSumFinEquiv (.inr j))) := List.ofFn_add (f := f)

private theorem ofFn_prod {α : Type} {m n : ℕ} (f : Fin (m * n) → α) :
    List.ofFn f =
      (List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => f (finProdFinEquiv (i, j))).flatten :=
  by
    rw [List.ofFn_mul]
    apply congrArg (fun g => (List.ofFn g).flatten)
    funext i
    apply congrArg List.ofFn
    funext j
    apply congrArg f
    apply Fin.ext
    change i.val * n + j.val = j.val + n * i.val
    ac_rfl

private theorem flatMap_chunks {α β : Type} {n : ℕ} (f : Fin n → List α) (g : α → List β) :
    ((List.ofFn f).flatten).flatMap g = (List.ofFn fun i => (f i).flatMap g).flatten := by
  simp only [List.flatMap_def, List.map_flatten, List.flatten_flatten, List.map_ofFn]
  rfl

private theorem encodeNatList (xs : List ℕ) : bitEncode xs = xs.flatMap codeNumber :=
  Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap xs

private def keyList {m : ℕ} (k : Occ m → ℕ) : List ℕ :=
  List.ofFn (k ∘ finProdFinEquiv.symm)

private theorem graphLabels_spec (n : ℕ) (es : List (ℕ × ℕ)) :
    graphLabels (encodeE n es) = bitEncode (keyList (graphKey n es)) := by
  simp only [graphLabels, graphTally_length, Bool.false_eq_true, ite_false, List.length_cons,
    List.length_nil, Nat.mul_one, Nat.zero_add]
  rw [encodeE_eq, fieldTokens_spec, firstFrame_delimit, afterFrame_delimit]
  simp only [List.length_replicate, flatMap_range, encodeNatList, keyList]
  rw [ofFn_prod, flatMap_chunks, ofFn_sum, List.flatten_append, ofFn_prod, List.flatten_flatten,
    List.map_ofFn]
  apply congrArg₂ List.append
  · apply congrArg (fun f => (List.ofFn f).flatten)
    funext v
    simp [keysOfVertex, Function.comp_apply, graphKey_left, vertexRow, codeNumber]
  · apply congrArg (fun f => (List.ofFn f).flatten)
    funext j
    simp [keysOfEdge, keysOfEdgeColor, Function.comp_apply, graphKey_right,
      edgeInput_eq, edgeRow, codeNumber, List.append_assoc]

/-! ### Finding the successor of an occurrence -/

private theorem cyclic_head {α : Type} [DecidableEq α] (a : α) (l r : List α)
    (h : (l ++ a :: r).Nodup) : (l ++ a :: r).formPerm a = (r ++ l).headD a := by
  rw [List.formPerm_eq_of_isRotated h List.isRotated_append]
  have hd : (a :: (r ++ l)).Nodup := by
    simpa using (List.perm_append_comm (l₁ := l) (l₂ := a :: r)).nodup h
  cases hs : r ++ l with
  | nil => simp [hs]
  | cons x xs =>
    simp only [List.cons_append, hs]
    exact List.formPerm_apply_head _ _ _ (hs ▸ hd)

private theorem rotateOccurrence_find {m : ℕ} (key : Occ m → ℕ) (p : Occ m) :
    let E : Occ m ≃ Fin (m * 3) := finProdFinEquiv
    let xs := List.finRange (m * 3)
    let matchKey := fun j => decide (key (E.symm j) = key p)
    E (rotateOccurrence key p) =
      ((xs.find? (fun j => decide (E p < j) && matchKey j)).or
        (xs.find? matchKey)).getD (E p) := by
  dsimp only
  let E : Occ m ≃ Fin (m * 3) := finProdFinEquiv
  let xs := (List.finRange (m * 3)).map E.symm
  let sameKey (q : Occ m) := decide (key q = key p)
  let later (q : Occ m) := decide (E p < E q) && sameKey q
  have hx : p ∈ xs := List.mem_map.mpr ⟨E p, by simp, by simp⟩
  obtain ⟨l, r, hlr⟩ := List.append_of_mem hx
  have hsort : xs.Pairwise (fun q s => E q < E s) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [xs, Fin.lt_def, hij]
  rw [hlr] at hsort
  obtain ⟨_, hr, hcross⟩ := List.pairwise_append.mp hsort
  have hl (q : Occ m) (hq : q ∈ l) : ¬ E p < E q :=
    (hcross _ hq _ List.mem_cons_self).not_gt
  have hr' (q : Occ m) (hq : q ∈ r) : E p < E q :=
    List.rel_of_pairwise_cons hr hq
  have hm : sameKey p = true := by simp [sameKey]
  have hocc : occurrences key (key p) = l.filter sameKey ++ p :: r.filter sameKey := by
    change xs.filter sameKey = _
    rw [hlr, List.filter_append, List.filter_cons_of_pos hm]
  have plus : xs.find? later = (r.filter sameKey).head? := by
    rw [hlr, List.find?_append, List.find?_cons, List.head?_filter]
    have hnone : l.find? later = none := List.find?_eq_none.mpr fun q hq => by
      simp [later, hl q hq]
    simp only [hnone, later, lt_irrefl, decide_false, Option.none_or]
    exact List.find?_congr (fun q hq => by simp [hr' q hq])
  have base : xs.find? sameKey = (l.filter sameKey ++ p :: r.filter sameKey).head? := by
    rw [← List.head?_filter]
    exact congrArg List.head? hocc
  have rot := cyclic_head p (l.filter sameKey) (r.filter sameKey)
    (hocc ▸ occurrences_nodup key (key p))
  have eq : rotateOccurrence key p = ((xs.find? later).or (xs.find? sameKey)).getD p := by
    rw [rotateOccurrence, hocc, rot, plus, base]
    cases r.filter sameKey <;> cases l.filter sameKey <;> rfl
  have mapOpt (pred : Occ m → Bool) : (xs.find? pred).map E =
      (List.finRange (m * 3)).find? (pred ∘ E.symm) := by
    rw [List.find?_map]
    simp [Option.map_map]
  have eopt (a b : Option (Occ m)) : E ((a.or b).getD p) =
      ((a.map E).or (b.map E)).getD (E p) := by cases a <;> cases b <;> rfl
  rw [eq, eopt, mapOpt, mapOpt]
  simp only [Function.comp_apply, later, sameKey, E, Equiv.apply_symm_apply]

private def frameTally := FrameMap.frameMarks

private theorem polyFrameTally : IsPolyTime frameTally := polyScan _ _ _

private theorem frameTally_length (xs : List ℕ) :
    (frameTally (bitEncode xs)).length = xs.length := by
  rw [encodeNatList]
  change (FrameMap.frameMarks (xs.flatMap fun k => delimit (encodeNat k))).length = _
  rw [List.flatMap_def]
  change (FrameMap.frameMarks (xs.map (delimit ∘ encodeNat)).flatten).length = xs.length
  rw [← List.map_map, FrameMap.frameMarks_frames]
  simp

private def labelAt (s : Bits) (i : ℕ) : ℕ := decodeNat (frameAt (encodeNat i) s)

private theorem labelAt_keyList {m : ℕ} (key : Occ m → ℕ) (i : Fin (m * 3)) :
    labelAt (bitEncode (keyList key)) i.val = key (finProdFinEquiv.symm i) := by
  have hh : decodeNat (encodeNat i.val) < (keyList key).length := by simp [keyList, i.isLt]
  have h := frameAt_decode (bitDecode_bitEncode (keyList key)) hh
  change some (decodeNat (frameAt (encodeNat i.val) (bitEncode (keyList key)))) = _ at h
  simpa [labelAt, keyList] using h

private def acceptPosition (later : Bool) (ctx : Bits) (i : ℕ) : Bool :=
  let j := decodeNat (firstFrame ctx)
  let labels := afterFrame ctx
  (!later || decide (j < i)) && decide (labelAt labels i = labelAt labels j)

private theorem polyAcceptPosition (later : Bool) {ctx index : Bits → Bits}
    (hc : IsPolyTime ctx) (hi : IsPolyTime index) :
    IsPolyTime (fun s => [acceptPosition later (ctx s) (index s).length]) := by
  have j := hc.comp polyFirstFrame
  have labels := hc.comp polyAfterFrame
  have i := BinaryTime.length hi
  have eq := polyNatEq (polyFrameAt i labels) (polyFrameAt j labels)
  have lt := polyNatLt j i
  cases later
  · simpa [acceptPosition, labelAt, frameAt, decode_encodeNat, Function.comp_def] using
      eq.comp isPolyTime_singleton
  · simpa [acceptPosition, labelAt, frameAt, decode_encodeNat, Function.comp_def] using
      (IsPolyTime.combine Bool.and lt eq).comp isPolyTime_singleton

private def mask (later : Bool) (s : Bits) (j : ℕ) : Bits :=
  (List.range (frameTally s).length).flatMap
    (fun i => [acceptPosition later (delimit (encodeNat j) ++ s) i])

private theorem polyMask (later : Bool) {x : Bits → Bits} {j : Bits → ℕ}
    (hx : IsPolyTime x) (hj : BinaryTime j) :
    IsPolyTime fun s => mask later (x s) (j s) := by
  exact polyTabulate (write := fun c i => [acceptPosition later c i])
    (polyPack hj hx) (hx.comp polyFrameTally) (@polyAcceptPosition later)

private theorem BinaryTime.findTrue {f : Bits → Bits} (hf : IsPolyTime f) :
    BinaryTime (fun s => (f s).findIdx id) := by
  let step (active b : Bool) : Bool × Bits :=
    if active && !b then (true, [false]) else (false, [])
  have stopped (s : Bits) : scan step (fun _ => []) false s = [] := by
    induction s with
    | nil => rfl
    | cons b s ih => simpa [step, scan] using ih
  have count (s : Bits) : (scan step (fun _ => []) true s).length = s.findIdx id := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      cases b
      · change (scan step (fun _ => []) true s).length + 1 = _
        rw [ih]
        simp [List.findIdx_cons]
      · change (scan step (fun _ => []) false s).length = _
        rw [stopped]
        simp [List.findIdx_cons]
  simpa only [Function.comp_apply, count] using
    BinaryTime.length (hf.comp (polyScan step (fun _ => []) true))

private def successorIndex (s : Bits) (j : ℕ) : ℕ :=
  let next := (mask true s j).findIdx id
  if next < (frameTally s).length then next else (mask false s j).findIdx id

private theorem polySuccessorIndex {x : Bits → Bits} {j : Bits → ℕ}
    (hx : IsPolyTime x) (hj : BinaryTime j) :
    BinaryTime (fun s => successorIndex (x s) (j s)) := by
  have next := BinaryTime.findTrue (polyMask true hx hj)
  have first := BinaryTime.findTrue (polyMask false hx hj)
  have lt := polyNatLt next (BinaryTime.length (hx.comp polyFrameTally))
  unfold BinaryTime
  simpa only [successorIndex, Function.comp_apply, decide_eq_true_eq, decode_encodeNat,
    apply_ite encodeNat] using polyIte lt next first

private theorem mask_keyList {m : ℕ} (key : Occ m → ℕ) (j : Fin (m * 3)) (later : Bool) :
    mask later (bitEncode (keyList key)) j.val =
      (List.finRange (m * 3)).map (fun i =>
        (!later || decide (j < i)) &&
          decide (key (finProdFinEquiv.symm i) = key (finProdFinEquiv.symm j))) := by
  have hlen : (frameTally (bitEncode (keyList key))).length = m * 3 := by
    simp [frameTally_length, keyList]
  rw [mask, hlen, flatMap_range, List.ofFn_eq_map, ← List.flatMap_def, ← List.map_eq_flatMap]
  apply congrArg (fun f => (List.finRange (m * 3)).map f)
  funext i
  simp only [acceptPosition, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
    labelAt_keyList, Fin.lt_def]

private theorem successorIndex_spec {m : ℕ} (key : Occ m → ℕ) (p : Occ m) :
    successorIndex (bitEncode (keyList key)) (finProdFinEquiv p).val =
      (finProdFinEquiv (variableCycle key p)).val := by
  let E : Occ m ≃ Fin (m * 3) := finProdFinEquiv
  let xs := List.finRange (m * 3)
  let same (i : Fin (m * 3)) := decide (key (E.symm i) = key p)
  let after (i : Fin (m * 3)) := decide (E p < i) && same i
  have hn : xs.length = m * 3 := by simp [xs]
  have hsame : ∃ i ∈ xs, same i = true := ⟨E p, by simp [xs], by simp [same]⟩
  have pick (P : Fin (m * 3) → Bool) (h : xs.findIdx P < m * 3) :
      xs.find? P = some ⟨xs.findIdx P, h⟩ := by
    rw [List.find?_eq_getElem?_findIdx, List.getElem?_eq_getElem (by simpa [hn] using h)]
    simp [xs]
  have hlt : xs.findIdx same < m * 3 := by simpa [hn] using List.findIdx_lt_length.mpr hsame
  have ht := congrArg Fin.val (rotateOccurrence_find key p)
  change (E (variableCycle key p)).val = _ at ht
  have hlen : (frameTally (bitEncode (keyList key))).length = m * 3 := by
    simp [frameTally_length, keyList]
  simp only [successorIndex, mask_keyList, List.findIdx_map,
    Equiv.symm_apply_apply, Bool.not_true, Bool.false_or, hlen]
  change (if xs.findIdx after < m * 3 then xs.findIdx after else _) = _
  by_cases ha : xs.findIdx after < m * 3
  · change (E (variableCycle key p)).val = (((xs.find? after).or (xs.find? same)).getD
        (E p)).val at ht
    rw [ite_eq_left ha, ht, pick after ha]
    rfl
  · have hnone : xs.find? after = none := by
      rw [List.find?_eq_getElem?_findIdx, List.getElem?_eq_none_iff]
      omega
    change (E (variableCycle key p)).val = (((xs.find? after).or (xs.find? same)).getD
      (E p)).val at ht
    rw [ite_eq_right ha, ht, hnone, Option.none_or, pick same hlt]
    rfl

/-! ### Serializing the cubes -/

private def cubeCode (x₀ y₀ x₁ y₁ pin : ℕ) : Bits :=
  delimit (bitEncode (((x₀, y₀), (x₁, y₁), (pin, pin)) : Cube))

private theorem polyCubeCode {f₀ g₀ f₁ g₁ pin : Bits → ℕ}
    (hf₀ : BinaryTime f₀) (hg₀ : BinaryTime g₀) (hf₁ : BinaryTime f₁) (hg₁ : BinaryTime g₁)
    (hp : BinaryTime pin) :
    IsPolyTime fun s => cubeCode (f₀ s) (g₀ s) (f₁ s) (g₁ s) (pin s) :=
  (polyPack (polyPack hf₀ hg₀) (polyPack (polyPack hf₁ hg₁) (polyPack hp hp))).comp polyDelimit

private def writeOccurrence (ctx : Bits) (j : ℕ) (t : Fin 3) : Bits :=
  let m := (firstFrame ctx).length
  let i := t.val + 3 * j
  let tr := m * 3 + 2 * j
  cubeCode i (tr + 1) (successorIndex (afterFrame ctx) i) tr (m * 3 + m * 2 + i)

private theorem polyWriteOccurrence {ctx i : Bits → Bits} (hc : IsPolyTime ctx)
    (hi : IsPolyTime i) (t : Fin 3) :
    IsPolyTime fun s => writeOccurrence (ctx s) (i s).length t := by
  have m := BinaryTime.length (hc.comp polyFirstFrame)
  have j := BinaryTime.length hi
  have id := (BinaryTime.const t.val).add ((BinaryTime.const 3).mul j)
  have tr := (m.mul (BinaryTime.const 3)).add ((BinaryTime.const 2).mul j)
  have pin := ((m.mul (BinaryTime.const 3)).add (m.mul (BinaryTime.const 2))).add id
  exact polyCubeCode id (tr.add (BinaryTime.const 1))
    (polySuccessorIndex (hc.comp polyAfterFrame) id) tr pin

private def writeAnchors (ctx : Bits) (j : ℕ) : Bits :=
  let m := (firstFrame ctx).length
  let base := 3 * j
  let tr := m * 3 + 2 * j
  let pin := m * 3 + m * 2 + tr
  cubeCode base (base + 1) base (base + 1) pin ++
    cubeCode (base + 2) tr (base + 2) tr (pin + 1)

private theorem polyWriteAnchors {ctx i : Bits → Bits} (hc : IsPolyTime ctx)
    (hi : IsPolyTime i) :
    IsPolyTime fun s => writeAnchors (ctx s) (i s).length := by
  have m := BinaryTime.length (hc.comp polyFirstFrame)
  have j := BinaryTime.length hi
  have base := (BinaryTime.const 3).mul j
  have tr := (m.mul (BinaryTime.const 3)).add ((BinaryTime.const 2).mul j)
  have pin := ((m.mul (BinaryTime.const 3)).add (m.mul (BinaryTime.const 2))).add tr
  have b₁ := base.add (BinaryTime.const 1)
  have b₂ := base.add (BinaryTime.const 2)
  exact polyAppend (polyCubeCode base b₁ base b₁ pin)
    (polyCubeCode b₂ tr b₂ tr (pin.add (BinaryTime.const 1)))

private def writeOccurrences (ctx : Bits) (i : ℕ) :=
  writeOccurrence ctx i 0 ++ (writeOccurrence ctx i 1 ++ writeOccurrence ctx i 2)

private def cubeList (ctx : Bits) : Bits :=
  let indices := List.range (firstFrame ctx).length
  indices.flatMap (writeOccurrences ctx) ++ indices.flatMap (writeAnchors ctx)

private def writePuzzle (ctx : Bits) : Bits :=
  let m := (firstFrame ctx).length
  let cs := cubeList ctx
  delimit (encodeNat (m * 3 + m * 2 + (m * 3 + m * 2))) ++ (cs ++ cs)

private theorem polyWritePuzzle : IsPolyTime writePuzzle := by
  have hA := polyTabulate polySelf polyFirstFrame (@polyWriteAnchors)
  have hO := polyTabulate polySelf polyFirstFrame (write := writeOccurrences) (by
    intro c i hc hi
    exact polyAppend (polyWriteOccurrence hc hi 0)
      (polyAppend (polyWriteOccurrence hc hi 1) (polyWriteOccurrence hc hi 2)))
  have cs := polyAppend hO hA
  have m := BinaryTime.length polyFirstFrame
  have side := (m.mul (BinaryTime.const 3)).add (m.mul (BinaryTime.const 2))
  exact polyAppend (side.add side).frame (polyAppend cs cs)

private theorem pairedCubes_list {n : ℕ} (edge : Fin n → Bool → Fin n × Fin n) :
    (pairedCubes edge).2 = List.ofFn (edgeCube edge) ++ List.ofFn (edgeCube edge) := by
  change List.ofFn (fun j : Fin (n + n) =>
    edgeCube edge (Sum.elim id id (finSumFinEquiv.symm j))) = _
  rw [ofFn_sum]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, id_eq]

private theorem numbering_inl {m : ℕ} (p : Occ m) :
    (numbering m (.inl p)).val = p.2.val + 3 * p.1.val := rfl

private theorem numbering_inr {m : ℕ} (p : Fin m × Fin 2) :
    (numbering m (.inr p)).val = m * 3 + (p.2.val + 2 * p.1.val) := rfl

private theorem cubeList_spec {m : ℕ} (key : Occ m → ℕ) (u : Bits) (hu : u.length = m) :
    cubeList (delimit u ++ bitEncode (keyList key)) =
      bitEncode (List.ofFn fun i => edgeCube
        (fun i b => Prod.map (numbering m) (numbering m)
          (rowEdges (variableCycle key) ((numbering m).symm i) b)) i) := by
  let E := numbering m
  let edge := fun i b => Prod.map E E (rowEdges (variableCycle key) (E.symm i) b)
  let write (i : Fin (m * 3 + m * 2)) := delimit (bitEncode (edgeCube edge i))
  let ctx := delimit u ++ bitEncode (keyList key)
  have occ (j : Fin m) (t : Fin 3) :
      writeOccurrence ctx j t = write (E (.inl (j, t))) := by
    have hn := successorIndex_spec key (j, t)
    change successorIndex _ (t.val + 3 * j.val) =
      (numbering m (.inl (variableCycle key (j, t)))).val at hn
    simp only [writeOccurrence, ctx, firstFrame_delimit, afterFrame_delimit, hu, hn, write,
      edgeCube, edge, Equiv.symm_apply_apply, E, rowEdges, Bool.false_eq_true,
      ↓reduceIte, Prod.map, doubleColor, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd, numbering_inl, numbering_inr, Fin.val_zero, Fin.val_one,
      Nat.zero_add]
    rw [show m * 3 + (1 + 2 * j.val) = m * 3 + 2 * j.val + 1 by omega]
    rfl
  have anchors (j : Fin m) :
      writeAnchors ctx j = write (E (.inr (j, 0))) ++ write (E (.inr (j, 1))) := by
    simp only [writeAnchors, ctx, firstFrame_delimit, hu, write, edgeCube, edge,
      Equiv.symm_apply_apply, E, rowEdges, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
      Prod.map, doubleColor, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd, numbering_inl, numbering_inr, Fin.val_zero,
      Fin.val_one, Nat.zero_add, cubeCode]
    rw [show 3 * j.val + 1 = 1 + 3 * j.val by omega,
      show 3 * j.val + 2 = 2 + 3 * j.val by omega,
      show m * 3 + m * 2 + (m * 3 + 2 * j.val) + 1 =
        m * 3 + m * 2 + (m * 3 + (1 + 2 * j.val)) by omega,
      show ((2 : Fin 3) : ℕ) = 2 by decide]
  change cubeList ctx = bitEncode (List.ofFn (edgeCube edge))
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_def,
    ← List.ofFn_comp', ofFn_sum, List.flatten_append, ofFn_prod, ofFn_prod,
    List.flatten_flatten, List.flatten_flatten, List.map_ofFn, List.map_ofFn]
  simp only [cubeList, ctx, firstFrame_delimit, hu, flatMap_range]
  apply congrArg₂ List.append
  · apply congrArg (fun f => (List.ofFn f).flatten)
    funext j
    change writeOccurrences ctx j =
      (List.ofFn fun t => write (E (.inl (j, t)))).flatten
    simp [writeOccurrences, occ]
  · apply congrArg (fun f => (List.ofFn f).flatten)
    funext j
    change writeAnchors ctx j =
      (List.ofFn fun t => write (E (.inr (j, t)))).flatten
    simp [anchors]

private theorem writePuzzle_spec {m : ℕ} (key : Occ m → ℕ) (u : Bits) (hu : u.length = m) :
    writePuzzle (delimit u ++ bitEncode (keyList key)) =
      bitEncode (rowCubes (variableCycle key)) := by
  rw [writePuzzle, firstFrame_delimit, hu, cubeList_spec key u hu]
  unfold rowCubes
  change delimit (encodeNat _) ++ _ =
    delimit (encodeNat _) ++ bitEncode (pairedCubes _).2
  rw [pairedCubes_list]
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_append]
  rfl

private def encodeGraphPuzzle (s : Bits) : Bits :=
  writePuzzle (delimit (graphTally true [false, false, false] s) ++ graphLabels s)

private theorem polyEncodeGraphPuzzle : IsPolyTime encodeGraphPuzzle :=
  (polyPack (polyScan _ _ _) polyGraphLabels).comp polyWritePuzzle

private theorem encodeGraphPuzzle_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = generalizedInstantInsanityDec (encodeGraphPuzzle (encodeE n es)) := by
  have rows : (graphTally true [false, false, false] (encodeE n es)).length =
      n + es.length * 3 := graphTally_length true [false, false, false] n es
  rw [encodeGraphPuzzle, graphLabels_spec, writePuzzle_spec _ _ rows]
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [generalizedInstantInsanityDec, bitDecode_bitEncode, decide_eq_true_eq,
    rowCubes_wellFormed, true_and, cycleCubes_iff]
  rw [graph_exact_one h, ← colorable_iff_exists_colProper h]
  exact ⟨And.right, fun hc => ⟨fun e he => ⟨(h e he).1, (h e he).2.1⟩, hc⟩⟩

/-- **SAT reduces to GENERALIZED INSTANT INSANITY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GP15]; Robertson and Munro
(1978). -/
public theorem satDec_polyManyOneRed_generalizedInstantInsanity :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec generalizedInstantInsanityDec
    := by
  refine ⟨encodeGraphPuzzle ∘ reduceCol, isPolyTime_reduceCol.comp polyEncodeGraphPuzzle, ?_⟩
  intro x
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, encodeGraphPuzzle_correct hb]

end MetaMathlibExt.Complexity.NPComplete.GeneralizedInstantInsanity
