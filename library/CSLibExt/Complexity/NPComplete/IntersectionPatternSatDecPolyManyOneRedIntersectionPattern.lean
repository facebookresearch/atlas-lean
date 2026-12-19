/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntersectionPatternDefs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.EquivFin

/-!
# SAT reduces to INTERSECTION PATTERN

`satDec_polyManyOneRed_intersectionPattern` uses a three-point palette. Each vertex set
meets it once. Edges force disjointness, while nonedges can share an extra point when
their colors differ.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntersectionPattern

section Helpers

open ComplexityTheory BitstringEncoding
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)

private abbrev Word := List Bool

private theorem polySelf : IsPolyTime (fun s : Word => s) := by
  convert polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () using 2 with s
  induction s with
  | nil => rfl
  | cons b s ih => exact congrArg (b :: ·) ih

private theorem polyLoop {f : Word → Word} (hf : IsPolyTime f)
    (h : ∀ s, (f s).length ≤ s.length + 3) :
    IsPolyTime (fun s => f^[(bitEncode s).length + 1] s) :=
  hf.iterate 9 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := h s
    omega

-- Remove one bit from both words until the first one runs out.
private def trimStep (s : Word) : Word :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trimRun (x y : Word) (k : ℕ) (hk : x.length ≤ k) :
    afterFrame (trimStep^[k] (delimit x ++ y)) = y.drop x.length := by
  induction k generalizing x y with
  | zero =>
    simp only [Function.iterate_zero_apply, afterFrame_delimit]
    simp [Nat.eq_zero_of_le_zero hk]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases x with
    | nil =>
      rw [show trimStep (delimit [] ++ y) = delimit [] ++ y by simp [trimStep]]
      exact ih _ _ (by simp)
    | cons b x =>
      rw [show trimStep (delimit (b :: x) ++ y) = delimit x ++ y.tail by simp [trimStep]]
      rw [ih x y.tail (by simpa using hk), ← List.drop_one, List.drop_drop]
      simp [Nat.add_comm]

private theorem polyTrim {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => (g s).drop (f s).length) := by
  have ht : IsPolyTime trimStep := polyIte (polyFirstFrame.comp polyIsEmpty) polySelf
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := polyLoop ht fun s => by
    have := length_frames s
    unfold trimStep
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail]
    omega
  convert ((polyPack hf hg).comp hi).comp polyAfterFrame using 2 with s
  exact (trimRun _ _ _ (by rw [length_bitEncode_bits, List.length_append, length_delimit]
                           omega)).symm

open Turing TM2Composition Polynomial in
private theorem outputBound {f : Word → Word} (hf : IsPolyTime f) :
    ∃ p : Polynomial ℕ, ∀ s, (f s).length ≤ p.eval s.length := by
  obtain ⟨m⟩ := hf
  refine ⟨C 3 * Polynomial.X + C (pushBound m.tm) * m.time.comp (C 3 * Polynomial.X), fun s => ?_⟩
  obtain ⟨⟨t, ht⟩, hb⟩ := m.outputsFun s
  let inp := (bitEncode s).map m.inputAlphabet.invFun
  let out := (bitEncode (f s)).map m.outputAlphabet.invFun
  change (flip bind m.tm.step)^[t] (some (initList m.tm inp)) =
    some (haltList m.tm out) at ht
  change t ≤ m.time.eval (bitEncode s).length at hb
  have hl := length_iter m.tm m.tm.k₁ _ _ _ ht
  rw [haltList_stk_self] at hl
  have h := (hl.trans (Nat.add_le_add (initList_stk_length_le m.tm inp m.tm.k₁)
    (Nat.mul_le_mul_left _ hb)))
  simp only [out, inp, List.length_map, length_bitEncode_bits] at h
  rw [eval_add, eval_mul, eval_C, eval_X, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X]
  omega

-- A descending counter lets the loop prepend each block in increasing output order.
-- Reserve space in advance so even a long block does not increase the state size.
private def state (i x pad out : Word) : Word :=
  delimit i ++ (delimit x ++ (delimit pad ++ out))

private def emitStep (f : Word → ℕ → Word) (s : Word) : Word :=
  let i := firstFrame s
  let x := firstFrame (afterFrame s)
  let pad := firstFrame (afterFrame (afterFrame s))
  let out := afterFrame (afterFrame (afterFrame s))
  let w := f x i.tail.length
  if i.isEmpty then s else
    if decide (w.length ≤ pad.length) then state i.tail x (pad.drop w.length) (w ++ out)
    else s

private theorem emitBound (f : Word → ℕ → Word) (s : Word) :
    (emitStep f s).length ≤ s.length + 3 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  unfold emitStep
  dsimp only
  split
  · omega
  split
  · rename_i h
    simp only [decide_eq_true_eq, List.length_tail] at h
    simp only [state, List.length_append, length_delimit, List.length_drop, List.length_tail]
    omega
  · omega

private theorem polyEmit {f : Word → ℕ → Word}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) :
    IsPolyTime (emitStep f) := by
  have hi := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ho := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hw : IsPolyTime fun s => f (firstFrame (afterFrame s)) (firstFrame s).tail.length := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hx hi).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polySelf
    (polyIte ((polyPair hp hw).comp polyLengthLe)
      (polyPack hi (polyPack hx (polyPack (polyTrim hw hp) (polyAppend hw ho)))) polySelf)

private def result (s : Word) := afterFrame (afterFrame (afterFrame s))

private theorem emitRun (f : Word → ℕ → Word) (x : Word) (i pad out : Word) (k : ℕ)
    (hk : i.length ≤ k) (hp : ((List.range i.length).flatMap (f x)).length ≤ pad.length) :
    result ((emitStep f)^[k] (state i x pad out)) =
      (List.range i.length).flatMap (f x) ++ out := by
  induction k generalizing i pad out with
  | zero =>
    have : i = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, result, state]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases i with
    | nil =>
      rw [show emitStep f (state [] x pad out) = state [] x pad out by
        simp only [emitStep, state, firstFrame_delimit, List.isEmpty_nil, ite_true]]
      exact ih _ _ _ (by simp) hp
    | cons b i =>
      simp only [List.length_cons, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.length_append] at hp ⊢
      have hw : (f x i.length).length ≤ pad.length := by omega
      rw [show emitStep f (state (b :: i) x pad out) =
        state i x (pad.drop (f x i.length).length) (f x i.length ++ out) by
          simp only [emitStep, state, firstFrame_delimit, afterFrame_delimit, List.tail_cons,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, decide_eq_true hw]]
      rw [ih _ _ _ (by simpa using hk) (by rw [List.length_drop]; omega), List.append_assoc]

open Polynomial in
private theorem polyRange {f : Word → ℕ → Word}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length)
    {g : Word → Word} (hg : IsPolyTime g) :
    IsPolyTime fun s => (List.range (g s).length).flatMap (f s) := by
  obtain ⟨p, hp⟩ := outputBound hf
  let q := X * p
  let pad (s : Word) := List.replicate (q.eval (delimit s ++ g s).length) false
  have hpad : IsPolyTime pad := (polyPack polySelf hg).comp (polySize q)
  have hi : IsPolyTime fun s => state (g s) s (pad s) [] :=
    polyPack hg (polyPack polySelf (polyPack hpad (polyConst [])))
  have he : IsPolyTime result := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  convert (hi.comp (polyLoop (polyEmit hf) (emitBound f))).comp he using 2 with s
  simp only [Function.comp_apply]
  rw [emitRun, List.append_nil]
  · rw [length_bitEncode_bits]
    simp only [state, List.length_append, length_delimit]
    omega
  · let m := (delimit s ++ g s).length
    have aux (n : ℕ) (hn : n ≤ (g s).length) :
        ((List.range n).flatMap (f s)).length ≤ n * p.eval m := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
          Nat.succ_mul]
        apply Nat.add_le_add (ih (by omega))
        have h := hp (delimit s ++ List.replicate n false)
        simp only [firstFrame_delimit, afterFrame_delimit, List.length_replicate] at h
        exact h.trans (TM2Composition.eval_mono p (by
          simp only [m, List.length_append, List.length_replicate]
          omega))
    simp only [pad, List.length_replicate, q, eval_mul, eval_X]
    exact (aux _ le_rfl).trans (Nat.mul_le_mul_right _ (by simp))

private abbrev Edges := List (ℕ × ℕ)

private def linked (es : Edges) (i j : ℕ) : Bool :=
  decide ((i, j) ∈ es ∨ (j, i) ∈ es)

private def entry (n : ℕ) (adj : ℕ → ℕ → Bool) (i j : ℕ) : ℕ :=
  if i = 0 then if j = 0 then 3 else 1
  else if j = 0 then 1 else if i = j then n + 1
  else if adj (i - 1) (j - 1) then 0 else 1

private def matrix (n : ℕ) (adj : ℕ → ℕ → Bool) : IntersectionPatternInstance :=
  (List.range (n + 1)).map fun i => (List.range (n + 1)).map (entry n adj i)

private theorem matrix_iff (n : ℕ) (adj : ℕ → ℕ → Bool) :
    IntersectionPatternFeasible (matrix n adj) ↔
      ∃ C : ℕ → Finset ℕ, ∀ i ≤ n, ∀ j ≤ n, (C i ∩ C j).card = entry n adj i j := by
  have len : (matrix n adj).length = n + 1 := by simp [matrix]
  have cell (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
      ((matrix n adj).getD i []).getD j 0 = entry n adj i j := by
    simp [matrix, List.getD, hi, hj]
  constructor
  · rintro ⟨C, h⟩
    refine ⟨fun i => if hi : i < (matrix n adj).length then C ⟨i, hi⟩ else ∅, ?_⟩
    intro i hi j hj
    have a : i < (matrix n adj).length := by omega
    have b : j < (matrix n adj).length := by omega
    simp only [dite_eq_left a, dite_eq_left b, h]
    exact cell i j hi hj
  · rintro ⟨C, h⟩
    refine ⟨fun i => C i, fun i j => ?_⟩
    exact (h i (by omega) j (by omega)).trans (cell i j (by omega) (by omega)).symm

-- Each ordered pair has its own point, except that two opposite pairs share
-- the smaller orientation precisely when a nonedge needs an extra intersection.
private def share (es : Edges) (c : ℕ → Fin 3) (i j : ℕ) : Prop :=
  linked es i j = false ∧ c i ≠ c j

private instance (es : Edges) (c : ℕ → Fin 3) (i j : ℕ) : Decidable (share es c i j) := by
  unfold share
  infer_instance

private theorem share_swap (es : Edges) (c : ℕ → Fin 3) (i j : ℕ) :
    share es c i j ↔ share es c j i := by
  simp only [share, linked, or_comm, ne_comm]

private def point (es : Edges) (c : ℕ → Fin 3) (i j : ℕ) : ℕ :=
  (if share es c i j ∧ j < i then Nat.pair j i else Nat.pair i j) + 3

private theorem point_ge (es : Edges) (c : ℕ → Fin 3) (i j : ℕ) :
    3 ≤ point es c i j := by unfold point; omega

private theorem collision {es : Edges} {c : ℕ → Fin 3} {i j u v : ℕ}
    (h : point es c i u = point es c j v) :
    (i = j ∧ u = v) ∨ (i = v ∧ u = j ∧ share es c i j) := by
  unfold point at h
  split at h <;> split at h <;> simp only [Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
  · exact Or.inl ⟨h.2, h.1⟩
  · rename_i a _
    exact Or.inr ⟨h.2, h.1, h.1 ▸ a.1⟩
  · rename_i _ b
    exact Or.inr ⟨h.1, h.2, (share_swap _ _ _ _).2 (h.1.symm ▸ b.1)⟩
  · exact Or.inl h

private def bag (n : ℕ) (es : Edges) (c : ℕ → Fin 3) (i : ℕ) : Finset ℕ :=
  insert (c i).val ((Finset.range n).image (point es c i))

private theorem bag_mem (n : ℕ) (es : Edges) (c : ℕ → Fin 3) (i x : ℕ) :
    x ∈ bag n es c i ↔ x = (c i).val ∨ ∃ j < n, point es c i j = x := by
  simp [bag]

private theorem bag_card (n : ℕ) (es : Edges) (c : ℕ → Fin 3) (i : ℕ) :
    (bag n es c i).card = n + 1 := by
  have hinj : Function.Injective (point es c i) := by
    intro u v h
    rcases collision h with h | h
    · exact h.2
    · exact h.2.1.trans h.1
  unfold bag
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hinj, Finset.card_range]
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
  have := point_ge es c i j
  omega

private theorem palette_inter (n : ℕ) (es : Edges) (c : ℕ → Fin 3) (i : ℕ) :
    (Finset.range 3 ∩ bag n es c i).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨(c i).val, ?_⟩
  ext x
  rw [Finset.mem_inter, Finset.mem_range, bag_mem, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, h | ⟨j, _, rfl⟩⟩
    · exact h
    · exact absurd hx (not_lt.mpr (point_ge _ _ _ _))
  · rintro rfl
    exact ⟨(c i).isLt, Or.inl rfl⟩

private theorem bag_inter {n : ℕ} {es : Edges} {c : ℕ → Fin 3} (hc : ColProper c es)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    (bag n es c i ∩ bag n es c j).card = if linked es i j then 0 else 1 := by
  have both (x : ℕ) : x ∈ bag n es c i ∩ bag n es c j ↔
      (x = (c i).val ∧ c i = c j) ∨ (x = point es c i j ∧ share es c i j) := by
    rw [Finset.mem_inter, bag_mem, bag_mem]
    constructor
    · rintro ⟨a | ⟨u, _, a⟩, b | ⟨v, _, b⟩⟩
      · exact Or.inl ⟨a, Fin.ext (a.symm.trans b)⟩
      · have := point_ge es c j v
        omega
      · have := point_ge es c i u
        omega
      · rcases collision (a.trans b.symm) with h | ⟨_, rfl, h⟩
        · exact absurd h.1 hne
        · exact Or.inr ⟨a.symm, h⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨Or.inl rfl, Or.inl (congrArg Fin.val h)⟩
      · refine ⟨Or.inr ⟨j, hj, rfl⟩, Or.inr ⟨i, hi, ?_⟩⟩
        have hs := (share_swap es c i j).mp h
        rcases lt_or_gt_of_ne hne with l | l <;> simp [point, h, hs, l, not_lt.mpr l.le]
  split
  · rename_i h
    have hd : c i ≠ c j := by
      rcases of_decide_eq_true h with a | a
      · exact hc (i, j) a
      · exact (hc (j, i) a).symm
    apply Finset.card_eq_zero.mpr
    ext x
    simp [both, share, hd, h]
  · rename_i h
    apply Finset.card_eq_one.mpr
    by_cases he : c i = c j
    · exact ⟨(c i).val, by ext x; simp [both, share, he]⟩
    · exact ⟨point es c i j, by ext x; simp [both, share, he, Bool.eq_false_iff.mpr h]⟩

private theorem feasible (n : ℕ) (es : Edges)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    IntersectionPatternFeasible (matrix n (linked es)) ↔ ∃ c, ColProper c es := by
  classical
  rw [matrix_iff]
  constructor
  · rintro ⟨C, h⟩
    have h0 : (C 0).card = 3 := by simpa [entry] using h 0 (by omega) 0 (by omega)
    let e : ↥(C 0) ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using h0)
    have pick (i : ℕ) (hi : i < n) : ∃ x : ↥(C 0), x.val ∈ C (i + 1) := by
      have hh : (C 0 ∩ C (i + 1)).card = 1 := by
        simpa [entry] using h 0 (by omega) (i + 1) hi
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hh
      have hm := Finset.mem_inter.mp (show x ∈ C 0 ∩ C (i + 1) by simp [hx])
      exact ⟨⟨x, hm.1⟩, hm.2⟩
    refine ⟨fun i => if hi : i < n then e (pick i hi).choose else 0, ?_⟩
    rintro ⟨i, j⟩ hij
    obtain ⟨hi, hj, hn⟩ := hb (i, j) hij
    change i < n at hi
    change j < n at hj
    change i ≠ j at hn
    simp only [dite_eq_left hi, dite_eq_left hj]
    intro he
    have eq := e.injective he
    have hm := (pick i hi).choose_spec
    rw [eq] at hm
    have hempty : C (i + 1) ∩ C (j + 1) = ∅ := Finset.card_eq_zero.mp (by
      simpa [entry, hn, linked, hij] using h (i + 1) hi (j + 1) hj)
    have := Finset.mem_inter.mpr ⟨hm, (pick j hj).choose_spec⟩
    simp [hempty] at this
  · rintro ⟨c, hc⟩
    refine ⟨fun i => Nat.casesOn i (Finset.range 3) (bag n es c), ?_⟩
    intro i hi j hj
    cases i <;> cases j
    · simp [entry]
    · exact palette_inter _ _ _ _
    · rw [Finset.inter_comm]
      exact palette_inter _ _ _ _
    · rename_i i j
      by_cases he : i = j
      · subst j
        simp [entry, bag_card]
      · simpa [entry, he] using bag_inter hc (n := n) (i := i) (j := j) hi hj he

/-! ### Framing the unary vertex count and edge list -/

private def unary (i : ℕ) : Word := List.replicate i false

private def edgeWord (e : ℕ × ℕ) := delimit (unary e.1) ++ unary e.2

private def frameStep : Option Bool → Bool → Option Bool × Word
  | none, true => (none, [true, false])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

private def frameGraph := scan frameStep (fun _ => [])

private theorem frameCount (n : ℕ) (r : Word) :
    frameGraph none (List.replicate n true ++ false :: r) =
      delimit (unary n) ++ frameGraph (some false) r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold frameGraph unary at *
    simp [List.replicate_succ, scan, frameStep, delimit, ih]

private theorem frameRight (v : ℕ) (r : Word) :
    frameGraph (some true) (List.replicate v true ++ false :: r) =
      delimit (unary v) ++ frameGraph (some false) r := by
  induction v with
  | zero => rfl
  | succ v ih =>
    unfold frameGraph unary at *
    simp [List.replicate_succ, scan, frameStep, delimit, ih]

private theorem frameLeft (u v : ℕ) (r : Word) :
    frameGraph (some false)
      (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
      delimit (edgeWord (u, v)) ++ frameGraph (some false) r := by
  induction u with
  | zero => exact congrArg (fun l => true :: false :: l) (frameRight v r)
  | succ u ih =>
    unfold frameGraph edgeWord unary at *
    simp [List.replicate_succ, scan, frameStep, delimit, ih]

private theorem frameEdges (es : Edges) :
    frameGraph (some false) (edgeBits es) = ((es.map edgeWord).map delimit).flatten := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [show edgeBits (e :: es) = List.replicate e.1 true ++
      false :: (List.replicate e.2 true ++ false :: edgeBits es) by simp [edgeBits],
      frameLeft, ih]
    rfl

private def matchesEdge (p e : Word) : Bool :=
  (decide ((firstFrame p).length = (firstFrame e).length) &&
    decide ((afterFrame p).length = (afterFrame e).length)) ||
  (decide ((firstFrame p).length = (afterFrame e).length) &&
    decide ((afterFrame p).length = (firstFrame e).length))

private def adjacent (s : Word) (i j : ℕ) :=
  anyF matchesEdge (edgeWord (i, j)) (afterFrame s)

private theorem adjacent_graph (n : ℕ) (es : Edges) :
    adjacent (frameGraph none (encodeE n es)) = linked es := by
  funext i j
  rw [adjacent, encodeE_eq, frameCount, afterFrame_delimit, frameEdges, anyF,
    undelimitBlocks_flatten_delimit]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map, matchesEdge, edgeWord, linked, decide_eq_true_eq,
    Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨_, ⟨⟨u, v⟩, h, rfl⟩, he⟩
    simp only [firstFrame_delimit, afterFrame_delimit, unary, List.length_replicate] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨_, ⟨(i, j), h, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨_, ⟨(j, i), h, rfl⟩, Or.inr ?_⟩
      simp only [firstFrame_delimit, afterFrame_delimit, and_self]

private theorem polyEq {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide ((f s).length = (g s).length) := by
  convert ((polyPair hf hg).comp polyLengthLe).combine Bool.and
    ((polyPair hg hf).comp polyLengthLe) using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem polyMatches :
    IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) := by
  have a := polyFirstFrame.comp polyFirstFrame
  have b := polyFirstFrame.comp polyAfterFrame
  have c := polyAfterFrame.comp polyFirstFrame
  have d := polyAfterFrame.comp polyAfterFrame
  exact ((polyEq a c).combine Bool.and (polyEq b d)).combine Bool.or
    ((polyEq a d).combine Bool.and (polyEq b c))

private theorem polyUnary {f : Word → Word} (hf : IsPolyTime f) :
    IsPolyTime fun s => unary ((f s).length - 1) := by
  simpa only [Function.comp_def, Polynomial.eval_X, List.length_tail, unary] using
    (hf.comp polyTail).comp (polySize Polynomial.X)

open Cslib.Complexity Function TM2Program in
private theorem polyDiagonal : IsPolyTime (fun s : Word => delimit (bitEncode s.length)) := by
  let c := PolynomialEncoding.UnaryNat.component true
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
  intro s
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (s.map fun _ => EmitSS.U)
  obtain ⟨U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_framed s.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S])
  refine ⟨false, U, ?_, ?_⟩
  · simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr
  · change U .O = List.map id _
    simpa using ho

private def dim (s : Word) := firstFrame s ++ [false]

private theorem polyDim : IsPolyTime dim := polyAppend polyFirstFrame (polyConst [false])

private def cellBits (s : Word) (i j : ℕ) :=
  delimit (bitEncode (entry (firstFrame s).length (adjacent s) i j))

private theorem polyCell {g i j : Word → Word} (hg : IsPolyTime g) (hi : IsPolyTime i)
    (hj : IsPolyTime j) :
    IsPolyTime fun s => cellBits (g s) (i s).length (j s).length := by
  have ha : IsPolyTime fun s => adjacent (g s) ((i s).length - 1) ((j s).length - 1) :=
    polyAnyF (P := matchesEdge) polyMatches (polyPack (polyUnary hi) (polyUnary hj))
      (hg.comp polyAfterFrame)
  let num (k : ℕ) := delimit (bitEncode k)
  have one := polyConst (num 1)
  have h := polyIte (hi.comp polyIsEmpty) (polyIte (hj.comp polyIsEmpty) (polyConst (num 3)) one)
    (polyIte (hj.comp polyIsEmpty) one (polyIte (polyEq hi hj) ((hg.comp polyDim).comp polyDiagonal)
      (polyIte ha (polyConst (num 0)) one)))
  convert h using 2 with s
  simp only [Function.comp_apply, cellBits, entry, dim, List.length_append, List.length_singleton,
    List.isEmpty_iff, List.length_eq_zero_iff, decide_eq_true_eq, num]
  split_ifs <;> rfl

private def rowBits (s : Word) (i : ℕ) :=
  delimit ((List.range (dim s).length).flatMap (cellBits s i))

private def writeMatrix (s : Word) := (List.range (dim s).length).flatMap (rowBits s)

private theorem polyMatrix : IsPolyTime writeMatrix := by
  apply polyRange (f := rowBits) _ polyDim
  let f (s : Word) := cellBits (firstFrame s) (afterFrame s).length
  exact (polyRange (f := f)
    (polyCell (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame)
      polyAfterFrame) (polyFirstFrame.comp polyDim)).comp polyDelimit

private theorem writeGraph (n : ℕ) (es : Edges) :
    writeMatrix (frameGraph none (encodeE n es)) = bitEncode (matrix n (linked es)) := by
  have count : (firstFrame (frameGraph none (encodeE n es))).length = n := by
    rw [encodeE_eq, frameCount, firstFrame_delimit]
    simp [unary]
  unfold writeMatrix rowBits cellBits
  simp only [dim, List.length_append, List.length_singleton,
    count, adjacent_graph, matrix, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.flatMap_map]

private def transform := writeMatrix ∘ frameGraph none

private theorem polyTransform : IsPolyTime transform :=
  (polyScan frameStep (fun _ => []) none).comp polyMatrix

private theorem correct (n : ℕ) (es : Edges)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = intersectionPatternDec (transform (encodeE n es)) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw : WellFormed (matrix n (linked es)) := by
    intro r h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    simp [matrix]
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr,
    colorable_iff_exists_colProper hb, transform, Function.comp_apply, writeGraph]
  simp only [intersectionPatternDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and,
    feasible n es hb]

end Helpers

open Cslib.Complexity.Karp

/-- **SAT reduces to INTERSECTION PATTERN.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SP9]; Chvátal (1980). -/
public theorem satDec_polyManyOneRed_intersectionPattern :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec intersectionPatternDec
    := by
  refine ⟨transform ∘ reduceCol, isPolyTime_reduceCol.comp polyTransform, fun x => ?_⟩
  apply (satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, reduceCol, hd, toCol]
    apply correct
    intro e he
    exact (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)
  | none =>
    simp only [Function.comp_apply, reduceCol, hd, noCol]
    apply correct
    decide

end MetaMathlibExt.Complexity.NPComplete.IntersectionPattern
