/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystemDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# SAT reduces to unsatisfying linear subsystem

This module proves `satDec_polyManyOneRed_unsatisfyingLinearSubsystem`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystem

open MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
  (MinimumWeightSolutionToLinearEquationsInstance intOf)

section Helpers

open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)

private abbrev EncInt := ℕ × ℕ
private abbrev Equation := List EncInt × EncInt
private abbrev Bits := List Bool

private def coefficient (u v j : ℕ) : EncInt :=
  if j = u then (1, 0) else if j = v then (0, 1) else (0, 0)

private def row (n u v : ℕ) : List EncInt :=
  (List.range n).map (coefficient u v)

private def vertexBlock (n u : ℕ) : List Equation :=
  [(row n u u, (0, 0)), (row n u u, (1, 0)), (row n u u, (2, 0))]

private def edgeBlock (n : ℕ) (e : ℕ × ℕ) : List Equation :=
  [(row n e.1 e.2, (0, 2)), (row n e.1 e.2, (0, 1)),
   (row n e.1 e.2, (1, 0)), (row n e.1 e.2, (2, 0))]

private def impossible (n : ℕ) : Equation :=
  (List.replicate n (0, 0), (1, 0))

private def instanceOfGraph (n : ℕ) (es : List (ℕ × ℕ)) :
    MinimumWeightSolutionToLinearEquationsInstance :=
  (n, (List.range n).flatMap (vertexBlock n) ++ es.flatMap (edgeBlock n) ++ [impossible n],
    2 * n + 3 * es.length + 1)

private theorem graphInstance_wellFormed (n : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (instanceOfGraph n es) := by
  refine ⟨?_, by simp [instanceOfGraph], ?_⟩
  · intro e he
    simp only [instanceOfGraph, List.mem_append, List.mem_flatMap, List.mem_singleton] at he
    rcases he with (⟨u, _, hu⟩ | ⟨p, _, hp⟩) | rfl
    · simp only [vertexBlock, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> simp [instanceOfGraph, row]
    · simp only [edgeBlock, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [instanceOfGraph, row]
    · simp [instanceOfGraph, impossible]
  · simp [instanceOfGraph, List.length_flatMap, vertexBlock, edgeBlock, List.sum_replicate]
    omega

private theorem rowValue_row {n u v : ℕ} (hu : u < n) (hv : v < n) (x : Fin n → ℚ) :
    rowValue (row n u v) x = x ⟨u, hu⟩ - (if u = v then 0 else x ⟨v, hv⟩) := by
  unfold rowValue
  have he (j : Fin n) :
      (intOf ((row n u v).getD j (0, 0)) : ℚ) * x j =
        (if j = (⟨u, hu⟩ : Fin n) then x j else 0) -
        (if u ≠ v ∧ j = (⟨v, hv⟩ : Fin n) then x j else 0) := by
    have hj : j.val < (row n u v).length := by simp [row]
    rw [List.getD_eq_getElem _ _ hj]
    simp only [row, List.getElem_map, List.getElem_range, Fin.ext_iff]
    by_cases hju : j.val = u
    · by_cases hjv : j.val = v <;> simp_all [coefficient, intOf]
    · by_cases hjv : j.val = v
      · have huv : u ≠ v := fun h => hju (hjv.trans h.symm)
        simp [coefficient, hjv, huv, Ne.symm huv, intOf]
      · simp [coefficient, hju, hjv, intOf]
  rw [Finset.sum_congr rfl (fun j _ => he j), Finset.sum_sub_distrib]
  by_cases h : u = v <;> simp [h]

private theorem impossible_unsatisfied {n : ℕ} (x : Fin n → ℚ) :
    rowValue (impossible n).1 x ≠ intOf (impossible n).2 := by
  have hzero : rowValue (impossible n).1 x = 0 := by
    unfold rowValue
    change ∑ j : Fin n, (intOf ((List.replicate n ((0, 0) : EncInt)).getD j (0, 0)) :
      ℚ) * x j = 0
    simp [intOf]
  rw [hzero]
  norm_num [impossible, intOf]

open Classical in
private def failures {n : ℕ} (x : Fin n → ℚ) (equations : List Equation) : ℕ :=
  (equations.filter fun e => rowValue e.1 x ≠ intOf e.2).length

private abbrev isColor (a : ℚ) : Prop := a = 0 ∨ a = 1 ∨ a = 2

private abbrev isDifference (a : ℚ) : Prop := a = -2 ∨ a = -1 ∨ a = 1 ∨ a = 2

private theorem vertexFailures {n u : ℕ} (hu : u < n) (x : Fin n → ℚ) :
    failures x (vertexBlock n u) = 2 + (if isColor (x ⟨u, hu⟩) then 0 else 1) := by
  classical
  simp only [failures, vertexBlock, List.filter_cons, rowValue_row hu hu,
    ite_true, sub_zero]
  generalize x ⟨u, hu⟩ = a
  by_cases h₀ : a = 0
  · norm_num [h₀, List.filter_nil, intOf, isColor]
  by_cases h₁ : a = 1
  · norm_num [h₁, List.filter_nil, intOf, isColor]
  by_cases h₂ : a = 2
  · norm_num [h₂, List.filter_nil, intOf, isColor]
  norm_num [List.filter_nil, intOf, isColor, h₀, h₁, h₂]

private theorem edgeFailures {n : ℕ} {e : ℕ × ℕ} (hu : e.1 < n) (hv : e.2 < n)
    (hne : e.1 ≠ e.2) (x : Fin n → ℚ) :
    failures x (edgeBlock n e) =
      3 + (if isDifference (x ⟨e.1, hu⟩ - x ⟨e.2, hv⟩) then 0 else 1) := by
  classical
  simp only [failures, edgeBlock, List.filter_cons, rowValue_row hu hv,
    ite_eq_right hne]
  generalize x ⟨e.1, hu⟩ - x ⟨e.2, hv⟩ = a
  by_cases h₁ : a = -2
  · norm_num [h₁, List.filter_nil, intOf, isDifference]
  by_cases h₂ : a = -1
  · norm_num [h₂, List.filter_nil, intOf, isDifference]
  by_cases h₃ : a = 1
  · norm_num [h₃, List.filter_nil, intOf, isDifference]
  by_cases h₄ : a = 2
  · norm_num [h₄, List.filter_nil, intOf, isDifference]
  norm_num [List.filter_nil, intOf, isDifference, h₁, h₂, h₃, h₄]

private theorem failures_append {n : ℕ} (x : Fin n → ℚ) (as bs : List Equation) :
    failures x (as ++ bs) = failures x as + failures x bs := by
  simp [failures]

private theorem failures_flatMap_le_iff {α : Type} {n k : ℕ} (x : Fin n → ℚ)
    (xs : List α) (block : α → List Equation) (valid : α → Prop)
    (hblock : ∀ a ∈ xs, k ≤ failures x (block a) ∧
      (failures x (block a) = k ↔ valid a)) :
    failures x (xs.flatMap block) ≤ k * xs.length ↔ ∀ a ∈ xs, valid a := by
  have lower (ys : List α) (hy : ∀ a ∈ ys, k ≤ failures x (block a)) :
      k * ys.length ≤ failures x (ys.flatMap block) := by
    induction ys with
    | nil => simp [failures]
    | cons a ys ih =>
      have ha := hy a (by simp)
      have ht := ih fun b hb => hy b (by simp [hb])
      simp only [List.flatMap_cons, failures_append, List.length_cons, Nat.mul_succ]
      omega
  induction xs with
  | nil => simp [failures]
  | cons a xs ih =>
    have ha := hblock a (by simp)
    have htail := fun b hb => hblock b (List.mem_cons_of_mem a hb)
    have hl := lower xs fun b hb => (htail b hb).1
    simp only [List.flatMap_cons, failures_append, List.length_cons, Nat.mul_succ,
      List.forall_mem_cons, ← ha.2, ← ih htail]
    omega

private theorem failures_flatMap_lower {α : Type} {n k : ℕ} (x : Fin n → ℚ)
    (xs : List α) (block : α → List Equation) (h : ∀ a ∈ xs, k ≤ failures x (block a)) :
    k * xs.length ≤ failures x (xs.flatMap block) := by
  induction xs with
  | nil => simp [failures]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [List.flatMap_cons, failures_append, List.length_cons, Nat.mul_succ]
    omega

private def colorOf (a : ℚ) : Fin 3 := if a = 0 then 0 else if a = 1 then 1 else 2

private theorem colorOf_value {a : ℚ} (ha : isColor a) : ((colorOf a).val : ℚ) = a := by
  rcases ha with rfl | rfl | rfl <;> norm_num [colorOf]

private theorem feasible_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    UnsatisfyingLinearSubsystemFeasible (instanceOfGraph n es) ↔ ∃ c, ColProper c es := by
  classical
  have constraints (x : Fin n → ℚ) :
      failures x (instanceOfGraph n es).2.1 ≤ (instanceOfGraph n es).2.2 ↔
        (∀ j : Fin n, isColor (x j)) ∧
        ∀ e : ℕ × ℕ, ∀ he : e ∈ es,
          isDifference (x ⟨e.1, (hb e he).1⟩ - x ⟨e.2, (hb e he).2.1⟩) := by
    let vertexValid (u : ℕ) := ∀ hu : u < n, isColor (x ⟨u, hu⟩)
    let edgeValid (e : ℕ × ℕ) := ∀ he : e ∈ es,
      isDifference (x ⟨e.1, (hb e he).1⟩ - x ⟨e.2, (hb e he).2.1⟩)
    have hvertices (u) (hu : u ∈ List.range n) :
        2 ≤ failures x (vertexBlock n u) ∧
          (failures x (vertexBlock n u) = 2 ↔ vertexValid u) := by
      have hu' := List.mem_range.mp hu
      rw [vertexFailures hu']
      by_cases h : isColor (x ⟨u, hu'⟩) <;> simp [h, vertexValid, hu']
    have hedges (e) (he : e ∈ es) :
        3 ≤ failures x (edgeBlock n e) ∧
          (failures x (edgeBlock n e) = 3 ↔ edgeValid e) := by
      obtain ⟨hu, hv, hne⟩ := hb e he
      rw [edgeFailures hu hv hne]
      by_cases h : isDifference (x ⟨e.1, hu⟩ - x ⟨e.2, hv⟩) <;> simp [h, edgeValid, he]
    have hv := failures_flatMap_le_iff x _ _ _ hvertices
    have he := failures_flatMap_le_iff x _ _ _ hedges
    have hvl := failures_flatMap_lower x _ _ fun u hu => (hvertices u hu).1
    have hel := failures_flatMap_lower x _ _ fun e he => (hedges e he).1
    rw [List.length_range] at hv hvl
    have hImpossible : failures x [impossible n] = 1 := by
      simp [failures, impossible_unsatisfied]
    simp only [instanceOfGraph, failures_append, hImpossible]
    have hsplit :
        failures x ((List.range n).flatMap (vertexBlock n)) +
            failures x (es.flatMap (edgeBlock n)) + 1 ≤ 2 * n + 3 * es.length + 1 ↔
          failures x ((List.range n).flatMap (vertexBlock n)) ≤ 2 * n ∧
            failures x (es.flatMap (edgeBlock n)) ≤ 3 * es.length := by omega
    rw [hsplit, hv, he]
    simp only [vertexValid, edgeValid, List.mem_range]
    exact and_congr (⟨fun h j => h j j.isLt j.isLt, fun h u _ hu => h ⟨u, hu⟩⟩)
      ⟨fun h e he => h e he he, fun h e _ he => h e he⟩
  change (∃ x : Fin n → ℚ, failures x _ ≤ _) ↔ _
  constructor
  · rintro ⟨x, hx⟩
    change failures x _ ≤ _ at hx
    obtain ⟨hv, he⟩ := (constraints x).mp hx
    refine ⟨fun j => if hj : j < n then colorOf (x ⟨j, hj⟩) else 0, fun e hem => ?_⟩
    obtain ⟨hu, hw, _⟩ := hb e hem
    simp only [hu, hw, dite_true]
    intro h
    have heq := congrArg (fun c : Fin 3 => (c.val : ℚ)) h
    have huval := colorOf_value (hv ⟨e.1, hu⟩)
    have hwval := colorOf_value (hv ⟨e.2, hw⟩)
    exact (show ¬isDifference (x ⟨e.1, hu⟩ - x ⟨e.2, hw⟩) from by
      rw [← huval, ← hwval, heq]
      norm_num [isDifference]) (he e hem)
  · rintro ⟨c, hc⟩
    let x (j : Fin n) : ℚ := (c j.val).val
    refine ⟨x, (constraints x).mpr ⟨fun j => ?_, fun e he => ?_⟩⟩
    · dsimp [x]
      generalize c j.val = d
      fin_cases d <;> norm_num [isColor]
    · have hn := hc e he
      dsimp [x]
      generalize c e.1 = d at hn ⊢
      generalize c e.2 = f at hn ⊢
      fin_cases d <;> fin_cases f
      all_goals first | exact (hn rfl).elim | norm_num [isDifference]

/- Iteration with a polynomial bound on the intermediate strings -/

private def runSteps (step : Bits → Bits) (s : Bits) : Bits :=
  step^[(bitEncode s).length + 1] s

private theorem polyRunSteps {step : Bits → Bits} (hp : IsPolyTime step) (p : Polynomial ℕ)
    (hsize : ∀ s i, i ≤ (bitEncode s).length + 1 →
      (bitEncode (step^[i] s)).length ≤ p.eval (bitEncode s).length) :
    IsPolyTime (runSteps step) := by
  open Turing Function TM2Iteration TM2Composition Polynomial in
  change Nonempty (TM2ComputableInPolyTime bitEncode bitEncode step) at hp
  change Nonempty (TM2ComputableInPolyTime bitEncode bitEncode (runSteps step))
  obtain ⟨h⟩ := hp
  let g := glue h h
  refine ⟨{ tm := iterTM h.tm g
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := C 4 * Polynomial.X + C 2 + (Polynomial.X + 1) *
              (h.time.comp p + C 4 * p + C 3)
            outputsFun := fun s => Classical.choice ?_ }⟩
  let a := inp h s
  have ha : a.length = (bitEncode s).length := by simp only [a, inp, List.length_map]
  have hcopy := cnt_loop g a h.tm.initialState none (initList h.tm a).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at hcopy
  have hrestore := rst_loop g (a.reverse ++ []) h.tm.initialState none (fun _ => [])
    (a.reverse ++ [])
  have hrestored : (a.reverse ++ []).reverse ++
      (fun _ => ([] : List (TM2Composition.X h.tm))) h.tm.k₀ = a := by simp
  rw [hrestored, update_nil_eq_initList] at hrestore
  obtain ⟨t, ht, hrun⟩ := run_loop h (p.eval (bitEncode s).length)
    (bitEncode s).length s (a.reverse ++ []) (by simpa using ha) (hsize s)
  refine ⟨⟨⟨t + (2 * (a.reverse ++ []).length + 1) + (2 * a.length + 1), ?_⟩, ?_⟩⟩
  · change (flip bind (iterTM h.tm g).step)^[_]
      (some (initList (iterTM h.tm g) a)) =
        some (haltList (iterTM h.tm g) (out h (runSteps step s)))
    rw [initList_iterTM (M := h.tm) g a, haltList_iterTM (M := h.tm) g (out h (runSteps step s))]
    change (flip bind (TM2.step (prog h.tm g)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (prog h.tm g))),
      iterate_add_apply (flip bind (TM2.step (prog h.tm g))), hcopy, hrestore]
    exact hrun
  · simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_comp,
      List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, ha]
    change t ≤ ((bitEncode s).length + 1) *
      (h.time.eval (p.eval (bitEncode s).length) + 4 * p.eval (bitEncode s).length + 3) at ht
    omega

private theorem polyControlledSteps {step : Bits → Bits} (hp : IsPolyTime step)
    (p : Polynomial ℕ)
    (hcontrol : ∀ s, (firstFrame (step s)).length ≤ (firstFrame s).length)
    (hgrowth : ∀ s, (step s).length ≤ s.length + p.eval (firstFrame s).length) :
    IsPolyTime (runSteps step) := by
  have h (s : Bits) (i : ℕ) :
      (firstFrame (step^[i] s)).length ≤ (firstFrame s).length ∧
      (step^[i] s).length ≤ s.length + i * p.eval (firstFrame s).length := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hc := (hcontrol (step^[i] s)).trans ih.1
      have hg := hgrowth (step^[i] s)
      have hm := TM2Composition.eval_mono p ih.1
      rw [Nat.succ_mul]
      exact ⟨hc, by omega⟩
  refine polyRunSteps hp (Polynomial.X + (Polynomial.X + 1) *
    (Polynomial.C 3 * p)) fun s i hi => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  have hs := length_frames s
  have hl : (firstFrame s).length ≤ (bitEncode s).length := by
    rw [length_bitEncode_bits]
    omega
  have hm := Nat.mul_le_mul hi (TM2Composition.eval_mono p hl)
  have hlen := (h s i).2
  simp only [length_bitEncode_bits] at hlen ⊢
  have hh := Nat.mul_le_mul_left 3 (Nat.add_le_add_left hm s.length)
  simp only [length_bitEncode_bits] at hh
  have ha := Nat.mul_le_mul_left 3 hlen
  exact ha.trans (by simpa [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm] using hh)

private theorem polyIdBits : IsPolyTime (id : Bits → Bits) := by
  let step (_ : Unit) (b : Bool) : Unit × Bits := ((), [b])
  have h : scan step (fun _ => []) () = id := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, step, ih]
  exact h ▸ polyScan step (fun _ => []) ()

/- Mapping over frames with a fixed context -/

private def frames (xs : List Bits) : Bits := (xs.map delimit).flatten

private theorem frames_length (xs : List Bits) : xs.length ≤ (frames xs).length :=
  length_le_length_flatten_delimit xs

private def mapState (context remaining output : Bits) : Bits :=
  delimit (delimit context ++ remaining) ++ output

private def mapStep (emit : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame (firstFrame s)
  let xs := afterFrame (firstFrame s)
  if xs.isEmpty then s
  else mapState c (afterFrame xs) (afterFrame s ++ emit (delimit c ++ firstFrame xs))

private def frameFlatMap (emit : Bits → Bits) (input : Bits) : Bits :=
  afterFrame (runSteps (mapStep emit) (delimit input))

private theorem polyMapStep {emit : Bits → Bits} (he : IsPolyTime emit) :
    IsPolyTime (mapStep emit) := by
  have hc := polyFirstFrame.comp polyFirstFrame
  have hx := polyFirstFrame.comp polyAfterFrame
  apply polyIte (hx.comp polyIsEmpty) polyIdBits
  exact polyPack (polyPack hc (hx.comp polyAfterFrame))
    (polyAppend polyAfterFrame ((polyPack hc (hx.comp polyFirstFrame)).comp he))

@[local simp] private theorem firstFrame_single (p : Bits) : firstFrame (delimit p) = p := by
  simpa only [List.append_nil] using firstFrame_delimit p []

@[local simp] private theorem afterFrame_single (p : Bits) : afterFrame (delimit p) = [] := by
  simpa only [List.append_nil] using afterFrame_delimit p []

private theorem afterFrame_shorter {xs : Bits} (h : xs ≠ []) :
    (afterFrame xs).length < xs.length := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons b xs =>
    cases b with
    | false =>
      change (afterFrame (delimit [] ++ xs)).length < xs.length + 1
      rw [afterFrame_delimit]
      omega
    | true =>
      cases xs with
      | nil => decide
      | cons b xs =>
        change (afterFrame xs).length < xs.length + 2
        exact (length_afterFrame_le xs).trans_lt (by omega)

private theorem polyFrameFlatMap {emit : Bits → Bits} (he : IsPolyTime emit) :
    IsPolyTime (frameFlatMap emit) := by
  obtain ⟨p, hp⟩ := he.length_bound
  refine (polyDelimit.comp (polyControlledSteps (polyMapStep he) (p + 3) ?_ ?_)).comp
    polyAfterFrame
  · intro s
    have h := length_frames (firstFrame s)
    simp only [mapStep]
    split
    · exact le_rfl
    · rename_i hne
      have hxs : afterFrame (firstFrame s) ≠ [] := fun h => hne (by simp [h])
      have hx := afterFrame_shorter hxs
      simp only [mapState, firstFrame_delimit, List.length_append, length_delimit]
      omega
  · intro s
    have h := length_frames (firstFrame s)
    have h₀ := length_frames s
    have hx := length_frames (afterFrame (firstFrame s))
    have hp' := hp (delimit (firstFrame (firstFrame s)) ++
      firstFrame (afterFrame (firstFrame s)))
    simp only [mapStep, Polynomial.eval_add, Polynomial.eval_ofNat]
    split
    · omega
    · simp only [mapState, List.length_append, length_delimit]
      have hm' := TM2Composition.eval_mono p (show
          (delimit (firstFrame (firstFrame s)) ++
            firstFrame (afterFrame (firstFrame s))).length ≤ (firstFrame s).length by
        rename_i hne
        have hxs : afterFrame (firstFrame s) ≠ [] := fun h => hne (by simp [h])
        have hpos := afterFrame_shorter hxs
        simp only [List.length_append, length_delimit]
        omega)
      omega

private theorem frameFlatMap_frames (emit : Bits → Bits) (c : Bits) (xs : List Bits) :
    frameFlatMap emit (delimit c ++ frames xs) =
      xs.flatMap (fun x => emit (delimit c ++ x)) := by
  have h (k : ℕ) (ys : List Bits) (out : Bits) (hk : ys.length ≤ k) :
      (mapStep emit)^[k] (mapState c (frames ys) out) =
        mapState c [] (out ++ ys.flatMap (fun y => emit (delimit c ++ y))) := by
    induction k generalizing ys out with
    | zero =>
      have : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ys
      simp [frames]
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases ys with
      | nil => simpa [mapStep, mapState, frames] using ih [] out (by simp)
      | cons y ys =>
        have hne : delimit y ≠ [] := by
          cases y <;> simp [delimit]
        simpa [mapStep, mapState, frames, hne, List.append_assoc] using
          ih ys (out ++ emit (delimit c ++ y)) (by simpa using hk)
  have hcount := frames_length xs
  unfold frameFlatMap runSteps
  rw [← List.append_nil (delimit (delimit c ++ frames xs))]
  change afterFrame ((mapStep emit)^[
    (bitEncode (mapState c (frames xs) [])).length + 1] (mapState c (frames xs) [])) = _
  rw [h _ xs [] (by simp only [length_bitEncode_bits, mapState, List.length_append,
    length_delimit, List.length_nil]; omega)]
  simp [mapState]

/- Emitting the rectangular matrix -/

private def unary (n : ℕ) : Bits := List.replicate n true

private theorem flatMap_scan (emit : Bool → Bits) :
    scan (fun (_ : Unit) b => ((), emit b)) (fun _ => []) () = List.flatMap emit := by
  funext xs
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [scan, ih]

private theorem polyFlatMapBits (emit : Bool → Bits) : IsPolyTime (List.flatMap emit) :=
  flatMap_scan emit ▸ polyScan (fun (_ : Unit) b => ((), emit b)) (fun _ => []) ()

private def indexStep (s : Bits) : Bits :=
  let i := firstFrame (firstFrame s)
  let left := afterFrame (firstFrame s)
  if left.tail.tail.isEmpty then s
  else mapState (true :: i) left.tail.tail.tail (afterFrame s ++ delimit i)

private theorem polyIndexStep : IsPolyTime indexStep := by
  have hi := polyFirstFrame.comp polyFirstFrame
  have hl := polyFirstFrame.comp polyAfterFrame
  have ht := (hl.comp polyTail).comp polyTail
  apply polyIte (ht.comp polyIsEmpty) polyIdBits
  exact polyPack (polyPack (polyAppend (polyConst [true]) hi) (ht.comp polyTail))
    (polyAppend polyAfterFrame (hi.comp polyDelimit))

private theorem length_indexStep (s : Bits) :
    (firstFrame (indexStep s)).length ≤ (firstFrame s).length ∧
      (indexStep s).length ≤ s.length + 2 * (firstFrame s).length + 3 := by
  have h := length_frames (firstFrame s)
  have hs := length_frames s
  simp only [indexStep]
  split
  · omega
  · rename_i hne
    have ht : 3 ≤ (afterFrame (firstFrame s)).length := by
      cases he : afterFrame (firstFrame s) with
      | nil => simp [he] at hne
      | cons b bs =>
        cases bs with
        | nil => simp [he] at hne
        | cons c cs => cases cs <;> simp_all
    simp only [mapState, firstFrame_delimit, List.length_append, length_delimit,
      List.length_cons, List.length_tail]
    omega

private def indexInput (x : Bits) : Bits := mapState [] (x.flatMap fun _ => [true, true, true]) []

private def indices (x : Bits) : Bits := afterFrame (runSteps indexStep (indexInput x))

private theorem polyIndices : IsPolyTime indices := by
  have hinit : IsPolyTime indexInput := by
    have h := (polyPack (polyConst []) (polyFlatMapBits fun _ => [true, true, true])).comp
      polyDelimit
    convert h using 1
    funext x
    simp [indexInput, mapState]
  have hp := polyControlledSteps polyIndexStep (Polynomial.C 2 * Polynomial.X + 3)
    (fun s => (length_indexStep s).1) (fun s => by
      simpa [Nat.add_assoc] using (length_indexStep s).2)
  exact (hinit.comp hp).comp polyAfterFrame

private theorem indices_unary (n : ℕ) : indices (unary n) = frames ((List.range n).map unary) := by
  have loop (k i m : ℕ) (out : Bits) (h : m ≤ k) :
      indexStep^[k] (mapState (unary i) (unary (3 * m)) out) =
        mapState (unary (i + m)) []
          (out ++ frames ((List.range' i m).map unary)) := by
    induction k generalizing i m out with
    | zero =>
      have : m = 0 := by omega
      subst m
      simp [unary, frames]
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases m with
      | zero =>
        simpa [indexStep, mapState, unary, frames] using ih i 0 out (by omega)
      | succ m =>
        have hs : unary (3 * (m + 1)) = true :: true :: true :: unary (3 * m) := by
          rw [show 3 * (m + 1) = (3 * m + 1) + 1 + 1 by omega]
          simp [unary, List.replicate_succ]
        have hi : true :: unary i = unary (i + 1) := by simp [unary, List.replicate_succ]
        simpa [indexStep, mapState, hs, hi, frames, List.range'_succ, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm, List.append_assoc] using
            ih (i + 1) m (out ++ delimit (unary i)) (by omega)
  have hdouble : (unary n).flatMap (fun _ => [true, true, true]) = unary (3 * n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 3 * (n + 1) = (3 * n + 1) + 1 + 1 by omega]
      simpa [unary, List.replicate_succ] using congrArg (true :: true :: true :: ·) ih
  unfold indices runSteps indexInput
  rw [hdouble]
  change afterFrame (indexStep^[(bitEncode (mapState (unary 0) (unary (3 * n)) [])).length + 1]
    (mapState (unary 0) (unary (3 * n)) [])) = _
  rw [loop _ 0 n [] (by simp [mapState, unary, length_bitEncode_bits]; omega)]
  simp [mapState, ← List.range_eq_range']

private def lengthEq (a b : Bits) : Bool := decide (a.length = b.length)

private theorem polyLengthEq {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => lengthEq (f s) (g s)) := by
  classical
  have h := ((polyPair hf hg).comp polyLengthLe).combine Bool.and
    ((polyPair hg hf).comp polyLengthLe)
  convert h using 1
  funext s
  apply Bool.eq_iff_iff.mpr
  simp only [lengthEq, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
  omega

private def entryBits (s : Bits) : Bits :=
  let pos := firstFrame (firstFrame s)
  let neg := afterFrame (firstFrame s)
  let col := afterFrame s
  if lengthEq pos col then delimit (bitEncode ((1, 0) : EncInt))
  else if lengthEq neg col then delimit (bitEncode ((0, 1) : EncInt))
  else delimit (bitEncode ((0, 0) : EncInt))

private theorem polyEntryBits : IsPolyTime entryBits :=
  polyIte (polyLengthEq (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
    (polyConst (delimit (bitEncode ((1, 0) : EncInt))))
    (polyIte (polyLengthEq (polyFirstFrame.comp polyAfterFrame) polyAfterFrame)
      (polyConst (delimit (bitEncode ((0, 1) : EncInt))))
      (polyConst (delimit (bitEncode ((0, 0) : EncInt)))))

private def rowBits (descriptor cols : Bits) : Bits :=
  frameFlatMap entryBits (delimit descriptor ++ cols)

private theorem polyRowBits {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => rowBits (f s) (g s)) :=
  (polyPack hf hg).comp (polyFrameFlatMap polyEntryBits)

private theorem rowBits_unary (n u v : ℕ) :
    rowBits (delimit (unary u) ++ unary v) (indices (unary n)) = bitEncode (row n u v) := by
  rw [rowBits, indices_unary, frameFlatMap_frames]
  change _ = frames (((List.range n).map (coefficient u v)).map bitEncode)
  simp only [frames, List.map_map, ← List.flatMap_def, List.flatMap_map]
  congr 1
  funext j
  simp only [Function.comp_apply, entryBits, firstFrame_delimit, afterFrame_delimit, lengthEq,
    unary, List.length_replicate]
  by_cases hju : j = u
  · subst j
    simp [coefficient]
  · by_cases hjv : j = v
    · subst j
      simp [coefficient, hju, Ne.symm hju]
    · simp [coefficient, hju, hjv, Ne.symm hju, Ne.symm hjv]

private def blockBits (rhs : List EncInt) (a : Bits) : Bits :=
  rhs.flatMap fun b => delimit (delimit a ++ bitEncode b)

private theorem polyBlockBits (rhs : List EncInt) : IsPolyTime (blockBits rhs) := by
  induction rhs with
  | nil => exact polyConst []
  | cons b rhs ih =>
    exact polyAppend ((polyPack polyIdBits (polyConst (bitEncode b))).comp polyDelimit) ih

private def vertexBits (s : Bits) : Bits :=
  blockBits [(0, 0), (1, 0), (2, 0)]
    (rowBits (delimit (afterFrame s) ++ afterFrame s) (firstFrame s))

private def edgeBits (s : Bits) : Bits :=
  blockBits [(0, 2), (0, 1), (1, 0), (2, 0)] (rowBits (afterFrame s) (firstFrame s))

private theorem polyVertexBits : IsPolyTime vertexBits :=
  (polyRowBits (polyPack polyAfterFrame polyAfterFrame) polyFirstFrame).comp (polyBlockBits _)

private theorem polyEdgeBits : IsPolyTime edgeBits :=
  (polyRowBits polyAfterFrame polyFirstFrame).comp (polyBlockBits _)

private theorem vertexBits_unary (n u : ℕ) :
    vertexBits (delimit (indices (unary n)) ++ unary u) = bitEncode (vertexBlock n u) := by
  simp only [vertexBits, firstFrame_delimit, afterFrame_delimit, rowBits_unary]
  rfl

private theorem edgeBits_unary (n u v : ℕ) :
    edgeBits (delimit (indices (unary n)) ++ (delimit (unary u) ++ unary v)) =
      bitEncode (edgeBlock n (u, v)) := by
  simp only [edgeBits, firstFrame_delimit, afterFrame_delimit, rowBits_unary]
  rfl


/- Encoding graph instances and the violation budget -/

private def edgePayload (e : ℕ × ℕ) : Bits := delimit (unary e.1) ++ unary e.2

private def graphStep : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [true, true])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, true])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, true])
  | some true, false => (some false, [false])

private def packedGraph : Bits → Bits := scan graphStep (fun _ => []) none

private theorem scan_unary {Q : Type} (step : Q → Bool → Q × Bits) (q : Q)
    (em : Bits) (h : step q true = (q, em)) (n : ℕ) (rest : Bits) :
    scan step (fun _ => []) q (unary n ++ rest) =
      (List.replicate n em).flatten ++ scan step (fun _ => []) q rest := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change scan step (fun _ => []) q (true :: (unary n ++ rest)) = _
    rw [scan, h, ih]
    simp [List.replicate_succ, List.append_assoc]

private theorem delimit_unary (n : ℕ) :
    delimit (unary n) = (List.replicate n [true, true]).flatten ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true :: true :: delimit (unary n) = _
    rw [ih]
    rfl

private theorem delimit_edgePayload (u v : ℕ) :
    delimit (edgePayload (u, v)) =
      (List.replicate u [true, true, true, true]).flatten ++ [true, false] ++
        (List.replicate v [true, true]).flatten ++ [false] := by
  induction u with
  | zero =>
    change true :: false :: delimit (unary v) = _
    rw [delimit_unary]
    rfl
  | succ u ih =>
    change true :: true :: true :: true :: delimit (edgePayload (u, v)) = _
    rw [ih]
    rfl

private theorem packedGraph_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    packedGraph (encodeE n es) = delimit (unary n) ++ frames (es.map edgePayload) := by
  let edgeCode (e : ℕ × ℕ) : Bits := unary e.1 ++ false :: (unary e.2 ++ [false])
  have h (ys : List (ℕ × ℕ)) :
      scan graphStep (fun _ => []) (some false) (ys.flatMap edgeCode) =
        frames (ys.map edgePayload) := by
    induction ys with
    | nil => rfl
    | cons e ys ih =>
      simp only [List.flatMap_cons, edgeCode, List.append_assoc, List.cons_append]
      rw [scan_unary graphStep (some false) _ rfl]
      simp only [scan, graphStep]
      rw [scan_unary graphStep (some true) _ rfl]
      change _ = delimit (edgePayload e) ++ frames (ys.map edgePayload)
      rw [show delimit (edgePayload e) = _ from delimit_edgePayload e.1 e.2]
      simp only [scan, graphStep, List.append_assoc, List.cons_append, List.nil_append]
      rw [show scan graphStep (fun _ => []) (some false)
        (ys.flatMap (fun e => unary e.1 ++ false :: (unary e.2 ++ [false]))) =
          frames (ys.map edgePayload) from ih]
  change scan graphStep (fun _ => []) none (unary n ++ false :: es.flatMap edgeCode) = _
  rw [scan_unary graphStep none _ rfl, delimit_unary]
  simp [scan, graphStep, h, List.append_assoc]

private theorem polyFramedLength : IsPolyTime (fun x : Bits => delimit (bitEncode x.length)) := by
  open Cslib.Complexity Cslib.Complexity.Karp in
  open Cslib.Complexity.PolynomialEncoding Turing Function TM2Program in
  let c := UnaryNat.component true
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
  intro x
  let s := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨out, hr, ho, _⟩ := UnaryNat.run_framed x.length [] false s
    (by simp [s, cnt]) (by simp [s]) (by simp [s]) (by simp [s])
  exact ⟨false, out, by simpa [c, s, UnaryNat.component] using hr,
    by change out .O = List.map id _; simpa using ho⟩

private def zeroRowBits (x : Bits) : Bits :=
  x.flatMap fun _ => delimit (bitEncode ((0, 0) : EncInt))

private def matrixBits (s : Bits) : Bits :=
  let cols := indices (firstFrame s)
  (frameFlatMap vertexBits (delimit cols ++ cols) ++
    frameFlatMap edgeBits (delimit cols ++ afterFrame s)) ++
      blockBits [(1, 0)] (zeroRowBits (firstFrame s))

private theorem polyMatrixBits : IsPolyTime matrixBits := by
  have hc := polyFirstFrame.comp polyIndices
  have hvMap := polyFrameFlatMap (emit := vertexBits) polyVertexBits
  have heMap := polyFrameFlatMap (emit := edgeBits) polyEdgeBits
  have hv := (polyPack hc hc).comp hvMap
  have he := (polyPack hc polyAfterFrame).comp heMap
  have hzMap : IsPolyTime zeroRowBits :=
    polyFlatMapBits fun _ => delimit (bitEncode ((0, 0) : EncInt))
  have hz := (polyFirstFrame.comp hzMap).comp (polyBlockBits [(1, 0)])
  have transfer (f : Bits → Bits) (hf : IsPolyTime f) (h : ∀ s, f s = matrixBits s) :
      IsPolyTime matrixBits :=
    (funext h) ▸ hf
  exact transfer _ (polyAppend (polyAppend hv he) hz) fun s => by
    simp only [Function.comp_apply, matrixBits]

private theorem bitEncode_list_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change frames ((xs ++ ys).map bitEncode) = frames (xs.map bitEncode) ++
    frames (ys.map bitEncode)
  simp [frames]

private theorem bitEncode_list_flatMap {α β : Type} [BitstringEncoding β] (xs : List α)
    (f : α → List β) : bitEncode (xs.flatMap f) = xs.flatMap (fun x => bitEncode (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [bitEncode_list_append, ih]

set_option maxHeartbeats 800000 in
-- Rewriting the frames exposes the three lists of equations and their nested encodings.
private theorem matrixBits_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    matrixBits (delimit (unary n) ++ frames (es.map edgePayload)) =
      bitEncode (instanceOfGraph n es).2.1 := by
  have hz : blockBits [(1, 0)] (zeroRowBits (unary n)) = bitEncode [impossible n] := by
    have hh : zeroRowBits (unary n) = bitEncode (List.replicate n ((0, 0) : EncInt)) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ]
        change delimit (bitEncode ((0, 0) : EncInt)) ++ zeroRowBits (unary n) = _
        rw [ih]
        rfl
    rw [hh]
    rfl
  simp only [matrixBits, firstFrame_delimit, afterFrame_delimit, instanceOfGraph, hz,
    bitEncode_list_append, bitEncode_list_flatMap]
  have hv : frameFlatMap vertexBits (delimit (indices (unary n)) ++ indices (unary n)) =
      (List.range n).flatMap (fun u => bitEncode (vertexBlock n u)) := by
    conv_lhs => arg 2; rw [indices_unary]
    rw [frameFlatMap_frames, List.flatMap_map]
    have hh (u : ℕ) : vertexBits
        (delimit (frames ((List.range n).map unary)) ++ unary u) =
        bitEncode (vertexBlock n u) := by
      rw [← indices_unary]
      exact vertexBits_unary n u
    simp only [hh]
  rw [hv, frameFlatMap_frames, List.flatMap_map]
  have he (e : ℕ × ℕ) :
      edgeBits (delimit (indices (unary n)) ++ edgePayload e) =
        bitEncode (edgeBlock n e) := edgeBits_unary n e.1 e.2
  simp only [he]

private def budgetUnary (s : Bits) : Bits :=
  firstFrame s ++ firstFrame s ++ marks [true, true, true] (afterFrame s) ++ [true]

private theorem polyBudgetUnary : IsPolyTime budgetUnary :=
  polyAppend (polyAppend (polyAppend polyFirstFrame polyFirstFrame)
    (polyAfterFrame.comp (polyBlocks _ _ _))) (polyConst [true])

private theorem budgetUnary_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    (budgetUnary (delimit (unary n) ++ frames (es.map edgePayload))).length =
      2 * n + 3 * es.length + 1 := by
  have h (k : ℕ) : ((List.replicate k [true, true, true]).flatten : Bits).length = 3 * k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]; omega
  simp only [budgetUnary, firstFrame_delimit, afterFrame_delimit, frames, marks_frames,
    List.length_map, List.length_append, h, unary, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

private def matrixEncode (s : Bits) : Bits :=
  delimit (bitEncode (firstFrame s).length) ++
    (delimit (matrixBits s) ++ bitEncode (budgetUnary s).length)

private theorem polyMatrixEncode : IsPolyTime matrixEncode := by
  have hraw : IsPolyTime (fun x : Bits => bitEncode x.length) := by
    convert polyFramedLength.comp polyFirstFrame using 1
    funext x
    simp
  exact polyAppend (polyFirstFrame.comp polyFramedLength)
    (polyPack polyMatrixBits (polyBudgetUnary.comp hraw))

private theorem matrixEncode_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    matrixEncode (packedGraph (encodeE n es)) = bitEncode (instanceOfGraph n es) := by
  rw [packedGraph_encodeE, matrixEncode, firstFrame_delimit,
    matrixBits_graph, budgetUnary_graph]
  simp only [unary, List.length_replicate]
  rfl

private def reduce (x : Bits) : Bits := matrixEncode (packedGraph (reduceCol x))

private theorem polyReduce : IsPolyTime reduce := by
  have hp : IsPolyTime packedGraph := by
    unfold packedGraph
    exact polyScan graphStep (fun _ => []) none
  have h := (isPolyTime_reduceCol.comp hp).comp polyMatrixEncode
  exact h

end Helpers

open Cslib.Complexity.Karp in
/-- **SAT reduces to UNSATISFYING LINEAR SUBSYSTEM.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM UNSATISFYING LINEAR SUBSYSTEM;
Amaldi and Kann (1995). -/
public theorem satDec_polyManyOneRed_unsatisfyingLinearSubsystem :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unsatisfyingLinearSubsystemDec
    := by
  refine ⟨reduce, polyReduce, fun x => ?_⟩
  unfold reduce
  obtain ⟨n, es, hs, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, hs, matrixEncode_graph]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  simp only [unsatisfyingLinearSubsystemDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, graphInstance_wellFormed, true_and, feasible_iff hb,
    colorable_iff_exists_colProper hb]
  exact ⟨And.right, fun h => ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, h⟩⟩

end MetaMathlibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystem
