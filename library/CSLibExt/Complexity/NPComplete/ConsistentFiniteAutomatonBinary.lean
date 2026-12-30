/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.InferredAutomatonDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to consistency of binary automata

Use the loop-free graphs produced by `Cslib.Complexity.Karp.reduceCol`. For a graph on `n`
vertices, put `k = 4n + 4`. The unary samples require acceptance at lengths 0, 1, 2 and `k`,
and rejection from 3 through `k - 1`. Thus the first `k` prefixes visit distinct states,
exactly three of which accept. Make the state after `0^(4u) 1` an accepting state: it serves
as the color of vertex `u`. Require the suffix `0^(4v+1) 1` to be accepted from `v`'s color
and rejected from `u`'s for each ordered pair `(u,v)` in the edge list.

Conversely, a coloring gives a DFA on a cycle, with zero advancing one position and one
reading a table. Row `4v` returns the color of `v`; rows `4v+1` through `4v+3` test the
three colors for equality with it. Thus the same suffix works for every incoming edge.
This construction and proof are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConsistentFiniteAutomatonBinary

open MinimumInferredFiniteStateAutomaton BitstringEncoding Cslib.Complexity.Karp

private abbrev Word := List (Fin 2)

private def zeros (i : ℕ) : Word := List.replicate i 0

private def vertex (u : ℕ) : Word := zeros (4 * u) ++ [1]

private def query (v : ℕ) : Word := zeros (4 * v + 1) ++ [1]

private def bound (n : ℕ) := 4 * n + 4

private def positives (n : ℕ) : List Word :=
  [zeros 0, zeros 1, zeros 2, zeros (bound n)] ++
    (List.range n).map vertex ++ (List.range n).map fun v => vertex v ++ query v

private def negatives (n : ℕ) (es : List (ℕ × ℕ)) : List Word :=
  (List.range (4 * n + 1)).map (fun i => zeros (i + 3)) ++
    es.map fun e => vertex e.1 ++ query e.2

private def samples (n : ℕ) (es : List (ℕ × ℕ)) : ConsistentFiniteAutomatonBinaryInstance :=
  ((positives n).map (List.map Fin.val), (negatives n es).map (List.map Fin.val), bound n)

private theorem samples_iff (n : ℕ) (es : List (ℕ × ℕ)) :
    consistentFiniteAutomatonBinaryDec (bitEncode (samples n es)) = true ↔
      ∃ A : DFA (Fin 2) (Fin (bound n)),
        (∀ i < 3, zeros i ∈ A.accepts) ∧ zeros (bound n) ∈ A.accepts ∧
        (∀ v < n, vertex v ∈ A.accepts) ∧ (∀ v < n, vertex v ++ query v ∈ A.accepts) ∧
        (∀ i, 3 ≤ i → i < bound n → zeros i ∉ A.accepts) ∧
        ∀ e ∈ es, vertex e.1 ++ query e.2 ∉ A.accepts := by
  classical
  have valid (xs : List Word) : ∀ w ∈ xs.map (List.map Fin.val), ∀ a ∈ w, a < 2 := by
    intro w hw a ha
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact b.isLt
  have hw : WellFormed (withBinaryAlphabet (samples n es)) :=
    ⟨valid _, valid _, by change 0 < bound n; unfold bound; omega⟩
  have inj : Function.Injective (List.map (@Fin.val 2)) :=
    List.map_injective_iff.mpr Fin.val_injective
  simp only [consistentFiniteAutomatonBinaryDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right hw]
  simp only [MinimumInferredFiniteStateAutomatonFeasible, withBinaryAlphabet, samples,
    List.mem_map_of_injective inj]
  apply exists_congr
  intro A
  simp only [positives, negatives, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨h₀, h₁, h₂, hk⟩, hv⟩, hq⟩, hn, he⟩
    refine ⟨?_, hk, hv, hq, ?_, he⟩
    · intro i hi
      interval_cases i <;> assumption
    · intro i hi hi'
      unfold bound at hi'
      simpa [Nat.sub_add_cancel hi] using hn (i - 3) (by omega)
  · rintro ⟨ha, hk, hv, hq, hn, he⟩
    refine ⟨⟨⟨⟨ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), hk⟩, hv⟩, hq⟩, ?_, he⟩
    intro i hi
    exact hn _ (by omega) (by unfold bound; omega)

/-! ## Recovering a coloring -/

private theorem distinguish {k : ℕ} (A : DFA (Fin 2) (Fin k))
    (ha : ∀ i < 3, zeros i ∈ A.accepts) (hk : zeros k ∈ A.accepts)
    (hn : ∀ i, 3 ≤ i → i < k → zeros i ∉ A.accepts) (hk' : 3 < k) :
    Function.Injective (fun i : Fin k => A.eval (zeros i.val)) := by
  have lt (i j : Fin k) (h : i < j) (he : A.eval (zeros i.val) = A.eval (zeros j.val)) :
      False := by
    have same (d : ℕ) : zeros (i.val + d) ∈ A.accepts ↔ zeros (j.val + d) ∈ A.accepts := by
      have h' := congrArg (fun s => A.evalFrom s (zeros d)) he
      simp only [DFA.eval, ← DFA.evalFrom_of_append, zeros, ← List.replicate_add] at h'
      simp only [DFA.mem_accepts, DFA.eval, zeros, h']
    by_cases hj : j.val < 3
    · exact hn _ (by omega) (by omega) ((same (3 - j.val)).mp (ha _ (by omega)))
    by_cases hi : i.val < 3
    · exact hn _ (by omega) j.isLt ((same 0).mp (ha _ hi))
    have ht := (same (k - j.val)).mpr (by rwa [Nat.add_sub_of_le j.isLt.le])
    exact hn _ (by omega) (by omega) ht
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (lt i j h he).elim
  · exact h
  · exact (lt j i h he.symm).elim

private theorem coloring_of_samples {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hs : consistentFiniteAutomatonBinaryDec (bitEncode (samples n es)) = true) :
    ∃ c, ColProper c es := by
  obtain ⟨A, ha, hk, hv, hq, hn, he⟩ := (samples_iff n es).mp hs
  have onto := Finite.surjective_of_injective (distinguish A ha hk hn (by unfold bound; omega))
  have color (u : ℕ) : ∃ i : Fin 3, u < n → A.eval (vertex u) = A.eval (zeros i.val) := by
    by_cases hu : u < n
    · obtain ⟨j, hj⟩ := onto (A.eval (vertex u))
      change A.eval (zeros j.val) = A.eval (vertex u) at hj
      have h : j.val < 3 := by
        by_contra! h
        apply hn j.val h j.isLt
        rw [DFA.mem_accepts, hj]
        exact hv u hu
      exact ⟨⟨j.val, h⟩, fun _ => hj.symm⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose c hc using color
  refine ⟨c, fun e h hsame => he e h ?_⟩
  have heq : A.eval (vertex e.1) = A.eval (vertex e.2) := by
    rw [hc _ (hb e h).1, hc _ (hb e h).2, hsame]
  have ht := hq _ (hb e h).2
  rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at ht ⊢
  exact (congrArg (fun s => A.evalFrom s (query e.2)) heq).symm ▸ ht

/-! ## Realizing a coloring -/

private def table (c : ℕ → Fin 3) (s : ℕ) : ℕ :=
  if s % 4 = 0 then (c (s / 4)).val else if s % 4 = (c (s / 4)).val + 1 then 0 else 3

private def machine (n : ℕ) (c : ℕ → Fin 3) : DFA (Fin 2) (Fin (bound n)) where
  start := ⟨0, by unfold bound; omega⟩
  accept := {s | s.val < 3}
  step s a := if a = 0 then ⟨(s.val + 1) % bound n, Nat.mod_lt _ (by unfold bound; omega)⟩
    else ⟨table c s.val, by unfold table bound; split_ifs <;> omega⟩

private theorem runZeros (n : ℕ) (c : ℕ → Fin 3) (s : Fin (bound n)) (i : ℕ) :
    ((machine n c).evalFrom s (zeros i)).val = (s.val + i) % bound n := by
  induction i generalizing s with
  | zero => exact (Nat.mod_eq_of_lt s.isLt).symm
  | succ i ih =>
    rw [zeros, List.replicate_succ, DFA.evalFrom_cons]
    rw [show List.replicate i (0 : Fin 2) = zeros i from rfl, ih]
    change (((s.val + 1) % bound n) + i) % bound n = _
    rw [Nat.mod_add_mod, Nat.add_right_comm s.val 1, Nat.add_assoc]

private theorem runVertex {n u : ℕ} (c : ℕ → Fin 3) (hu : u < n) :
    ((machine n c).eval (vertex u)).val = (c u).val := by
  rw [vertex, DFA.eval_append_singleton]
  change table c ((machine n c).evalFrom (machine n c).start (zeros (4 * u))).val = _
  rw [runZeros]
  change table c ((0 + 4 * u) % bound n) = _
  rw [Nat.mod_eq_of_lt (by unfold bound; omega)]
  simp [table]

private theorem runQuery {n u v : ℕ} (c : ℕ → Fin 3) (hu : u < n) (hv : v < n) :
    vertex u ++ query v ∈ (machine n c).accepts ↔ c u = c v := by
  rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, query, DFA.evalFrom_append_singleton]
  change table c ((machine n c).evalFrom ((machine n c).eval (vertex u)) (zeros _)).val < 3 ↔ _
  rw [runZeros, runVertex c hu, Nat.mod_eq_of_lt (by unfold bound; omega)]
  have h₁ : ((c u).val + (4 * v + 1)) / 4 = v := by omega
  have h₂ : ((c u).val + (4 * v + 1)) % 4 = (c u).val + 1 := by omega
  simp only [table, h₁, h₂, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_right_cancel_iff]
  by_cases h : (c u).val = (c v).val
  · rw [ite_eq_left h]
    exact iff_of_true (by decide) (Fin.ext h)
  · rw [ite_eq_right h]
    exact iff_of_false (by decide) (fun he => h (congrArg Fin.val he))

private theorem samples_of_coloring {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (c : ℕ → Fin 3) (hc : ColProper c es) :
    consistentFiniteAutomatonBinaryDec (bitEncode (samples n es)) = true := by
  have hz (i : ℕ) : zeros i ∈ (machine n c).accepts ↔ i % bound n < 3 := by
    change ((machine n c).evalFrom (machine n c).start (zeros i)).val < 3 ↔ _
    rw [runZeros]
    simp [machine]
  refine (samples_iff n es).mpr ⟨machine n c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rwa [hz, Nat.mod_eq_of_lt (by unfold bound; omega)]
  · simp [hz]
  · intro u hu
    change ((machine n c).eval (vertex u)).val < 3
    rw [runVertex c hu]
    exact (c u).isLt
  · exact fun u hu => (runQuery c hu hu).mpr rfl
  · intro i hi hi'
    rw [hz, Nat.mod_eq_of_lt hi']
    omega
  · exact fun e he h => hc e he ((runQuery c (hb e he).1 (hb e he).2).mp h)

/-! ## Writing canonical samples in polynomial time -/

open ComplexityTheory Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

private abbrev Bits := List Bool

-- One word in an encoded list of words. Each letter is framed twice.
private def serial (w : Word) : Bits := delimit (bitEncode (w.map Fin.val))

private def zeroBits (i : ℕ) : Bits := (List.replicate i [true, false]).flatten

private def oneBits : Bits := [true, true, true, true, true, false]

private theorem serial_zeros (i : ℕ) (w : Word) :
    serial (zeros i ++ w) = zeroBits i ++ serial w := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [zeros, List.replicate_succ]
    change true :: false :: serial (zeros i ++ w) = _
    rw [ih]
    rfl

private theorem serial_vertex (u : ℕ) :
    serial (vertex u) = zeroBits (4 * u) ++ oneBits ++ [false] := by
  rw [vertex, serial_zeros, List.append_assoc]
  rfl

private theorem serial_edge (u v : ℕ) : serial (vertex u ++ query v) =
    zeroBits (4 * u) ++ (oneBits ++ [true, false]) ++ zeroBits (4 * v) ++ (oneBits ++ [false]) := by
  rw [vertex, query, List.append_assoc, serial_zeros]
  change zeroBits (4 * u) ++ (oneBits ++ serial (zeros (4 * v + 1) ++ [1])) = _
  rw [serial_zeros, show zeroBits (4 * v + 1) = [true, false] ++ zeroBits (4 * v) by rfl]
  simp only [List.append_assoc]
  rfl

private theorem serial_unary (i : ℕ) : serial (zeros i) = zeroBits i ++ [false] := by
  simpa only [List.append_nil, show serial [] = [false] from rfl] using serial_zeros i []

private theorem polyFour (d : ℕ) :
    IsPolyTime (fun x : Bits => List.replicate (4 * x.length + d) false) := by
  convert polySize (Polynomial.C 4 * Polynomial.X + Polynomial.C d) using 2 with x
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_C]

private theorem polyZeros : IsPolyTime (fun x : Bits => zeroBits x.length) := by
  convert polyScan (fun (_ : Unit) (_ : Bool) => ((), [true, false])) (fun _ => []) ()
    using 2 with x
  induction x with
  | nil => rfl
  | cons b x ih => exact congrArg ([true, false] ++ ·) ih

private theorem polyFourZeros : IsPolyTime (fun x : Bits => zeroBits (4 * x.length)) := by
  convert (polyFour 0).comp polyZeros using 2 with x
  simp

private theorem polyConcatRange {f : ℕ → Bits} (hf : IsPolyTime (fun x : Bits => f x.length)) :
    IsPolyTime (fun x : Bits => (List.range x.length).flatMap f) :=
  polyFlatMapRange (f := fun _ => f) (by simpa [PolyCount] using polySize Polynomial.X)
    (polyFirstFrame.comp hf)

private theorem polyPositives :
    IsPolyTime (fun x : Bits => (positives x.length).flatMap serial) := by
  have hk : IsPolyTime (fun x : Bits => serial (zeros (bound x.length))) := by
    convert polyAppend ((polyFour 4).comp polyZeros) (polyConst [false]) using 2 with x
    simp [serial_unary, bound]
  have hv : IsPolyTime (fun x : Bits => serial (vertex x.length)) := by
    simp only [serial_vertex]
    exact polyAppend (polyAppend polyFourZeros (polyConst oneBits)) (polyConst [false])
  have hq : IsPolyTime (fun x : Bits => serial (vertex x.length ++ query x.length)) := by
    simp only [serial_edge]
    exact polyAppend (polyAppend (polyAppend polyFourZeros (polyConst _)) polyFourZeros)
      (polyConst _)
  simp only [positives, List.flatMap_append, List.flatMap_map,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact polyAppend (polyAppend (polyAppend (polyConst _) (polyAppend (polyConst _)
    (polyAppend (polyConst _) hk))) (polyConcatRange (f := fun u => serial (vertex u)) hv))
    (polyConcatRange (f := fun u => serial (vertex u ++ query u)) hq)

private theorem polyUnaryNegatives : IsPolyTime (fun x : Bits =>
    (List.range (4 * x.length + 1)).flatMap fun i => serial (zeros (i + 3))) := by
  have ht : IsPolyTime (fun x : Bits => serial (zeros (x.length + 3))) := by
    simp only [serial_unary]
    convert polyAppend (polyAppend (polyConst (zeroBits 3)) polyZeros) (polyConst [false])
      using 2 with x
    rfl
  convert (polyFour 1).comp (polyConcatRange (f := fun i => serial (zeros (i + 3))) ht)
    using 2 with x
  simp

-- On each pair of unary endpoints, emit one negative sample. The bit of state
-- remembers which endpoint is being read, so the first terminator starts the query.
private def edgeStep (second b : Bool) : Bool × Bits :=
  if b then (second, zeroBits 4)
  else (!second, if second then oneBits ++ [false] else oneBits ++ [true, false])

private theorem scanEndpoint (q : Bool) (u : ℕ) (r : Bits) :
    scan edgeStep (fun _ => []) q (List.replicate u true ++ false :: r) =
      zeroBits (4 * u) ++ (if q then oneBits ++ [false] else oneBits ++ [true, false]) ++
        scan edgeStep (fun _ => []) (!q) r := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [List.replicate_succ, List.cons_append, scan, Nat.mul_succ]
    change zeroBits 4 ++ scan edgeStep (fun _ => []) q _ = _
    rw [ih]
    rfl

private theorem scanEdges (es : List (ℕ × ℕ)) :
    scan edgeStep (fun _ => []) false (edgeBits es) =
      es.flatMap fun e => serial (vertex e.1 ++ query e.2) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : edgeBits (e :: es) = List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ false :: edgeBits es) := by simp [edgeBits, List.append_assoc]
    rw [he, scanEndpoint, Bool.not_false, scanEndpoint, Bool.not_true, ih, List.flatMap_cons,
      serial_edge]
    simp [List.append_assoc]

-- Frame the unary vertex count; copy the edge bits unchanged.
private def splitStep (past b : Bool) : Bool × Bits :=
  if past then (true, [b]) else if b then (false, [true, true]) else (true, [false])

private def splitGraph : Bits → Bits := scan splitStep (fun _ => []) false

private theorem splitGraph_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    splitGraph (encodeE n es) = delimit (List.replicate n true) ++ edgeBits es := by
  have copy (r : Bits) : scan splitStep (fun _ => []) true r = r := by
    induction r with
    | nil => rfl
    | cons b r ih => exact congrArg (b :: ·) ih
  rw [encodeE_eq]
  induction n with
  | zero => exact congrArg (false :: ·) (copy _)
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg ([true, true] ++ ·) ih

private def output (s : Bits) : Bits :=
  let x := firstFrame s
  let ys := (List.range (4 * x.length + 1)).flatMap fun i => serial (zeros (i + 3))
  delimit ((positives x.length).flatMap serial) ++
    (delimit (ys ++ scan edgeStep (fun _ => []) false (afterFrame s)) ++ bitEncode (bound x.length))

private theorem polyOutput : IsPolyTime output := by
  have hk : IsPolyTime (fun x : Bits => bitEncode (bound x.length)) :=
    PolyCount.binary (polyFour 4)
  exact polyPack (polyFirstFrame.comp polyPositives)
    (polyPack (polyAppend (polyFirstFrame.comp polyUnaryNegatives)
      (polyAfterFrame.comp (polyScan edgeStep (fun _ => []) false))) (polyFirstFrame.comp hk))

private theorem output_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    output (splitGraph (encodeE n es)) = bitEncode (samples n es) := by
  have enc (ws : List Word) : bitEncode (ws.map (List.map Fin.val)) = ws.flatMap serial := by
    change (((ws.map (List.map Fin.val)).map bitEncode).map delimit).flatten = _
    simp [List.flatMap_def, Function.comp_def]
    rfl
  change _ = delimit (bitEncode ((positives n).map (List.map Fin.val))) ++
    (delimit (bitEncode ((negatives n es).map (List.map Fin.val))) ++ bitEncode (bound n))
  rw [enc, enc, splitGraph_encodeE]
  simp only [output, firstFrame_delimit, afterFrame_delimit, List.length_replicate, scanEdges,
    negatives, List.flatMap_append, List.flatMap_map]

/-- **SAT reduces to CONSISTENT FINITE AUTOMATON over a binary alphabet.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann (2000), MINIMUM CONSISTENT FINITE
AUTOMATON; Lingg, de Oliveira Oliveira and Wolf (2024). -/
public theorem satDec_polyManyOneRed_consistentFiniteAutomatonBinary :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec consistentFiniteAutomatonBinaryDec := by
  have hp : IsPolyTime splitGraph := polyScan _ _ _
  refine ⟨output ∘ splitGraph ∘ reduceCol, (isPolyTime_reduceCol.comp hp).comp polyOutput, ?_⟩
  intro x
  obtain ⟨n, es, h, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  simp only [Function.comp_apply, satDec_eq_col3Dec_reduceCol, h, output_encodeE]
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb]
  exact ⟨fun ⟨c, hc⟩ => samples_of_coloring hr c hc, coloring_of_samples hr⟩

end MetaMathlibExt.Complexity.NPComplete.ConsistentFiniteAutomatonBinary
