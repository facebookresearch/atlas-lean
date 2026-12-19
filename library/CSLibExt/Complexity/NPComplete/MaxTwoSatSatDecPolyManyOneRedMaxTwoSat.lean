/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaxTwoSatDefs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to MAXIMUM 2-SATISFIABILITY

`satDec_polyManyOneRed_maxTwoSat` factors through three-coloring. Each edge rewards
nonempty sets of colors at both endpoints and penalizes shared colors.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxTwoSat

section Helpers

open Cslib.Complexity.Karp Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Edge := ℕ × ℕ
private abbrev Slot := Bool × Fin 3
private abbrev Pattern := List (List (Slot × Bool))

private def localClauses (b : Bool) : Pattern :=
  [[((b, 0), true)], [((b, 1), true)], [((b, 2), true)],
   [((b, 0), false), ((b, 1), false)],
   [((b, 0), false), ((b, 2), false)],
   [((b, 1), false), ((b, 2), false)]]

private def shared : Pattern :=
  [[((false, 0), false), ((true, 0), false)],
   [((false, 1), false), ((true, 1), false)],
   [((false, 2), false), ((true, 2), false)]]

private def pattern : Pattern := localClauses false ++ localClauses true ++ shared

private def idx (u : ℕ) (i : Fin 3) := 8 * u + 4 + i.val

private def slot (e : Edge) (s : Slot) := idx (if s.1 then e.2 else e.1) s.2

private def gadget (e : Edge) : CNF :=
  pattern.map fun c => c.map fun l => (slot e l.1, l.2)

private def instanceOf (n : ℕ) (es : List Edge) : MaxTwoSatInstance :=
  (8 * n + 7, es.flatMap gadget, 11 * es.length)

private theorem wellFormed (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (instanceOf n es) := by
  intro c hc
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  have h : ∀ q ∈ pattern, q.length ≤ 2 := by decide
  refine ⟨by simpa using h p hp, ?_⟩
  intro l hl
  obtain ⟨⟨⟨b, i⟩, a⟩, _, rfl⟩ := List.mem_map.mp hl
  have := hb e he
  cases b <;> simp only [instanceOf, slot, idx, Bool.false_eq_true, ↓reduceIte] <;> omega

private def hit (v : ℕ → Bool) (c : CNFClause) :=
  c.any fun l => v l.1 == l.2

private theorem hit_iff (v : ℕ → Bool) (c : CNFClause) :
    hit v c = true ↔ c.Satisfies v := by simp [hit]

private def score (v : ℕ → Bool) (f : CNF) := (f.filter (hit v)).length

private theorem score_append (v : ℕ → Bool) (f g : CNF) :
    score v (f ++ g) = score v f + score v g := by simp [score]

private theorem score_cons (v : ℕ → Bool) (c : CNFClause) (f : CNF) :
    score v (c :: f) = (hit v c).toNat + score v f := by
  unfold score
  rw [List.filter_cons]
  cases hit v c <;> simp [Nat.add_comm]

private def reward (a b c : Bool) : ℕ :=
  a.toNat + b.toNat + c.toNat + (!a || !b).toNat + (!a || !c).toNat + (!b || !c).toNat

private def points (a : Fin 3 → Bool) := reward (a 0) (a 1) (a 2)

private def bonus (a b : Fin 3 → Bool) :=
  (!a 0 || !b 0).toNat + (!a 1 || !b 1).toNat + (!a 2 || !b 2).toNat

private def colors (v : ℕ → Bool) (u : ℕ) (i : Fin 3) := v (idx u i)

private theorem score_gadget (v : ℕ → Bool) (e : Edge) :
    score v (gadget e) = points (colors v e.1) + points (colors v e.2) +
      bonus (colors v e.1) (colors v e.2) := by
  have bt (b : Bool) : (b == true) = b := by cases b <;> rfl
  have bf (b : Bool) : (b == false) = !b := by cases b <;> rfl
  have nil : score v [] = 0 := rfl
  simp only [gadget, pattern, localClauses, shared, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, score_cons, nil, hit, List.any_cons, List.any_nil,
    slot, Bool.false_eq_true, ↓reduceIte, bt, bf, Bool.or_false,
    points, colors, reward, bonus, Nat.add_zero, Nat.add_assoc]

private def pick (a : Fin 3 → Bool) : Fin 3 := if a 0 then 0 else if a 1 then 1 else 2

private theorem reward_spec (a : Fin 3 → Bool) :
    points a ≤ 4 ∧ (points a = 4 → a (pick a) = true) := by
  cases h : a 0 <;> cases k : a 1 <;> cases l : a 2 <;>
    simp [points, reward, pick, h, k, l]

private theorem bonus_spec (a b : Fin 3 → Bool) :
    bonus a b ≤ 3 ∧ (bonus a b = 3 ↔ ∀ i, (!a i || !b i) = true) := by
  have h (x y z : Bool) : x.toNat + y.toNat + z.toNat ≤ 3 ∧
      (x.toNat + y.toNat + z.toNat = 3 ↔ x = true ∧ y = true ∧ z = true) := by
    cases x <;> cases y <;> cases z <;> decide
  unfold bonus
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simpa using h (!a 0 || !b 0) (!a 1 || !b 1) (!a 2 || !b 2)

private theorem edge_bound (v : ℕ → Bool) (e : Edge) :
    score v (gadget e) ≤ 11 ∧ (score v (gadget e) = 11 →
      pick (colors v e.1) ≠ pick (colors v e.2)) := by
  rw [score_gadget]
  obtain ⟨ha, pa⟩ := reward_spec (colors v e.1)
  obtain ⟨hb, pb⟩ := reward_spec (colors v e.2)
  obtain ⟨hc, pc⟩ := bonus_spec (colors v e.1) (colors v e.2)
  refine ⟨by omega, fun h he => ?_⟩
  have hx := pa (by omega)
  rw [he] at hx
  have hy := pb (by omega)
  have hz := pc.mp (by omega) (pick (colors v e.2))
  simp [hx, hy] at hz

private theorem score_bound (v : ℕ → Bool) (es : List Edge) :
    score v (es.flatMap gadget) ≤ 11 * es.length ∧
      (11 * es.length ≤ score v (es.flatMap gadget) →
        ColProper (fun u => pick (colors v u)) es) := by
  induction es with
  | nil => simp [score, ColProper]
  | cons e es ih =>
    rw [List.flatMap_cons, score_append, List.length_cons]
    obtain ⟨hb, hp⟩ := edge_bound v e
    obtain ⟨ht, hi⟩ := ih
    refine ⟨by omega, fun h d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hm
    · exact hp (by omega)
    · exact hi (by omega) d hm

private theorem score_full (v : ℕ → Bool) (es : List Edge) (c : ℕ → Fin 3)
    (hc : ColProper c es)
    (hv : ∀ e ∈ es, ∀ u ∈ [e.1, e.2], colors v u = fun i => decide (c u = i)) :
    score v (es.flatMap gadget) = 11 * es.length := by
  have one (j : Fin 3) : points (fun i => decide (j = i)) = 4 := by
    fin_cases j <;> decide
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := hv e List.mem_cons_self
    have hn := hc e List.mem_cons_self
    have ht := ih (fun d hd => hc d (List.mem_cons_of_mem _ hd))
      (fun d hd => hv d (List.mem_cons_of_mem _ hd))
    rw [List.flatMap_cons, score_append, ht, score_gadget, he e.1 (by simp), he e.2 (by simp),
      one, one, List.length_cons]
    have h : bonus (fun i => decide (c e.1 = i)) (fun i => decide (c e.2 = i)) = 3 := by
      apply (bonus_spec _ _).2.mpr
      intro i
      by_cases hi : c e.1 = i
      · simp [hi, show c e.2 ≠ i from fun eq => hn (hi.trans eq.symm)]
      · simp [hi]
    rw [h]
    omega

private theorem feasible (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    MaxTwoSatFeasible (instanceOf n es) ↔ ∃ c, ColProper c es := by
  constructor
  · rintro ⟨a, _, s, hs, hk, hall⟩
    let v := fun x => a.getD x false
    have hf : s.filter (hit v) = s :=
      List.filter_eq_self.mpr fun d hd => (hit_iff v d).mpr (hall d hd)
    refine ⟨_, (score_bound v es).2 (hk.trans ?_)⟩
    simpa only [hf, score, instanceOf] using (hs.filter (hit v)).length_le
  · rintro ⟨c, hc⟩
    let a := (List.range (8 * n + 7)).map fun x => decide ((c (x / 8)).val = x % 8 - 4)
    let v := fun x => a.getD x false
    refine ⟨a, by simp [a, instanceOf], (es.flatMap gadget).filter (hit v),
      List.filter_sublist, ?_, fun d hd => (hit_iff v d).mp (List.mem_filter.mp hd).2⟩
    apply le_of_eq
    symm
    apply score_full v es c hc
    intro e he u hu
    have := hb e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    funext i
    have lt : idx u i < 8 * n + 7 := by unfold idx; omega
    have div : idx u i / 8 = u := by unfold idx; omega
    have mod : idx u i % 8 - 4 = i.val := by unfold idx; omega
    simp [colors, v, a, List.getD, lt, div, mod, Fin.val_inj]

private abbrev Word := List Bool

private theorem polySelf : IsPolyTime (fun x : Word => x) := by
  have h := polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
  convert h using 1
  funext x
  induction x with
  | nil => rfl
  | cons b x ih => simp [scan, ← ih]

private def frames {α : Type} (f : α → Word) (xs : List α) : Word :=
  xs.flatMap fun x => delimit (f x)

private theorem polyFrames {α : Type} (f : α → Word → Word)
    (hf : ∀ a, IsPolyTime (f a)) (xs : List α) :
    IsPolyTime (fun x => frames (fun a => f a x) xs) := by
  induction xs with
  | nil => exact polyConst []
  | cons a xs ih => exact polyPack (hf a) ih

private theorem frames_map {α β : Type} [BitstringEncoding β] (f : α → Word) (g : α → β)
    (h : ∀ a, f a = bitEncode (g a)) (xs : List α) :
    frames f xs = bitEncode (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change delimit (f a) ++ frames f xs = delimit (bitEncode (g a)) ++ bitEncode (xs.map g)
    rw [h, ih]

private theorem frames_length {α : Type} (f : α → Word) (xs : List α) (k : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ k) :
    (frames f xs).length ≤ xs.length * (2 * k + 1) := by
  induction xs with
  | nil => simp [frames]
  | cons a xs ih =>
    change (delimit (f a) ++ frames f xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul xs.length]
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

private def tag (i : Fin 3) : Word := [decide (i = 1), decide (i = 2), true]

private theorem idx_code (u : ℕ) (i : Fin 3) :
    bitEncode (idx u i) = tag i ++ bitEncode u := by
  have a : idx u 0 = 2 * (2 * (2 * u + 1)) := by simp [idx]; omega
  have b : idx u 1 = 2 * (2 * (2 * u + 1)) + 1 := by simp [idx]; omega
  have c : idx u 2 = 2 * (2 * (2 * u + 1) + 1) := by simp [idx]; omega
  fin_cases i
  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, a]
    simp [tag, Emit3.encodeNat_bit0, Emit3.encodeNat_bit1]
  · change bitEncode (idx u 1) = _
    rw [b]
    simp [tag, Emit3.encodeNat_bit0, Emit3.encodeNat_bit1]
  · change bitEncode (idx u 2) = _
    rw [c]
    simp [tag, Emit3.encodeNat_bit0, Emit3.encodeNat_bit1]

private def endpoint (b : Bool) (x : Word) :=
  firstFrame (if b then afterFrame x else x)

private def literalBits (l : Slot × Bool) (x : Word) :=
  delimit (tag l.1.2 ++ endpoint l.1.1 x) ++ [l.2]

private def emit (x : Word) :=
  frames (fun c => frames (fun l => literalBits l x) c) pattern

private theorem polyEmit : IsPolyTime emit := by
  have he (b : Bool) : IsPolyTime (endpoint b) := by
    cases b
    · exact polyFirstFrame
    · exact polyAfterFrame.comp polyFirstFrame
  have hl (l : Slot × Bool) : IsPolyTime (literalBits l) :=
    polyPack (polyAppend (polyConst _) (he _)) (polyConst _)
  exact polyFrames (fun c x => frames (fun l => literalBits l x) c)
    (polyFrames literalBits hl) pattern

private def edgeCode (e : Edge) :=
  bitEncode (e.1, e.2, cspEdgeRel e.1 e.2)

private theorem emit_edge (e : Edge) : emit (edgeCode e) = bitEncode (gadget e) := by
  apply frames_map
  intro c
  apply frames_map
  rintro ⟨⟨b, i⟩, p⟩
  have h : endpoint b (edgeCode e) = bitEncode (if b then e.2 else e.1) := by
    change endpoint b (delimit (bitEncode e.1) ++
      (delimit (bitEncode e.2) ++ bitEncode (cspEdgeRel e.1 e.2))) = _
    cases b <;> simp [endpoint]
  change delimit (tag i ++ endpoint b (edgeCode e)) ++ [p] =
    delimit (bitEncode (idx (if b then e.2 else e.1) i)) ++ [p]
  rw [h, idx_code]

private theorem emit_length (x : Word) : (emit x).length ≤ 240 * x.length + 1100 := by
  have hl (l : Slot × Bool) : (literalBits l x).length ≤ 2 * x.length + 8 := by
    have he : (endpoint l.1.1 x).length ≤ x.length := by
      unfold endpoint
      split <;> have := length_frames x <;> have := length_frames (afterFrame x) <;> omega
    simp only [literalBits, List.length_append, length_delimit, tag, List.length_cons,
      List.length_nil]
    omega
  have h : ∀ c ∈ pattern, c.length ≤ 2 := by decide
  refine (frames_length _ pattern (2 * (2 * (2 * x.length + 8) + 1)) ?_).trans ?_
  · intro c hc
    exact (frames_length _ c _ (fun l _ => hl l)).trans (Nat.mul_le_mul_right _ (h c hc))
  · rw [show pattern.length = 15 from rfl]
    omega

-- Padding the unprocessed frames pays for copying each endpoint into several clauses.
private def pad : ℕ → Word → Word
  | 0, x => x
  | k + 1, x => delimit (pad k x)

private def peel : ℕ → Word → Word
  | 0, x => x
  | k + 1, x => peel k (firstFrame x)

private theorem polyPad (k : ℕ) : IsPolyTime (pad k) := by
  induction k with
  | zero => exact polySelf
  | succ k ih => exact ih.comp polyDelimit

private theorem polyPeel (k : ℕ) : IsPolyTime (peel k) := by
  induction k with
  | zero => exact polySelf
  | succ k ih => exact polyFirstFrame.comp ih

private theorem peel_pad (k : ℕ) (x : Word) : peel k (pad k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := firstFrame_delimit (pad k x) []
    rw [List.append_nil] at h
    rw [pad, peel, h, ih]

private theorem pad_length (k : ℕ) (x : Word) :
    (pad k x).length + 1 = 2 ^ k * (x.length + 1) := by
  induction k with
  | zero => simp [pad]
  | succ k ih =>
    rw [pad, length_delimit, pow_succ', Nat.mul_assoc, ← ih]
    omega

private theorem peel_length (k : ℕ) (x : Word) :
    2 ^ k * (peel k x).length ≤ x.length := by
  induction k generalizing x with
  | zero => simp [peel]
  | succ k ih =>
    rw [peel, pow_succ', Nat.mul_assoc]
    have := ih (firstFrame x)
    have := length_frames x
    omega

private def state (xs acc : Word) := delimit (pad 6 xs) ++ acc

private def todo (s : Word) := peel 6 (firstFrame s)

private def step (s : Word) :=
  if (todo s).isEmpty then s
  else state (afterFrame (todo s)) (afterFrame s ++ emit (firstFrame (todo s)))

private theorem polyStep : IsPolyTime step := by
  have ht : IsPolyTime todo := polyFirstFrame.comp (polyPeel 6)
  exact polyIte (ht.comp polyIsEmpty) polySelf
    (polyPack ((ht.comp polyAfterFrame).comp (polyPad 6))
      (polyAppend polyAfterFrame ((ht.comp polyFirstFrame).comp polyEmit)))

private theorem state_length (xs acc : Word) :
    (state xs acc).length + 1 = 128 * (xs.length + 1) + acc.length := by
  rw [state, List.length_append, length_delimit]
  have h := pad_length 6 xs
  rw [show (2 : ℕ) ^ 6 = 64 from rfl] at h
  omega

private theorem step_length (s : Word) :
    (bitEncode (step s)).length ≤ (bitEncode s).length + 3700 := by
  rw [length_bitEncode_bits, length_bitEncode_bits, step]
  split
  · omega
  · have h := peel_length 6 (firstFrame s)
    change 64 * (todo s).length ≤ _ at h
    have := length_frames s
    have := length_frames (todo s)
    have := emit_length (firstFrame (todo s))
    have hs := state_length (afterFrame (todo s)) (afterFrame s ++ emit (firstFrame (todo s)))
    rw [List.length_append] at hs
    omega

private def run (x : Word) :=
  afterFrame (step^[(bitEncode (state x [])).length + 1] (state x []))

private theorem polyRun : IsPolyTime run :=
  ((polyPack (polyPad 6) (polyConst [])).comp
    (polyStep.iterate 3700 step_length)).comp polyAfterFrame

private theorem encode_append (f g : CNF) :
    bitEncode (f ++ g) = bitEncode f ++ bitEncode g := by
  change (((f ++ g).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl

private theorem step_iterate (es : List Edge) (acc : Word) (m : ℕ) (hm : es.length ≤ m) :
    step^[m] (state (frames edgeCode es) acc) =
      state [] (acc ++ bitEncode (es.flatMap gadget)) := by
  induction es generalizing acc m with
  | nil =>
    have hs : step (state [] acc) = state [] acc := by
      simp [step, todo, state, peel_pad]
    change step^[m] (state [] acc) = state [] (acc ++ [])
    rw [List.append_nil, Function.iterate_fixed hs]
  | cons e es ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      have hs : step (state (frames edgeCode (e :: es)) acc) =
          state (frames edgeCode es) (acc ++ bitEncode (gadget e)) := by
        change step (state (delimit (edgeCode e) ++ frames edgeCode es) acc) = _
        have hn : (delimit (edgeCode e) ++ frames edgeCode es).isEmpty = false := by
          cases edgeCode e <;> rfl
        simp only [step, todo, state, firstFrame_delimit, afterFrame_delimit, peel_pad, hn,
          Bool.false_eq_true, ↓reduceIte, emit_edge]
      rw [Function.iterate_succ_apply, hs, ih _ m (by simpa using hm),
        List.flatMap_cons, encode_append, List.append_assoc]

private theorem run_edges (es : List Edge) :
    run (frames edgeCode es) = bitEncode (es.flatMap gadget) := by
  have h : es.length ≤ (frames edgeCode es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      change (e :: es).length ≤ (delimit (edgeCode e) ++ frames edgeCode es).length
      rw [List.length_cons, List.length_append, length_delimit]
      omega
  unfold run
  rw [step_iterate, state, afterFrame_delimit, List.nil_append]
  rw [length_bitEncode_bits]
  have := state_length (frames edgeCode es) []
  omega

private def graphFrames (x : Word) := afterFrame (reduceCsp x)

private theorem polyGraphFrames : IsPolyTime graphFrames :=
  isPolyTime_reduceCsp.comp polyAfterFrame

private theorem graphFrames_encode (n : ℕ) (es : List Edge) :
    graphFrames (encodeE n es) = frames edgeCode es := by
  rw [graphFrames, reduceCsp, decodeE_encodeE]
  change afterFrame (delimit (bitEncode (List.replicate n cspColors)) ++
    bitEncode (es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2))) = _
  rw [afterFrame_delimit]
  exact (frames_map edgeCode _ (fun _ => rfl) es).symm

-- A single edge lets us use the binary CSP encoder as a unary-to-binary converter.
private def binary (x : Word) :=
  firstFrame (firstFrame (graphFrames ([false] ++ x ++ [false, false])))

private theorem polyBinary : IsPolyTime binary :=
  (((polyAppend (polyAppend (polyConst [false]) polySelf) (polyConst [false, false])).comp
    polyGraphFrames).comp polyFirstFrame).comp polyFirstFrame

private theorem binary_unary (n : ℕ) :
    binary (List.replicate n true) = bitEncode n := by
  have h : [false] ++ List.replicate n true ++ [false, false] = encodeE 0 [(n, 0)] := by
    simp [encodeE]
  rw [binary, h, graphFrames_encode]
  change firstFrame (firstFrame (delimit (edgeCode (n, 0)) ++ [])) = _
  rw [firstFrame_delimit]
  change firstFrame (delimit (bitEncode n) ++ bitEncode (0, cspEdgeRel n 0)) = _
  rw [firstFrame_delimit]

private def countBits (k : ℕ) := marks (List.replicate k true)

private theorem polyCount (k : ℕ) : IsPolyTime (countBits k) :=
  polyBlocks [] (fun _ => []) (fun _ => List.replicate k true)

private theorem count_list {α : Type} [BitstringEncoding α] (k : ℕ) (xs : List α) :
    countBits k (bitEncode xs) = List.replicate (k * xs.length) true := by
  change marks _ (((xs.map bitEncode).map delimit).flatten) = _
  rw [marks_frames, List.length_map]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ,
      Nat.add_comm, List.replicate_add]

private def translate (x : Word) :=
  delimit (binary (countBits 8 (firstFrame (reduceCsp x)) ++ List.replicate 7 true)) ++
    (delimit (run (graphFrames x)) ++ binary (countBits 11 (graphFrames x)))

private theorem compose {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := hf.comp hg

private theorem polyTranslate : IsPolyTime translate :=
  polyPack (compose (polyAppend (compose (compose isPolyTime_reduceCsp polyFirstFrame)
    (polyCount 8)) (polyConst (List.replicate 7 true))) polyBinary)
    (polyPack (compose polyGraphFrames polyRun)
      (compose (compose polyGraphFrames (polyCount 11)) polyBinary))

private theorem translate_encode (n : ℕ) (es : List Edge) :
    translate (encodeE n es) = bitEncode (instanceOf n es) := by
  have hd : firstFrame (reduceCsp (encodeE n es)) = bitEncode (List.replicate n cspColors) := by
    rw [reduceCsp, decodeE_encodeE]
    change firstFrame (delimit (bitEncode (List.replicate n cspColors)) ++
      bitEncode (cspOfGraph n es).2) = _
    rw [firstFrame_delimit]
  have he : frames edgeCode es =
      bitEncode (es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2)) :=
    frames_map edgeCode _ (fun _ => rfl) es
  rw [translate, hd, count_list, List.length_replicate, ← List.replicate_add, binary_unary,
    graphFrames_encode, run_edges, he, count_list, List.length_map, binary_unary]
  rfl

private theorem translate_correct (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = maxTwoSatDec (translate (encodeE n es)) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, translate_encode]
  simp only [and_iff_right hr, maxTwoSatDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed n es hr, true_and, feasible n es hr, colorable_iff_exists_colProper hb]

end Helpers

open Cslib.Complexity.Karp

/-- **SAT reduces to MAXIMUM 2-SATISFIABILITY.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), MAXIMUM 2-SATISFIABILITY. -/
public theorem satDec_polyManyOneRed_maxTwoSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxTwoSatDec
    := by
  refine ⟨translate ∘ reduceCol, isPolyTime_reduceCol.comp polyTranslate, ?_⟩
  intro x
  apply (satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, reduceCol, hd, toCol]
    apply translate_correct
    intro e he
    exact (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)
  | none =>
    simp only [Function.comp_apply, reduceCol, hd, noCol]
    apply translate_correct
    decide

end MetaMathlibExt.Complexity.NPComplete.MaxTwoSat
