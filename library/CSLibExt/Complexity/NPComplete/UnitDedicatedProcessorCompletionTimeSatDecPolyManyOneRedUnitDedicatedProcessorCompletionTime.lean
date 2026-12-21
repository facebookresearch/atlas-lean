/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTimeDefs
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin

/-!
# SAT reduces to dedicated-processor scheduling with a total completion time bound

`satDec_polyManyOneRed_unitDedicatedProcessorCompletionTime` first applies the existing
SAT → 3-COLORING reduction (`reduceCol`), then assigns three jobs to each vertex of the graph. A private processor forces them to occupy distinct slots. The budget forces each
triple to use exactly the first three slots. One job per vertex also uses the processors
of its incident edges, so its slot gives a proper color.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTime

open UnitDedicatedProcessorMakespan (UnitDedicatedProcessorInstance WellFormed)

section Helpers

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Function

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

section Machine

open Turing StateTransition TM2Composition TM2Iteration

-- Use the iteration machine with a polynomial bound on intermediate strings.
private theorem boundedIter {f : Bits → Bits} (hf : IsPolyTime f) (p : Polynomial ℕ)
    (hp : ∀ b : Bits, ∀ i ≤ (bitEncode b).length + 1,
      (bitEncode (f^[i] b)).length ≤ p.eval (bitEncode b).length) :
    IsPolyTime (fun b => f^[(bitEncode b).length + 1] b) := by
  obtain ⟨h⟩ := hf
  refine ⟨{ tm := iterTM h.tm (glue h h)
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
              (h.time.comp p + Polynomial.C 4 * p + Polynomial.C 3)
            outputsFun := fun b => Classical.choice ?_ }⟩
  let N := (bitEncode b).length
  let φ := glue h h
  have hN : (inp h b).length = N := by simp [inp, N, bitEncode]
  have h₁ := cnt_loop φ (inp h b) h.tm.initialState none (initList h.tm (inp h b)).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at h₁
  have h₂ := rst_loop φ ((inp h b).reverse ++ []) h.tm.initialState none (fun _ => [])
    ((inp h b).reverse ++ [])
  have ht : ((inp h b).reverse ++ []).reverse ++ (fun _ => ([] : List (X h.tm))) h.tm.k₀ =
      inp h b := by simp
  rw [ht, update_nil_eq_initList] at h₂
  obtain ⟨s, hs, h₃⟩ := run_loop h (p.eval N) N b ((inp h b).reverse ++ [])
    (by simp [hN]) (hp b)
  refine ⟨⟨⟨s + (2 * ((inp h b).reverse ++ []).length + 1) + (2 * (inp h b).length + 1),
    ?_⟩, ?_⟩⟩
  · change (flip bind (iterTM h.tm φ).step)^[_] (some (initList (iterTM h.tm φ) (inp h b))) =
      some (haltList (iterTM h.tm φ) (out h (f^[N + 1] b)))
    rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog h.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (prog h.tm φ)))]
    erw [h₁, h₂]
    exact h₃
  · simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    unfold N bitEncode at *
    omega

end Machine

open Computability Turing MetaMathlibExt.TM2Program Cslib.Complexity in
private theorem polyFramedLength : IsPolyTime (fun x : Bits => delimit (encodeNat x.length)) := by
  let c := PolynomialEncoding.UnaryNat.component true
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_framed x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨false, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private def state (r c a : Bits) := delimit r ++ (delimit c ++ a)

private def step (next emit : Bits → Bits) (s : Bits) : Bits :=
  let r := firstFrame s
  let c := firstFrame (afterFrame s)
  let a := afterFrame (afterFrame s)
  if r.isEmpty then s else state (next r) c (a ++ emit (delimit r ++ c))

private def loop (next emit : Bits → Bits) (r c : Bits) : Bits :=
  let s := state r c []
  afterFrame (afterFrame ((step next emit)^[(bitEncode s).length + 1] s))

private theorem polyLoop {next emit r c : Bits → Bits} (hn : IsPolyTime next)
    (hl : ∀ s, (next s).length ≤ s.length) (he : IsPolyTime emit)
    (hr : IsPolyTime r) (hc : IsPolyTime c) :
    IsPolyTime (fun x => loop next emit (r x) (c x)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hstep : IsPolyTime (step next emit) :=
    polyIte (F.comp polyIsEmpty) polyId (polyPack (F.comp hn) (polyPack (A.comp F)
      (polyAppend (A.comp A) ((polyPack F (A.comp F)).comp he))))
  obtain ⟨q, hq⟩ := he.length_bound
  let p : Polynomial ℕ := Polynomial.X + 1
  have hi := boundedIter hstep (Polynomial.C 3 * (Polynomial.X +
    p * (q.comp p + Polynomial.C 2))) (by
    intro b i hi
    let N := (bitEncode b).length
    have hb : b.length ≤ N := by rw [show N = 3 * b.length from length_bitEncode_bits b]; omega
    have aux (j : ℕ) :
        let s := (step next emit)^[j] b
        2 * (firstFrame s).length + (firstFrame (afterFrame s)).length ≤ N ∧
        s.length ≤ N + j * (q.eval (N + 1) + 2) := by
      induction j with
      | zero =>
        have := length_frames b
        have := length_frames (afterFrame b)
        simp only [iterate_zero_apply, Nat.zero_mul, Nat.add_zero]
        constructor <;> omega
      | succ j ih =>
        rw [iterate_succ_apply']
        generalize (step next emit)^[j] b = s at *
        have h := hl (firstFrame s)
        have h₁ := length_frames s
        have h₂ := length_frames (afterFrame s)
        have ho := (hq (delimit (firstFrame s) ++ firstFrame (afterFrame s))).trans
          (TM2Composition.eval_mono q (b := N + 1) (by
            rw [List.length_append, length_delimit]
            omega))
        simp only [step, Nat.succ_mul]
        split
        · constructor <;> omega
        · simp only [state, firstFrame_delimit, afterFrame_delimit, List.length_append,
            length_delimit]
          constructor <;> omega
    have h := (aux i).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) N)
    simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_one]
    rw [length_bitEncode_bits ((step next emit)^[i] b)]
    exact Nat.mul_le_mul_left 3 h)
  exact ((polyPack hr (polyPack hc (polyConst []))).comp hi).comp (A.comp A)

private theorem loopSpec {α : Type} (next emit : Bits → Bits) (c : Bits)
    (input output : List α → Bits) (hn : input [] = []) (ho : output [] = [])
    (hs : ∀ x xs, input (x :: xs) ≠ [] ∧ next (input (x :: xs)) = input xs ∧
      output (x :: xs) = emit (delimit (input (x :: xs)) ++ c) ++ output xs)
    (xs : List α) (hlen : xs.length ≤ (input xs).length) :
    loop next emit (input xs) c = output xs := by
  have aux (ys : List α) (a : Bits) (i : ℕ) (hi : ys.length ≤ i) :
      (step next emit)^[i] (state (input ys) c a) = state [] c (a ++ output ys) := by
    induction ys generalizing a i with
    | nil =>
      rw [hn, ho, List.append_nil]
      exact iterate_fixed (by simp [step, state]) i
    | cons y ys ih =>
      obtain ⟨hp, hq, hr⟩ := hs y ys
      cases i with
      | zero => simp at hi
      | succ i =>
        rw [iterate_succ_apply, hr, ← List.append_assoc, ← ih _ i (by simpa using hi)]
        simp [step, state, hp, hq]
  dsimp only [loop]
  rw [aux xs [] _ (by
    simp only [length_bitEncode_bits, state, List.length_append, length_delimit]
    omega)]
  simp [state]

private theorem polyLength : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  have h := polyFramedLength.comp polyFirstFrame
  have he (x : Bits) : firstFrame (delimit x) = x := by
    simpa using firstFrame_delimit x []
  simpa only [comp_def, he, BinaryNatEncoding.bitEncode_nat] using h

private theorem polyLenEq {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide ((f x).length = (g x).length)) := by
  have he (n : ℕ) : Computability.decodeNat (bitEncode n) = n := by
    exact Option.some.inj (bitDecode_bitEncode n)
  simpa only [comp_def, he] using polyNatEq (hf.comp polyLength) (hg.comp polyLength)

private abbrev Edges := List (ℕ × ℕ)

private def unary (n : ℕ) := List.replicate n true

private def frames : Edges → Bits
  | [] => []
  | (u, v) :: es => delimit (unary u) ++ (delimit (unary v) ++ frames es)

private def trans := scan (fun (_ : Unit) b =>
  ((), if b then [true, true] else [false])) (fun _ => []) ()

private theorem trans_one (n : ℕ) (r : Bits) :
    trans (unary n ++ false :: r) = delimit (unary n) ++ trans r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true :: true :: trans (unary n ++ false :: r) =
      true :: true :: (delimit (unary n) ++ trans r)
    rw [ih]

private theorem trans_graph (n : ℕ) (es : Edges) :
    trans (encodeE n es) = delimit (unary n) ++ frames es := by
  have aux : trans (edgeBits es) = frames es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      have h : edgeBits ((u, v) :: es) =
          unary u ++ false :: (unary v ++ false :: edgeBits es) := by
        simp [unary, edgeBits, List.append_assoc]
      rw [h, trans_one, trans_one, ih, frames]
  rw [encodeE_eq, ← aux]
  exact trans_one n _

private theorem frames_len (es : Edges) : es.length ≤ (frames es).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    cases e
    simp only [frames, List.length_append, List.length_cons]
    simp only [length_delimit]
    omega

-- Even processor numbers identify edge occurrences by the length of the remaining input.
private def incident (i : ℕ) : Edges → List ℕ
  | [] => []
  | (u, v) :: es =>
    (if i = u ∨ i = v then [2 * (frames es).length] else []) ++ incident i es

private def skipEdge (s : Bits) := afterFrame (afterFrame s)

private def edgeOut (s : Bits) : Bits :=
  let r := firstFrame s
  let c := afterFrame s
  if decide (c.length = (firstFrame r).length) ||
      decide (c.length = (firstFrame (afterFrame r)).length) then
    delimit (bitEncode (skipEdge r ++ skipEdge r).length)
  else []

private theorem polyEdge : IsPolyTime edgeOut := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have D := F.comp (A.comp A)
  exact polyIte (IsPolyTime.combine Bool.or (polyLenEq A (F.comp F))
    (polyLenEq A (F.comp (A.comp F)))) ((polyAppend D D).comp polyFramedLength) (polyConst [])

private def edgeList (r c : Bits) := loop skipEdge edgeOut r c

private theorem edgeList_eq (es : Edges) (i : ℕ) :
    edgeList (frames es) (unary i) = bitEncode (incident i es) := by
  refine loopSpec skipEdge edgeOut (unary i) frames (fun l => bitEncode (incident i l))
    rfl rfl ?_ es (frames_len es)
  rintro ⟨u, v⟩ l
  refine ⟨List.ne_nil_of_length_pos (by simp [frames]), ?_, ?_⟩
  · simp [skipEdge, frames]
  · simp only [incident, edgeOut, frames, afterFrame_delimit, firstFrame_delimit,
      skipEdge, List.length_append, ← two_mul, unary, List.length_replicate,
      Bool.or_eq_true, decide_eq_true_eq]
    split <;> rfl

private def jobs (es : Edges) : ℕ → List (List ℕ)
  | 0 => []
  | i + 1 =>
    ((2 * i + 1) :: incident i es) :: [2 * i + 1] :: [2 * i + 1] :: jobs es i

private def row (s : Bits) : Bits :=
  let i := (firstFrame s).tail
  let p := delimit (bitEncode (i ++ i ++ [true]).length)
  delimit (p ++ edgeList (afterFrame s) i) ++ (delimit p ++ delimit p)

private theorem polyRow : IsPolyTime row := by
  have A := polyAfterFrame
  have I := polyFirstFrame.comp polyTail
  have P := (polyAppend (polyAppend I I) (polyConst [true])).comp polyFramedLength
  have E := polyLoop (A.comp A)
    (fun s => (length_afterFrame_le _).trans (length_afterFrame_le s)) polyEdge A I
  exact polyPack (polyAppend P E) (polyPack P (P.comp polyDelimit))

private theorem rows_eq (es : Edges) (n : ℕ) :
    loop List.tail row (unary n) (frames es) = bitEncode (jobs es n) := by
  have h := loopSpec List.tail row (frames es) (fun l : List Unit => unary l.length)
    (fun l => bitEncode (jobs es l.length)) rfl rfl (by
      intro x xs
      refine ⟨by simp [unary, List.replicate_succ], by simp [unary, List.replicate_succ], ?_⟩
      have ht : (unary (xs.length + 1)).tail = unary xs.length := by
        simp [unary, List.replicate_succ]
      have hl : (unary xs.length ++ unary xs.length ++ [true]).length =
          2 * xs.length + 1 := by simp [unary, two_mul]
      simp only [List.length_cons, row, firstFrame_delimit, afterFrame_delimit, ht,
        edgeList_eq, jobs, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
      rw [hl, List.append_assoc, List.append_assoc]
      simp only [show bitEncode ([] : List ℕ) = [] from rfl, List.append_nil])
    (List.replicate n ()) (by simp [unary])
  simpa only [List.length_replicate] using h

private def target (n : ℕ) (es : Edges) : UnitDedicatedProcessorInstance :=
  (2 * (n + (frames es).length) + 1, jobs es n, 6 * n)

private def write (s : Bits) : Bits :=
  let v := true :: firstFrame s
  let e := afterFrame s
  let w := v ++ e
  let d := v ++ v
  delimit (bitEncode (w ++ w ++ [true]).length) ++
    (delimit (loop List.tail row v e) ++ bitEncode (d ++ d ++ d).length)

private theorem polyWrite : IsPolyTime write := by
  have V := polyAppend (polyConst [true]) polyFirstFrame
  have W := polyAppend V polyAfterFrame
  have D := polyAppend V V
  have J := polyLoop polyTail (fun x => by simp) polyRow V polyAfterFrame
  exact polyAppend ((polyAppend (polyAppend W W) (polyConst [true])).comp polyFramedLength)
    (polyPack J ((polyAppend (polyAppend D D) D).comp polyLength))

private theorem write_eq (n : ℕ) (es : Edges) :
    write (trans (encodeE n es)) = bitEncode (target (n + 1) es) := by
  have hv : true :: unary n = unary (n + 1) := by simp [unary, List.replicate_succ]
  simp only [trans_graph, write, firstFrame_delimit, afterFrame_delimit, hv, rows_eq,
    List.length_append, List.length_singleton, show (unary (n + 1)).length = n + 1 by
      simp [unary]]
  rw [← two_mul, show n + 1 + (n + 1) + (n + 1 + (n + 1)) +
    (n + 1 + (n + 1)) = 6 * (n + 1) by omega]
  rfl

private def share (a b : List ℕ) := ∃ k ∈ a, k ∈ b

private theorem incident_info (es : Edges) (i : ℕ) :
    (incident i es).Nodup ∧ ∀ k ∈ incident i es, ∃ m < (frames es).length, k = 2 * m := by
  induction es with
  | nil => simp [incident]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have h : (frames es).length < (frames ((u, v) :: es)).length := by
      simp only [frames, List.length_append, length_delimit]
      omega
    rw [incident]
    split
    · rw [List.singleton_append, List.nodup_cons]
      refine ⟨⟨fun hk => ?_, ih.1⟩, ?_⟩
      · obtain ⟨m, hm, he⟩ := ih.2 _ hk
        omega
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨_, h, rfl⟩
        · obtain ⟨m, hm, he⟩ := ih.2 _ hk
          exact ⟨m, hm.trans h, he⟩
    · refine ⟨ih.1, fun k hk => ?_⟩
      obtain ⟨m, hm, he⟩ := ih.2 _ hk
      exact ⟨m, hm.trans h, he⟩

private theorem odd_free (es : Edges) (i j : ℕ) : 2 * i + 1 ∉ incident j es := by
  intro hk
  obtain ⟨m, _, he⟩ := (incident_info es j).2 _ hk
  omega

private def mainJob (es : Edges) (i : ℕ) := (2 * i + 1) :: incident i es

private theorem well (es : Edges) (n : ℕ) (hn : 0 < n) : WellFormed (target n es) := by
  unfold WellFormed target
  refine ⟨Nat.succ_pos _, ?_, Nat.mul_pos (by decide) hn⟩
  suffices ∀ m ≤ n, ∀ f ∈ jobs es m, f ≠ [] ∧ f.Nodup ∧
      ∀ k ∈ f, k < 2 * (n + (frames es).length) + 1 from this n le_rfl
  intro m
  induction m with
  | zero => simp [jobs]
  | succ m ih =>
    intro hm f hf
    simp only [jobs, List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | hf
    · refine ⟨by simp, List.nodup_cons.mpr ⟨odd_free _ _ _, (incident_info es m).1⟩, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · omega
      obtain ⟨a, ha, he⟩ := (incident_info es m).2 _ hk
      omega
    · simp; omega
    · simp; omega
    · exact ih (by omega) f hf

private theorem edge_share {es : Edges} {u v : ℕ} (h : (u, v) ∈ es) :
    share (mainJob es u) (mainJob es v) := by
  suffices share (incident u es) (incident v es) by
    obtain ⟨k, hu, hv⟩ := this
    exact ⟨k, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
  induction es with
  | nil => simp at h
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact ⟨2 * (frames es).length, by simp [incident], by simp [incident]⟩
    · obtain ⟨k, hu, hv⟩ := ih h
      exact ⟨k, by rw [incident]; exact List.mem_append_right _ hu,
        by rw [incident]; exact List.mem_append_right _ hv⟩

private theorem proper_sep {es : Edges} {c : ℕ → Fin 3} (hc : ColProper c es)
    {i j : ℕ} (hij : i ≠ j) (hs : share (mainJob es i) (mainJob es j)) : c i ≠ c j := by
  obtain ⟨k, hi, hj⟩ := hs
  simp only [mainJob, List.mem_cons] at hi hj
  rcases hi with rfl | hi
  · rcases hj with h | h
    · omega
    · exact (odd_free _ _ _ h).elim
  rcases hj with rfl | hj
  · exact (odd_free _ _ _ hi).elim
  induction es with
  | nil => simp [incident] at hi
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have h := hc (u, v) (by simp)
    change c u ≠ c v at h
    simp only [incident, List.mem_append] at hi hj
    by_cases hk : k = 2 * (frames es).length
    · have fresh (t : ℕ) : k ∉ incident t es := by
        intro hm
        obtain ⟨a, ha, he⟩ := (incident_info es t).2 _ hm
        omega
      have hu := hi.resolve_right (fresh i)
      have hv := hj.resolve_right (fresh j)
      split at hu <;> [skip; simp at hu]
      split at hv <;> [skip; simp at hv]
      grind
    · apply ih (fun e he => hc e (List.mem_cons_of_mem _ he))
      · exact hi.resolve_left (by split <;> simp [hk])
      · exact hj.resolve_left (by split <;> simp [hk])

-- The predicate P records restrictions imposed by jobs already assigned a slot.
private abbrev Allow := List ℕ → ℕ → Prop

private def extend (P : Allow) (a : List ℕ) (t : ℕ) : Allow :=
  fun b u => P b u ∧ (share a b → t ≠ u)

private def fits (P : Allow) (l : List (List ℕ)) (k : ℕ) :=
  ∃ s : Fin l.length → ℕ, (∑ j, (s j + 1)) = k ∧
    (∀ j, P (l.get j) (s j)) ∧
    ∀ j j', j ≠ j' → share (l.get j) (l.get j') → s j ≠ s j'

private theorem fits_cons (P : Allow) (a : List ℕ) (l : List (List ℕ)) (k : ℕ) :
    fits P (a :: l) k ↔ ∃ t r, P a t ∧ k = t + 1 + r ∧ fits (extend P a t) l r := by
  constructor
  · rintro ⟨s, rfl, hp, hd⟩
    refine ⟨s 0, _, hp 0, Fin.sum_univ_succ _, fun j => s j.succ, rfl, ?_, ?_⟩
    · exact fun j => ⟨hp j.succ, hd 0 j.succ (Fin.succ_ne_zero _).symm⟩
    · exact fun j j' h => hd j.succ j'.succ (fun e => h (Fin.succ_injective _ e))
  · rintro ⟨t, r, ht, rfl, s, rfl, hp, hd⟩
    refine ⟨Fin.cons t s, ?_, ?_, ?_⟩
    · simp [Fin.sum_univ_succ]
    · intro j
      cases j using Fin.cases with
      | zero => exact ht
      | succ i => simpa using (hp i).1
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp
      · rename_i j
        intro _
        simpa using (hp j).2
      · rename_i i
        intro _ h
        obtain ⟨m, hm, hm'⟩ := h
        have h' : share a (l.get i) := ⟨m, hm', hm⟩
        simpa using ((hp i).2 h').symm
      · rename_i i j
        simpa using hd i j

private def singletonJob (i : ℕ) := [2 * i + 1]

private theorem overlap (es : Edges) (i : ℕ) : share (mainJob es i) (singletonJob i) :=
  ⟨_, List.mem_cons_self, List.mem_cons_self⟩

private theorem dummy_overlap (i : ℕ) : share (singletonJob i) (singletonJob i) :=
  ⟨_, List.mem_cons_self, List.mem_cons_self⟩

private theorem slots (a : Fin 3) : ∃ b d : ℕ, a.val ≠ b ∧ a.val ≠ d ∧ b ≠ d ∧
    a.val + b + d = 3 := by
  by_cases h : a.val = 0
  · exact ⟨1, 2, by omega⟩
  by_cases h' : a.val = 1
  · exact ⟨0, 2, by omega⟩
  exact ⟨0, 1, by omega⟩

private theorem build_schedule {es : Edges} {c : ℕ → Fin 3} (hc : ColProper c es)
    (n : ℕ) (P : Allow) (hp : ∀ i < n, P (mainJob es i) (c i).val)
    (hd : ∀ i < n, ∀ t, P (singletonJob i) t) :
    fits P (jobs es n) (6 * n) := by
  induction n generalizing P with
  | zero =>
    exact ⟨fun _ => 0, Finset.sum_eq_zero (fun i _ => Fin.elim0 i),
      by simp [jobs], by simp [jobs]⟩
  | succ n ih =>
    obtain ⟨b, d, hb, hd', hbd, hs⟩ := slots (c n)
    change fits P (mainJob es n :: singletonJob n :: singletonJob n :: jobs es n) _
    rw [fits_cons]
    refine ⟨(c n).val, b + 1 + (d + 1 + 6 * n), hp n (by omega), by omega, ?_⟩
    rw [fits_cons]
    refine ⟨b, d + 1 + 6 * n, ⟨hd n (by omega) _, fun _ => hb⟩, rfl, ?_⟩
    rw [fits_cons]
    refine ⟨d, 6 * n, ⟨⟨hd n (by omega) _, fun _ => hd'⟩, fun _ => hbd⟩, rfl, ?_⟩
    apply ih
    · intro i hi
      have hn : ¬share (singletonJob n) (mainJob es i) := by
        simp [share, singletonJob, mainJob, odd_free]
        omega
      exact ⟨⟨⟨hp i (by omega), fun h e => proper_sep hc hi.ne' h (Fin.ext e)⟩,
        fun h => (hn h).elim⟩, fun h => (hn h).elim⟩
    · intro i hi t
      have hn : ¬share (singletonJob n) (singletonJob i) := by
        simp [share, singletonJob]
        omega
      have hm : ¬share (mainJob es n) (singletonJob i) := by
        simp [share, mainJob, singletonJob, odd_free]
        omega
      exact ⟨⟨⟨hd i (by omega) t, fun h => (hm h).elim⟩,
        fun h => (hn h).elim⟩, fun h => (hn h).elim⟩

private theorem read_schedule (es : Edges) (n k : ℕ) (P : Allow)
    (h : fits P (jobs es n) k) (hk : k ≤ 6 * n) :
    k = 6 * n ∧ ∃ c : ℕ → Fin 3, (∀ i < n, P (mainJob es i) (c i).val) ∧
      ∀ i < n, ∀ j < i, share (mainJob es i) (mainJob es j) → c i ≠ c j := by
  induction n generalizing P k with
  | zero => exact ⟨by omega, fun _ => 0, by simp, by simp⟩
  | succ n ih =>
    change fits P (mainJob es n :: singletonJob n :: singletonJob n :: jobs es n) k at h
    rw [fits_cons] at h
    obtain ⟨a, r, ha, hr, h⟩ := h
    rw [fits_cons] at h
    obtain ⟨b, q, hb, hq, h⟩ := h
    rw [fits_cons] at h
    obtain ⟨d, p, hd, hp, h⟩ := h
    have hab := hb.2 (overlap es n)
    have had := hd.1.2 (overlap es n)
    have hbd := hd.2 (dummy_overlap n)
    have hl : 3 ≤ a + b + d := by omega
    obtain ⟨he, c, hc, hs⟩ := ih p _ h (by omega)
    let z : Fin 3 := ⟨a, by omega⟩
    refine ⟨by omega, fun i => if i = n then z else c i, ?_, ?_⟩
    · intro i hi
      dsimp only
      split
      · subst i
        exact ha
      · exact (hc i (by omega)).1.1.1
    · intro i hi j hj hshare
      dsimp only
      rw [ite_eq_right (show j ≠ n by omega)]
      split
      · subst i
        exact fun e => (hc j hj).1.1.2 hshare (congrArg Fin.val e)
      · exact hs i (by omega) j hj hshare

private theorem feasible_iff (n : ℕ) (es : Edges)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    UnitDedicatedProcessorCompletionTimeFeasible (target (n + 1) es) ↔
      ∃ c, ColProper c es := by
  constructor
  · rintro ⟨s, hk, hd⟩
    have h : fits (fun _ _ => True) (jobs es (n + 1)) (∑ j, (s j + 1)) := by
      refine ⟨s, rfl, fun _ => trivial, fun i j hij hs => ?_⟩
      have := hd i j hij hs
      omega
    obtain ⟨_, c, _, hc⟩ := read_schedule es (n + 1) _ _ h hk
    refine ⟨c, ?_⟩
    rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, hne⟩ := hb (u, v) he
    change c u ≠ c v
    have hs := edge_share he
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨m, hm, hm'⟩ := hs
      exact (hc v (Nat.lt_succ_of_lt hv) u hlt ⟨m, hm', hm⟩).symm
    · exact hc u (Nat.lt_succ_of_lt hu) v hgt hs
  · rintro ⟨c, hc⟩
    obtain ⟨s, hk, _, hd⟩ := build_schedule hc (n + 1) (fun _ _ => True)
      (by simp) (by simp)
    refine ⟨s, hk.le, fun i j hij hs => ?_⟩
    have := hd i j hij hs
    omega

private theorem correct (n : ℕ) (es : Edges)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      unitDedicatedProcessorCompletionTimeDec (write (trans (encodeE n es))) := by
  classical
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, write_eq]
  simp only [and_iff_right hr, unitDedicatedProcessorCompletionTimeDec, bitDecode_bitEncode,
    decide_eq_true_eq, well es (n + 1) (Nat.succ_pos _), true_and, feasible_iff n es hb,
    colorable_iff_exists_colProper hb]

end Helpers

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan

/-- **SAT reduces to UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with total completion time bound
(`P|fixⱼ, pⱼ = 1|∑ Cⱼ`).** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Hoogeveen, van de Velde and Veltman (1994), Theorem 3.5. -/
public theorem satDec_polyManyOneRed_unitDedicatedProcessorCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitDedicatedProcessorCompletionTimeDec
    := by
  have ht : MetaMathlibExt.ComplexityTheory.IsPolyTime trans := polyScan _ _ _
  refine ⟨write ∘ trans ∘ reduceCol, (isPolyTime_reduceCol.comp ht).comp polyWrite, ?_⟩
  intro x
  apply (satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, reduceCol, hd, toCol]
    apply correct
    intro e he
    exact (colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  | none =>
    simp only [Function.comp_apply, reduceCol, hd, noCol]
    apply correct
    decide

end MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTime
