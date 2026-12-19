/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnectedDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnected

open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)

/-!
# SAT reduces to PARTITION INTO CLIQUES on locally connected graphs

`satDec_polyManyOneRed_partitionIntoCliquesLocallyConnected` complements a 3-COLOR instance
and adds two adjacent universal vertices. Either universal vertex can be used as a center
in every neighborhood containing it.
-/

section Helpers

open BitstringEncoding ComplexityTheory Computability Function
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

private def keepEdge (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide (a < b ∧ (a, b) ∉ es ∧ (b, a) ∉ es)

private def edgeRow (m : ℕ) (es : List (ℕ × ℕ)) (a : ℕ) : List (ℕ × ℕ) :=
  ((List.range m).reverse.filter (keepEdge es a)).map (a, ·)

private def outputEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range (n + 2)).reverse.flatMap (edgeRow (n + 2) es)

private def outputInstance (n : ℕ) (es : List (ℕ × ℕ)) : PartitionIntoCliquesInstance :=
  (n + 2, outputEdges n es, 3)

private theorem mem_edgeRow {m a b c : ℕ} {es : List (ℕ × ℕ)} :
    (b, c) ∈ edgeRow m es a ↔ b = a ∧ c < m ∧ keepEdge es a c = true := by
  simp only [edgeRow, List.mem_map, List.mem_filter, List.mem_reverse, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, ⟨hi, hk⟩, he, rfl⟩
    exact ⟨he.symm, hi, hk⟩
  · rintro ⟨rfl, hc, hk⟩
    exact ⟨c, ⟨hc, hk⟩, rfl, rfl⟩

private theorem mem_outputEdges {n a b : ℕ} {es : List (ℕ × ℕ)} :
    (a, b) ∈ outputEdges n es ↔ a < b ∧ b < n + 2 ∧ (a, b) ∉ es ∧ (b, a) ∉ es := by
  simp only [outputEdges, List.mem_flatMap, List.mem_reverse, List.mem_range, mem_edgeRow]
  constructor
  · rintro ⟨i, _, rfl, hb, h⟩
    obtain ⟨hab, h₁, h₂⟩ := of_decide_eq_true h
    exact ⟨hab, hb, h₁, h₂⟩
  · rintro ⟨hab, hb, h₁, h₂⟩
    exact ⟨a, hab.trans hb, rfl, hb, decide_eq_true ⟨hab, h₁, h₂⟩⟩

private theorem outputEdges_nodup (n : ℕ) (es : List (ℕ × ℕ)) :
    (outputEdges n es).Nodup := by
  unfold outputEdges
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => ?_, ?_⟩
  · exact List.Nodup.map (Prod.mk_right_injective i)
      ((List.nodup_reverse.mpr List.nodup_range).filter _)
  · apply ((List.nodup_range).reverse).imp
    intro a b hab c hc hd
    obtain ⟨i, j⟩ := c
    exact hab ((mem_edgeRow.mp hd).1.symm.trans (mem_edgeRow.mp hc).1)

private theorem output_adj {n : ℕ} {es : List (ℕ × ℕ)} (u v : Fin (n + 2)) :
    (Graph (outputInstance n es)).Adj u v ↔
      u ≠ v ∧ ((u : ℕ), (v : ℕ)) ∉ es ∧ ((v : ℕ), (u : ℕ)) ∉ es := by
  change (edgeGraph (n + 2) (outputEdges n es)).Adj u v ↔ _
  rw [edgeGraph, SimpleGraph.fromRel_adj]
  simp only [mem_outputEdges, u.isLt, v.isLt, true_and]
  constructor
  · rintro ⟨hne, h | h⟩ <;> exact ⟨hne, by tauto, by tauto⟩
  · rintro ⟨hne, h₁, h₂⟩
    refine ⟨hne, ?_⟩
    have hv : (u : ℕ) ≠ v := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hv with h | h
    · exact Or.inl ⟨h, h₁, h₂⟩
    · exact Or.inr ⟨h, h₂, h₁⟩

private theorem new_adj {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {u v : Fin (n + 2)}
    (hu : n ≤ (u : ℕ)) (hne : u ≠ v) : (Graph (outputInstance n es)).Adj u v :=
  (output_adj u v).mpr ⟨hne, fun h => (Nat.not_lt_of_ge hu) (hb _ h).1,
    fun h => (Nat.not_lt_of_ge hu) (hb _ h).2⟩

private theorem output_wellFormed {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (outputInstance n es) := by
  have hpos : 0 < (3 : ℕ) := by decide
  have hbound : 3 ≤ n + 2 := by omega
  refine ⟨⟨⟨outputEdges_nodup n es, ?_⟩, hpos, hbound⟩, ?_⟩
  · rintro ⟨a, b⟩ he
    obtain ⟨hab, hb', _, _⟩ := mem_outputEdges.mp he
    exact ⟨hab.trans hb', hb', hab.ne, fun h => hab.not_gt (mem_outputEdges.mp h).1⟩
  · intro v
    change Fin (n + 2) at v
    let a : Fin (n + 2) := ⟨n, by omega⟩
    let b : Fin (n + 2) := ⟨n + 1, by omega⟩
    let c := if v = a then b else a
    have hcv : c ≠ v := by
      by_cases h : v = a
      · subst v
        simpa [c] using (show b ≠ a from fun he => by
          have := congrArg Fin.val he
          change n + 1 = n at this
          omega)
      · simpa [c, h] using Ne.symm h
    have hcn : n ≤ (c : ℕ) := by
      by_cases h : v = a
      · simp [c, h, b]
      · simp [c, h, a]
    have hc : c ∈ (Graph (outputInstance n es)).neighborSet v :=
      (new_adj hb hcn hcv).symm
    have : Nonempty ((Graph (outputInstance n es)).neighborSet v) := ⟨⟨c, hc⟩⟩
    have hr (x : (Graph (outputInstance n es)).neighborSet v) :
        ((Graph (outputInstance n es)).induce
          ((Graph (outputInstance n es)).neighborSet v)).Reachable ⟨c, hc⟩ x := by
      by_cases he : (⟨c, hc⟩ : (Graph (outputInstance n es)).neighborSet v) = x
      · rw [he]
      · exact SimpleGraph.Adj.reachable (new_adj hb hcn (fun h => he (Subtype.ext h)))
    exact ⟨fun x y => (hr x).symm.trans (hr y)⟩

private theorem feasible_iff_colorable (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    PartitionIntoCliquesFeasible (outputInstance n es) ↔ (edgeGraph n es).Colorable 3 := by
  let lift (v : Fin n) : Fin (n + 2) := ⟨v, by have := v.isLt; omega⟩
  constructor
  · rintro ⟨k, hk, c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => Fin.castLE hk (c (lift v))) ?_⟩
    intro u v huv he
    have he' : c (lift u) = c (lift v) :=
      Fin.ext (congrArg (fun t : Fin 3 => t.val) he)
    have hn : lift u ≠ lift v := fun h =>
      huv.ne (Fin.ext (congrArg (fun t : Fin (n + 2) => t.val) h))
    have ha := (output_adj (lift u) (lift v)).mp (hc _ rfl he'.symm hn)
    exact (SimpleGraph.fromRel_adj _ _ _).mp huv |>.2.elim ha.2.1 ha.2.2
  · rintro ⟨c⟩
    let cover (v : Fin (n + 2)) : Fin 3 := if h : (v : ℕ) < n then c ⟨v, h⟩ else 0
    refine ⟨3, le_rfl, cover, fun j u hu v hv hne => ?_⟩
    by_cases hu' : (u : ℕ) < n
    · by_cases hv' : (v : ℕ) < n
      · refine (output_adj u v).mpr ⟨hne, ?_⟩
        have he : c ⟨u, hu'⟩ = c ⟨v, hv'⟩ := by
          change cover u = j at hu
          change cover v = j at hv
          simpa [cover, hu', hv'] using hu.trans hv.symm
        have hd : (⟨(u : ℕ), hu'⟩ : Fin n) ≠ ⟨v, hv'⟩ :=
          fun h => hne (Fin.ext (congrArg (fun t : Fin n => t.val) h))
        have hn := fun h => c.valid ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hd, h⟩) he
        exact ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩
      · exact (new_adj hb (Nat.le_of_not_gt hv') hne.symm).symm
    · exact new_adj hb (Nat.le_of_not_gt hu') hne

private def pack (x y : Bits) : Bits := delimit x ++ y

@[simp] private theorem first_pack (x y : Bits) : firstFrame (pack x y) = x :=
  firstFrame_delimit x y

@[simp] private theorem after_pack (x y : Bits) : afterFrame (pack x y) = y :=
  afterFrame_delimit x y

private def frames (xs : List Bits) : Bits := (xs.map delimit).flatten

private theorem frames_cons (x : Bits) (xs : List Bits) :
    frames (x :: xs) = pack x (frames xs) := rfl

private theorem frames_append (xs ys : List Bits) : frames (xs ++ ys) = frames xs ++ frames ys := by
  simp [frames]

private theorem polyId : IsPolyTime (id : Bits → Bits) := by
  let step (_ : Unit) (b : Bool) := ((), [b])
  have h : scan step (fun _ => []) () = id := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, step, ih]
  rw [← h]
  exact polyScan _ _ _

open Turing TM2Iteration TM2Composition Polynomial in
/-- Reuse the iteration machine with a polynomial bound on its intermediate encodings. -/
private theorem polyIterate {f : Bits → Bits} (hf : IsPolyTime f) (q : Polynomial ℕ)
    (hq : ∀ x i, i ≤ (bitEncode x).length + 1 →
      (bitEncode (f^[i] x)).length ≤ q.eval (bitEncode x).length) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) := by
  obtain ⟨h⟩ := hf
  let φ := glue h h
  refine ⟨{
    tm := iterTM h.tm φ
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := C 4 * Polynomial.X + C 2 + (Polynomial.X + 1) *
      (h.time.comp q + C 4 * q + C 3)
    outputsFun := fun x => Classical.choice ?_ }⟩
  let n := (bitEncode x).length
  have hn : (inp h x).length = n := List.length_map _
  have h₁ := cnt_loop φ (inp h x) h.tm.initialState none (initList h.tm (inp h x)).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at h₁
  have h₂ := rst_loop φ ((inp h x).reverse ++ []) h.tm.initialState none (fun _ => [])
    ((inp h x).reverse ++ [])
  have hrestore : ((inp h x).reverse ++ []).reverse ++
      (fun _ => ([] : List (TM2Composition.X h.tm))) h.tm.k₀ = inp h x := by simp
  rw [hrestore, update_nil_eq_initList] at h₂
  obtain ⟨t, ht, h₃⟩ := run_loop h (q.eval n) n x ((inp h x).reverse ++ [])
    (by simp [hn]) (hq x)
  refine ⟨⟨⟨t + (2 * ((inp h x).reverse ++ []).length + 1) + (2 * (inp h x).length + 1), ?_⟩,
    ?_⟩⟩
  · change (flip bind (iterTM h.tm φ).step)^[_]
        (some (initList (iterTM h.tm φ) (inp h x))) =
      some (haltList (iterTM h.tm φ) (out h (f^[n + 1] x)))
    erw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (TM2Iteration.prog h.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (TM2Iteration.prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (TM2Iteration.prog h.tm φ)))]
    erw [h₁, h₂]
    exact h₃
  · have htime : t + (2 * ((inp h x).reverse ++ []).length + 1) + (2 * (inp h x).length + 1) ≤
        (C 4 * Polynomial.X + C 2 + (Polynomial.X + 1) *
          (h.time.comp q + C 4 * q + C 3)).eval n := by
      simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hn,
        eval_add, eval_mul, eval_C, eval_X, eval_one, eval_comp]
      omega
    exact htime

-- Each step consumes a frame and prepends its output to the accumulator.
private def collectStep (f : Bits → Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let xs := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame s)
  if xs.isEmpty then s else pack c (pack (afterFrame xs) (f c xs ++ acc))

private def collect (f : Bits → Bits → Bits) (c xs : Bits) : Bits :=
  let s := pack c (pack xs [])
  afterFrame (afterFrame ((collectStep f)^[(bitEncode s).length + 1] s))

private theorem polyCollect {f : Bits → Bits → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s))
    {c xs : Bits → Bits} (hc : IsPolyTime c) (hxs : IsPolyTime xs) :
    IsPolyTime fun s => collect f (c s) (xs s) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hxs' := hA.comp hF
  have hf' : IsPolyTime fun s => f (firstFrame s) (firstFrame (afterFrame s)) := by
    simpa [pack, Function.comp_def] using (polyPack hF hxs').comp hf
  have hstep : IsPolyTime (collectStep f) :=
    polyIte (hxs'.comp polyIsEmpty) polyId
      (polyPack hF (polyPack (hxs'.comp hA) (polyAppend hf' (hA.comp hA))))
  let B (n : ℕ) := p.eval (3 * n + 1) + 2
  have hlen (s : Bits) (i : ℕ) :
      let t := (collectStep f)^[i] s
      (firstFrame t).length ≤ s.length ∧
        (firstFrame (afterFrame t)).length ≤ s.length ∧ t.length ≤ s.length + i * B s.length := by
    induction i with
    | zero =>
      have := length_frames s
      have := length_frames (afterFrame s)
      simp only [iterate_zero, id_eq, Nat.zero_mul, Nat.add_zero]
      omega
    | succ i ih =>
      rw [iterate_succ_apply']
      let t := (collectStep f)^[i] s
      obtain ⟨hc', hxs', ht⟩ : (firstFrame t).length ≤ s.length ∧
          (firstFrame (afterFrame t)).length ≤ s.length ∧
          t.length ≤ s.length + i * B s.length := ih
      have harg := hp (pack (firstFrame t) (firstFrame (afterFrame t)))
      simp only [pack, firstFrame_delimit, afterFrame_delimit, List.length_append,
        length_delimit] at harg
      have hout : (f (firstFrame t) (firstFrame (afterFrame t))).length ≤
          p.eval (3 * s.length + 1) :=
        harg.trans (TM2Composition.eval_mono _ (by omega))
      have h₁ := length_frames t
      have h₂ := length_frames (afterFrame t)
      have h₃ := length_afterFrame_le (firstFrame (afterFrame t))
      have hcost : (f (firstFrame t) (firstFrame (afterFrame t))).length + 2 ≤ B s.length :=
        Nat.add_le_add_right hout 2
      change (firstFrame (collectStep f t)).length ≤ s.length ∧
        (firstFrame (afterFrame (collectStep f t))).length ≤ s.length ∧
          (collectStep f t).length ≤ s.length + (i + 1) * B s.length
      have hs : collectStep f t = if (firstFrame (afterFrame t)).isEmpty then t else
          pack (firstFrame t) (pack (afterFrame (firstFrame (afterFrame t)))
            (f (firstFrame t) (firstFrame (afterFrame t)) ++ afterFrame (afterFrame t))) := rfl
      rw [hs, Nat.succ_mul]
      split
      · exact ⟨hc', hxs', by omega⟩
      · simp only [pack, firstFrame_delimit, afterFrame_delimit, List.length_append,
          length_delimit]
        omega
  let q := Polynomial.C 3 * (Polynomial.X + (Polynomial.X + 1) *
    (p.comp (Polynomial.C 3 * Polynomial.X + 1) + Polynomial.C 2))
  have hiter := polyIterate hstep q (fun s i hi => by
    simp only [length_bitEncode_bits] at hi ⊢
    have hs := (hlen s i).2.2
    have hB : B s.length ≤ B (3 * s.length) := by
      exact Nat.add_le_add_right (TM2Composition.eval_mono p (by omega)) 2
    have hm := Nat.mul_le_mul hi hB
    have hsize : ((collectStep f)^[i] s).length ≤
        3 * s.length + (3 * s.length + 1) * B (3 * s.length) := by omega
    calc
      _ ≤ 3 * (3 * s.length + (3 * s.length + 1) * B (3 * s.length)) :=
        Nat.mul_le_mul_left 3 hsize
      _ = _ := by simp [q, B])
  exact ((polyPack hc (polyPack hxs (polyConst []))).comp hiter).comp (hA.comp hA)

private def collectChunks (f : Bits → Bits → Bits) (c : Bits) : List Bits → Bits
  | [] => []
  | x :: xs => collectChunks f c xs ++ f c (frames (x :: xs))

private theorem collect_iter {f : Bits → Bits → Bits} (c : Bits) (xs : List Bits)
    (acc : Bits) (i : ℕ) (hi : xs.length ≤ i) :
    (collectStep f)^[i] (pack c (pack (frames xs) acc)) =
      pack c (pack [] (collectChunks f c xs ++ acc)) := by
  induction i generalizing xs acc with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    rfl
  | succ i ih =>
    rw [iterate_succ_apply]
    cases xs with
    | nil =>
      have h : collectStep f (pack c (pack (frames []) acc)) = pack c (pack (frames []) acc) := by
        simp [collectStep, pack, frames]
      rw [h]
      exact ih [] acc (by simp)
    | cons x xs =>
      have h : collectStep f (pack c (pack (frames (x :: xs)) acc)) =
          pack c (pack (frames xs) (f c (frames (x :: xs)) ++ acc)) := by
        have hn : (frames (x :: xs)).isEmpty = false := by cases x <;> rfl
        simp only [collectStep, first_pack, after_pack, hn, Bool.false_eq_true, ↓reduceIte]
        simp only [frames_cons, after_pack]
      rw [h, ih _ _ (by simpa using hi), collectChunks, List.append_assoc]

private theorem collect_frames (f : Bits → Bits → Bits) (c : Bits) (xs : List Bits) :
    collect f c (frames xs) = collectChunks f c xs := by
  have h := length_le_length_flatten_delimit xs
  change xs.length ≤ (frames xs).length at h
  have hb : xs.length ≤ (bitEncode (pack c (pack (frames xs) []))).length + 1 := by
    simp only [pack, length_bitEncode_bits, List.length_append, length_delimit, List.length_nil]
    omega
  simp only [collect]
  rw [collect_iter c xs [] _ hb]
  simp

private theorem collect_elements (f : Bits → Bits → Bits) (c : Bits) (xs : List Bits) :
    collect (fun c r => f c (firstFrame r)) c (frames xs) = xs.reverse.flatMap (f c) := by
  rw [collect_frames]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [collectChunks, frames_cons, pack, ih]

private theorem polyFramedLength : IsPolyTime (fun x : Bits => delimit (encodeNat x.length)) := by
  let c := PolynomialEncoding.UnaryNat.component true
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_framed x.length [] false S
    (by simp [S, TM2Program.cnt]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨false, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private theorem polyLengthBits : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  convert polyFramedLength.comp polyFirstFrame using 2 with x
  exact (first_pack (encodeNat x.length) []).symm.trans (by simp [pack])

private def indices (xs : Bits) : Bits :=
  collect (fun _ r => delimit (encodeNat r.tail.length)) []
    (scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) () xs)

private theorem index_frames (xs : Bits) :
    indices xs = frames ((List.range xs.length).map encodeNat) := by
  have hs (ys : Bits) :
      scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) () ys =
        frames (List.replicate ys.length []) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [scan, List.replicate_succ, frames_cons, pack, delimit, ih]
  have hl (n : ℕ) : (frames (List.replicate n [])).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, frames_cons, pack, ih, Nat.add_comm]
  rw [indices, hs, collect_frames]
  generalize xs.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, collectChunks, ih, List.range_succ, List.map_append, frames_append]
    have htail : (frames ([] :: List.replicate n [])).tail.length = n := by
      rw [← List.replicate_succ, List.length_tail, hl]
      omega
    rw [htail]
    simp [frames]

private theorem polyIndices : IsPolyTime indices :=
  polyCollect ((polyAfterFrame.comp polyTail).comp polyFramedLength)
    (polyConst []) (polyScan _ _ _)

private def unaryStep (left before b : Bool) : Bool × Bits :=
  (before && b,
    if before then (if left && b then [true] else []) else (if left then [] else [b]))

private def unaryPart (left : Bool) : Bits → Bits :=
  scan (unaryStep left) (fun _ => []) true

private theorem unaryPart_prefix (left : Bool) (n : ℕ) (r : Bits) :
    unaryPart left (List.replicate n true ++ false :: r) =
      if left then List.replicate n true else r := by
  have ht (s : Bits) : scan (unaryStep left) (fun _ => []) false s =
      if left then [] else s := by
    induction s with
    | nil => cases left <;> rfl
    | cons b s ih =>
      simp only [scan, unaryStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      cases left <;> rfl
  unfold unaryPart
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, scan, unaryStep,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [ht]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, scan, unaryStep, Bool.true_and, ite_true]
    rw [ih]
    cases left <;> rfl

private def unaryEdge (e : ℕ × ℕ) : Bits :=
  pack (List.replicate e.1 true) (List.replicate e.2 true)

private def edgeScanStep : Bool → Bool → Bool × Bits
  | false, true => (false, [true, true, true, true])
  | false, false => (true, [true, false])
  | true, true => (true, [true, true])
  | true, false => (false, [false])

private def sourceEdges : Bits → Bits := scan edgeScanStep (fun _ => []) false

private theorem sourceEdges_pair (a b : ℕ) (r : Bits) :
    sourceEdges (List.replicate a true ++ false ::
      (List.replicate b true ++ false :: r)) =
    pack (unaryEdge (a, b)) (sourceEdges r) := by
  have hb : scan edgeScanStep (fun _ => []) true (List.replicate b true ++ false :: r) =
      pack (List.replicate b true) (sourceEdges r) := by
    induction b with
    | zero => rfl
    | succ b ih => simp [scan, edgeScanStep, List.replicate_succ, ih, pack, delimit]
  unfold sourceEdges at ⊢
  induction a with
  | zero => simp [scan, edgeScanStep, hb, unaryEdge, pack, delimit, sourceEdges]
  | succ a ih =>
    simp [scan, edgeScanStep, List.replicate_succ, ih, unaryEdge, pack, delimit]

private theorem sourceEdges_edgeBits (es : List (ℕ × ℕ)) :
    sourceEdges (edgeBits es) = frames (es.map unaryEdge) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    change sourceEdges
      ((List.replicate a true ++ false :: (List.replicate b true ++ [false])) ++ edgeBits es) = _
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [sourceEdges_pair, ih, List.map_cons, frames_cons]

private def matchesEdge (candidate e : Bits) : Bool :=
  let a := decodeNat (firstFrame candidate)
  let b := decodeNat (afterFrame candidate)
  let u := (firstFrame e).length
  let v := (afterFrame e).length
  (decide (a = u) && decide (b = v)) || (decide (a = v) && decide (b = u))

private theorem polyMatchesEdge :
    IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) := by
  have ha := polyFirstFrame.comp polyFirstFrame
  have hb := polyFirstFrame.comp polyAfterFrame
  have hu := (polyAfterFrame.comp polyFirstFrame).comp polyLengthBits
  have hv := (polyAfterFrame.comp polyAfterFrame).comp polyLengthBits
  simpa only [matchesEdge, comp_def, decode_encodeNat] using
    ((polyNatEq ha hu).combine Bool.and (polyNatEq hb hv)).combine Bool.or
      ((polyNatEq ha hv).combine Bool.and (polyNatEq hb hu))

private def emitEdge (c b : Bits) : Bits :=
  let a := firstFrame c
  let p := pack a b
  if decide (decodeNat a < decodeNat b) && !anyF matchesEdge p (afterFrame c)
  then delimit p else []

private theorem polyEmitEdge :
    IsPolyTime fun s => emitEdge (firstFrame s) (afterFrame s) := by
  have ha := polyFirstFrame.comp polyFirstFrame
  have hb := polyAfterFrame
  have hp := polyPack ha hb
  have hs := polyFirstFrame.comp polyAfterFrame
  exact polyIte ((polyNatLt ha hb).combine Bool.and
    (polyNotB (polyAnyF polyMatchesEdge hp hs))) (hp.comp polyDelimit) (polyConst [])

private theorem emitEdge_spec (es : List (ℕ × ℕ)) (a b : ℕ) :
    emitEdge (pack (encodeNat a) (frames (es.map unaryEdge))) (encodeNat b) =
      if keepEdge es a b then delimit (bitEncode (a, b)) else [] := by
  have htest (u v : ℕ) :
      matchesEdge (pack (encodeNat a) (encodeNat b)) (unaryEdge (u, v)) = true ↔
        (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    simp [matchesEdge, unaryEdge]
  have h : anyF matchesEdge (pack (encodeNat a) (encodeNat b)) (frames (es.map unaryEdge)) =
      decide ((a, b) ∈ es ∨ (b, a) ∈ es) := by
    rw [Bool.eq_iff_iff]
    simp only [anyF, frames, undelimitBlocks_flatten_delimit, List.any_eq_true,
      List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨⟨u, v⟩, he, rfl⟩, ht⟩
      rcases (htest u v).mp ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl he
      · exact Or.inr he
    · rintro (he | he)
      · exact ⟨unaryEdge (a, b), ⟨(a, b), he, rfl⟩, (htest a b).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨unaryEdge (b, a), ⟨(b, a), he, rfl⟩, (htest b a).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  have hkeep : (decide (a < b) && !decide ((a, b) ∈ es ∨ (b, a) ∈ es)) =
      keepEdge es a b := by
    rw [Bool.eq_iff_iff, ← decide_not]
    simp only [keepEdge, Bool.and_eq_true, decide_eq_true_eq, not_or]
  have henc : pack (encodeNat a) (encodeNat b) = bitEncode (a, b) :=
    congrArg₂ pack (BinaryNatEncoding.bitEncode_nat a).symm (BinaryNatEncoding.bitEncode_nat b).symm
  simp only [emitEdge, first_pack, after_pack, decode_encodeNat]
  rw [h, hkeep, henc]

private def emitRow (c a : Bits) : Bits :=
  collect (fun c r => emitEdge c (firstFrame r))
    (pack a (firstFrame c)) (afterFrame c)

private theorem polyEmitRow :
    IsPolyTime fun s => emitRow (firstFrame s) (afterFrame s) := by
  have hstep : IsPolyTime fun s => emitEdge (firstFrame s) (firstFrame (afterFrame s)) := by
    simpa [comp_def] using
      (polyPack polyFirstFrame (polyAfterFrame.comp polyFirstFrame)).comp polyEmitEdge
  exact polyCollect hstep (polyPack polyAfterFrame (polyFirstFrame.comp polyFirstFrame))
    (polyFirstFrame.comp polyAfterFrame)

private theorem encode_edges (es : List (ℕ × ℕ)) :
    bitEncode es = frames (es.map bitEncode) := rfl

private theorem emitRow_spec (m : ℕ) (es : List (ℕ × ℕ)) (a : ℕ) :
    emitRow (pack (frames (es.map unaryEdge)) (frames ((List.range m).map encodeNat)))
        (encodeNat a) = bitEncode (edgeRow m es a) := by
  simp only [emitRow, first_pack, after_pack, collect_elements, ← List.map_reverse,
    List.flatMap_map, emitEdge_spec]
  rw [encode_edges]
  unfold edgeRow
  generalize (List.range m).reverse = xs
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    by_cases h : keepEdge es a b = true
    · simp only [ite_eq_left h, List.map_cons, frames_cons, pack, ih]
    · simp only [ite_eq_right h, List.nil_append, ih]

private def transform (s : Bits) : Bits :=
  let vs := [true, true] ++ unaryPart true s
  let ids := indices vs
  let es := sourceEdges (unaryPart false s)
  let out := collect (fun c r => emitRow c (firstFrame r)) (pack es ids) ids
  pack (encodeNat vs.length) (pack out (encodeNat 3))

private theorem polyTransform : IsPolyTime transform := by
  have hv : IsPolyTime fun s => [true, true] ++ unaryPart true s :=
    polyAppend (polyConst _) (polyScan _ _ _)
  have hi := hv.comp polyIndices
  have he : IsPolyTime (fun s => sourceEdges (unaryPart false s)) :=
    (polyScan _ _ _).comp (polyScan _ _ _)
  have hr : IsPolyTime fun s => emitRow (firstFrame s) (firstFrame (afterFrame s)) := by
    simpa [comp_def] using
      (polyPack polyFirstFrame (polyAfterFrame.comp polyFirstFrame)).comp polyEmitRow
  exact polyPack (hv.comp polyLengthBits)
    (polyPack (polyCollect hr (polyPack he hi) hi) (polyConst (encodeNat 3)))

private theorem transform_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    transform (encodeE n es) = bitEncode (outputInstance n es) := by
  unfold transform
  rw [encodeE_eq, unaryPart_prefix, unaryPart_prefix]
  simp only [Bool.false_eq_true, ↓reduceIte, index_frames, List.length_append,
    List.length_cons, List.length_nil, List.length_replicate, sourceEdges_edgeBits,
    collect_elements, ← List.map_reverse, List.flatMap_map, emitRow_spec]
  rw [Nat.add_comm 2 n]
  have h (xs : List ℕ) :
      xs.flatMap (fun a => bitEncode (edgeRow (n + 2) es a)) =
        bitEncode (xs.flatMap (edgeRow (n + 2) es)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, ih]
      simp only [encode_edges, List.map_append, frames_append]
  rw [h]
  change _ = pack (bitEncode (n + 2)) (pack (bitEncode (outputEdges n es)) (bitEncode (3 : ℕ)))
  exact congrArg₂ pack (BinaryNatEncoding.bitEncode_nat (n + 2)).symm
    (congrArg (pack (bitEncode (outputEdges n es))) (BinaryNatEncoding.bitEncode_nat 3).symm)

private theorem correct_on_graph {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    col3Dec (encodeE n es) =
      partitionIntoCliquesLocallyConnectedDec (transform (encodeE n es)) := by
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, transform_encode]
  simpa only [partitionIntoCliquesLocallyConnectedDec, bitDecode_bitEncode, decide_eq_true_eq,
    output_wellFormed hn hb, true_and, feasible_iff_colorable n es hb] using
    (and_iff_right hb : ((∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧ (edgeGraph n es).Colorable 3) ↔ _)

private theorem correct_transform (x : Bits) :
    col3Dec (reduceCol x) = partitionIntoCliquesLocallyConnectedDec (transform (reduceCol x)) := by
  unfold reduceCol
  split
  · rename_i φ _
    exact correct_on_graph (colGood_colSt φ).three_le (by simpa using colSt_em_lt φ)
  · exact correct_on_graph (by decide : 3 ≤ 4) (by decide)

end Helpers

/-- **SAT reduces to PARTITION INTO CLIQUES on locally connected graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: ISGCI (`gc_932`, note `ref_1506`); Garey and Johnson
(1979), [GT15] (parent problem). -/
public theorem satDec_polyManyOneRed_partitionIntoCliquesLocallyConnected :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoCliquesLocallyConnectedDec
    := by
  refine ⟨transform ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp polyTransform, fun x => ?_⟩
  exact (Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol x).trans (correct_transform x)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnected
