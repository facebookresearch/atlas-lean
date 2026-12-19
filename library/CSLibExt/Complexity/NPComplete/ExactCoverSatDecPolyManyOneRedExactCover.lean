/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExactCoverDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to EXACT COVER

`satDec_polyManyOneRed_exactCover` composes the SAT-to-3-COLOR reduction with an
exact cover construction. Each vertex has a row for each color. That row contains the
vertex itself and one element per incident edge, indexed by the color. Singleton rows
cover the remaining edge elements.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactCover

section Helpers

open Cslib.Complexity.Karp Cslib.CookLevin MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Function

private abbrev Bits := List Bool

private def descending : ℕ → List ℕ
  | 0 => []
  | k + 1 => k :: descending k

private theorem mem_descending (j n : ℕ) : j ∈ descending n ↔ j < n := by
  induction n with
  | zero => simp [descending]
  | succ n ih => simp [descending, ih]; omega

private theorem nodup_descending (n : ℕ) : (descending n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih => simp [descending, mem_descending, ih]

private def port (n j : ℕ) (c : Fin 3) : ℕ := n + 3 * j + c.val

private theorem port_eq {n j k : ℕ} {c d : Fin 3} (h : port n j c = port n k d) :
    j = k ∧ c = d := by
  have hc := c.isLt
  have hd := d.isLt
  unfold port at h
  exact ⟨by omega, Fin.ext (by omega)⟩

private def incident (u : ℕ) (es : List (ℕ × ℕ)) (j : ℕ) : Bool :=
  (es.reverse[j]?).any fun e => u == e.1 || u == e.2

private theorem incident_iff {u j : ℕ} {es : List (ℕ × ℕ)} :
    incident u es j = true ↔ ∃ e, es.reverse[j]? = some e ∧ (u = e.1 ∨ u = e.2) := by
  unfold incident
  cases es.reverse[j]? <;> simp

private def vertexRow (n : ℕ) (es : List (ℕ × ℕ)) (u : ℕ) (c : Fin 3) : List ℕ :=
  u :: ((descending es.length).filter (incident u es)).map (fun j => port n j c)

private theorem mem_vertexRow {n : ℕ} {es : List (ℕ × ℕ)} {u x : ℕ} {c : Fin 3} :
    x ∈ vertexRow n es u c ↔
      x = u ∨ ∃ j < es.length, incident u es j = true ∧ x = port n j c := by
  simp only [vertexRow, List.mem_cons, List.mem_map, List.mem_filter, mem_descending]
  constructor
  · rintro (h | ⟨j, ⟨hj, hi⟩, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, hi, h.symm⟩
  · rintro (h | ⟨j, hj, hi, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, ⟨hj, hi⟩, h.symm⟩

private inductive Row
  | vertex (u : ℕ) (c : Fin 3)
  | spare (j : ℕ) (c : Fin 3)

private def rows (n m : ℕ) : List Row :=
  ((descending n).flatMap fun u => (List.finRange 3).map (Row.vertex u)) ++
  ((descending m).flatMap fun j => (List.finRange 3).map (Row.spare j))

private theorem vertex_mem_rows {n m u : ℕ} (c : Fin 3) :
    Row.vertex u c ∈ rows n m ↔ u < n := by
  simp [rows, mem_descending]

private theorem spare_mem_rows {n m j : ℕ} (c : Fin 3) :
    Row.spare j c ∈ rows n m ↔ j < m := by
  simp [rows, mem_descending]

private def rowElements (n : ℕ) (es : List (ℕ × ℕ)) : Row → List ℕ
  | .vertex u c => vertexRow n es u c
  | .spare j c => [port n j c]

private def graphInstance (n : ℕ) (es : List (ℕ × ℕ)) : ExactCoverInstance :=
  (n + 3 * es.length, (rows n es.length).map (rowElements n es))

private theorem graph_wellFormed (n : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (graphInstance n es) := by
  intro s hs
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
  cases r with
  | spare j c =>
    have hj := (spare_mem_rows c).1 hr
    have hc := c.isLt
    simp [rowElements, graphInstance, port]
    omega
  | vertex u c =>
    have hu := (vertex_mem_rows c).1 hr
    have hc := c.isLt
    refine ⟨?_, ?_⟩
    · simp only [rowElements, vertexRow, List.nodup_cons]
      refine ⟨?_, ((nodup_descending _).filter _).map (fun _ _ h => (port_eq h).1)⟩
      intro h
      obtain ⟨j, _, hj⟩ := List.mem_map.1 h
      unfold port at hj
      omega
    · intro x hx
      rcases mem_vertexRow.1 hx with rfl | ⟨j, hj, _, rfl⟩
      · change _ < n + 3 * es.length
        omega
      · change port n j c < n + 3 * es.length
        unfold port
        omega

private theorem graph_sound {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (h : ExactCoverFeasible (graphInstance n es)) : ∃ v, ColProper v es := by
  classical
  obtain ⟨sub, hsub, hcover⟩ := h
  change sub.Sublist ((rows n es.length).map (rowElements n es)) at hsub
  have unique {x : ℕ} (hx : x < n + 3 * es.length) {s t : List ℕ}
      (hs : s ∈ sub) (hxs : x ∈ s) (ht : t ∈ sub) (hxt : x ∈ t) : s = t := by
    obtain ⟨_, _, huniq⟩ := hcover x hx
    exact (huniq s ⟨hs, hxs⟩).trans (huniq t ⟨ht, hxt⟩).symm
  have chooseColor (u : ℕ) (hu : u < n) : ∃ c, vertexRow n es u c ∈ sub := by
    obtain ⟨s, ⟨hs, hmem⟩, _⟩ := hcover u (show u < n + 3 * es.length by omega)
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 (hsub.subset hs)
    cases r with
    | spare j c =>
      have h' : u = port n j c := by simpa [rowElements] using hmem
      unfold port at h'
      omega
    | vertex w c =>
      rcases mem_vertexRow.1 hmem with rfl | ⟨j, _, _, hj⟩
      · exact ⟨c, hs⟩
      · unfold port at hj
        omega
  let v (u : ℕ) : Fin 3 := if hu : u < n then (chooseColor u hu).choose else 0
  have hv (u : ℕ) (hu : u < n) : vertexRow n es u (v u) ∈ sub := by
    simpa only [v, dite_eq_left hu] using (chooseColor u hu).choose_spec
  refine ⟨v, fun e he eq => ?_⟩
  obtain ⟨hu, hw, hne⟩ := hb e he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 he)
  have hjlt : j < es.length := by
    simpa using List.getElem?_eq_some_iff.1 hj |>.choose
  have hi : incident e.1 es j = true := incident_iff.2 ⟨e, hj, Or.inl rfl⟩
  have hi' : incident e.2 es j = true := incident_iff.2 ⟨e, hj, Or.inr rfl⟩
  have hport : port n j (v e.1) < n + 3 * es.length := by
    have hc := (v e.1).isLt
    unfold port
    omega
  have hx₁ : port n j (v e.1) ∈ vertexRow n es e.1 (v e.1) :=
    mem_vertexRow.2 (Or.inr ⟨j, hjlt, hi, rfl⟩)
  have hx₂ : port n j (v e.1) ∈ vertexRow n es e.2 (v e.2) :=
    mem_vertexRow.2 (Or.inr ⟨j, hjlt, hi', congrArg (port n j) eq⟩)
  exact hne (congrArg (fun s : List ℕ => s.head?) (unique hport (hv _ hu) hx₁ (hv _ hw) hx₂)
    |> Option.some.inj)

private theorem graph_complete {n : ℕ} {es : List (ℕ × ℕ)} {v : ℕ → Fin 3}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hv : ColProper v es) : ExactCoverFeasible (graphInstance n es) := by
  let selected : Row → Bool
    | .vertex u c => c == v u
    | .spare j c => !(es.reverse[j]?).any fun e => c == v e.1 || c == v e.2
  let sub := ((rows n es.length).filter selected).map (rowElements n es)
  have mem_sub (r : Row) (hr : r ∈ rows n es.length) (hs : selected r = true) :
      rowElements n es r ∈ sub := List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, hs⟩, rfl⟩
  have source {s : List ℕ} (hs : s ∈ sub) :
      ∃ r, r ∈ rows n es.length ∧ selected r = true ∧ rowElements n es r = s := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
    exact ⟨r, (List.mem_filter.1 hr).1, (List.mem_filter.1 hr).2, rfl⟩
  have hsub : ((rows n es.length).filter selected).Sublist (rows n es.length) :=
    List.filter_sublist
  refine ⟨sub, hsub.map _, ?_⟩
  intro x hx
  change x < n + 3 * es.length at hx
  by_cases hxn : x < n
  · refine ⟨vertexRow n es x (v x), ⟨mem_sub (.vertex x (v x))
      ((vertex_mem_rows _).2 hxn) (by simp [selected]), mem_vertexRow.2 (Or.inl rfl)⟩, ?_⟩
    rintro s ⟨hs, hxs⟩
    obtain ⟨r, _, hsel, rfl⟩ := source hs
    cases r with
    | spare j c =>
      have hh : x = port n j c := by simpa [rowElements] using hxs
      unfold port at hh
      omega
    | vertex u c =>
      have hc : c = v u := by simpa [selected] using hsel
      rcases mem_vertexRow.1 hxs with rfl | ⟨j, _, _, hj⟩
      · simp [rowElements, hc]
      · unfold port at hj
        omega
  · let j := (x - n) / 3
    let c : Fin 3 := ⟨(x - n) % 3, Nat.mod_lt _ (by decide)⟩
    have hj : j < es.length := by dsimp [j]; omega
    have heq : x = port n j c := by simp only [port, j, c]; omega
    obtain ⟨e, he⟩ : ∃ e, es.reverse[j]? = some e := by
      have hj' : j < es.reverse.length := by simpa using hj
      exact ⟨es.reverse[j], List.getElem?_eq_getElem hj'⟩
    have hem : e ∈ es := List.mem_reverse.1 (List.mem_iff_getElem?.2 ⟨j, he⟩)
    have hends := hb e hem
    have hproper := hv e hem
    have vertex_case (u : ℕ) (d : Fin 3) (hm : x ∈ vertexRow n es u d) (hu : u < n) :
        (u = e.1 ∨ u = e.2) ∧ c = d := by
      rcases mem_vertexRow.1 hm with he' | ⟨k, _, hk, hex⟩
      · omega
      have ⟨rfl, hd⟩ := port_eq (heq.symm.trans hex)
      obtain ⟨e', he', hi⟩ := incident_iff.1 hk
      have : e = e' := Option.some.inj (he.symm.trans he')
      exact ⟨this ▸ hi, hd⟩
    have spare_case (k : ℕ) (d : Fin 3) (hm : x ∈ rowElements n es (.spare k d))
        (hs : selected (.spare k d) = true) : k = j ∧ d = c ∧ c ≠ v e.1 ∧ c ≠ v e.2 := by
      have hm' : x = port n k d := by simpa [rowElements] using hm
      obtain ⟨rfl, rfl⟩ := port_eq (heq.symm.trans hm')
      exact ⟨rfl, rfl, by simpa [selected, he] using hs⟩
    by_cases h₁ : c = v e.1
    · have hm := mem_sub (.vertex e.1 c) ((vertex_mem_rows _).2 hends.1) (by simp [selected, h₁])
      have hi : incident e.1 es j = true := incident_iff.2 ⟨e, he, Or.inl rfl⟩
      refine ⟨vertexRow n es e.1 c, ⟨hm, mem_vertexRow.2 (Or.inr ⟨j, hj, hi, heq⟩)⟩, ?_⟩
      rintro s ⟨hs, hxs⟩
      obtain ⟨r, hr, hsel, rfl⟩ := source hs
      cases r with
      | spare k d => exact ((spare_case k d hxs hsel).2.2.1 h₁).elim
      | vertex u d =>
        have hd : d = v u := by simpa [selected] using hsel
        obtain ⟨rfl | rfl, rfl⟩ := vertex_case u d hxs ((vertex_mem_rows _).1 hr)
        · rfl
        · exact (hproper (h₁.symm.trans hd)).elim
    · by_cases h₂ : c = v e.2
      · have hm := mem_sub (.vertex e.2 c) ((vertex_mem_rows _).2 hends.2)
          (by simp [selected, h₂])
        have hi : incident e.2 es j = true := incident_iff.2 ⟨e, he, Or.inr rfl⟩
        refine ⟨vertexRow n es e.2 c, ⟨hm, mem_vertexRow.2 (Or.inr ⟨j, hj, hi, heq⟩)⟩, ?_⟩
        rintro s ⟨hs, hxs⟩
        obtain ⟨r, hr, hsel, rfl⟩ := source hs
        cases r with
        | spare k d => exact ((spare_case k d hxs hsel).2.2.2 h₂).elim
        | vertex u d =>
          have hd : d = v u := by simpa [selected] using hsel
          obtain ⟨rfl | rfl, rfl⟩ := vertex_case u d hxs ((vertex_mem_rows _).1 hr)
          · exact (h₁ hd).elim
          · rfl
      · refine ⟨[port n j c], ⟨mem_sub (.spare j c) ((spare_mem_rows _).2 hj)
          (by simp [selected, he, h₁, h₂]), by simp [heq]⟩, ?_⟩
        rintro s ⟨hs, hxs⟩
        obtain ⟨r, hr, hsel, rfl⟩ := source hs
        cases r with
        | spare k d =>
          obtain ⟨rfl, rfl, _, _⟩ := spare_case k d hxs hsel
          rfl
        | vertex u d =>
          have hd : d = v u := by simpa [selected] using hsel
          obtain ⟨rfl | rfl, rfl⟩ := vertex_case u d hxs ((vertex_mem_rows _).1 hr)
          · exact (h₁ hd).elim
          · exact (h₂ hd).elim

open MetaMathlibExt.TM2Composition
open MetaMathlibExt.TM2Iteration Turing
open Polynomial (C)

-- Bounded iteration with a polynomial bound on all intermediate lengths.
private theorem polyIterate {f : Bits → Bits} (hf : IsPolyTime f) (p : Polynomial ℕ)
    (hp : ∀ x i, i ≤ (bitEncode x).length + 1 →
      (bitEncode (f^[i] x)).length ≤ p.eval (bitEncode x).length) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) := by
  obtain ⟨h⟩ := hf
  let φ := MetaMathlibExt.TM2Composition.glue h h
  refine ⟨{ tm := iterTM h.tm φ
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := C 4 * Polynomial.X + C 2 + (Polynomial.X + 1) * (h.time.comp p + C 4 * p + C 3)
            outputsFun := fun x => Classical.choice ?_ }⟩
  let N := (bitEncode x).length
  have hn : (inp h x).length = N := by
    change ((bitEncode x).map _).length = _
    exact List.length_map _
  have h₁ := cnt_loop φ (inp h x) h.tm.initialState none
    (initList h.tm (inp h x)).stk [] [] (initList_stk_self _)
  rw [update_initList_stk] at h₁
  have h₂ := rst_loop φ ((inp h x).reverse ++ []) h.tm.initialState none (fun _ => [])
    ((inp h x).reverse ++ [])
  have ht : ((inp h x).reverse ++ []).reverse ++
      (fun _ => ([] : List (MetaMathlibExt.TM2Composition.X h.tm))) h.tm.k₀ = inp h x := by simp
  rw [ht, update_nil_eq_initList] at h₂
  obtain ⟨s, hs, h₃⟩ := run_loop h (p.eval N) N x ((inp h x).reverse ++ [])
    (by simp [hn]) (hp x)
  refine ⟨⟨⟨s + (2 * ((inp h x).reverse ++ []).length + 1) +
    (2 * (inp h x).length + 1), ?_⟩, ?_⟩⟩
  · change (flip bind (iterTM h.tm φ).step)^[_]
      (some (initList (iterTM h.tm φ) (inp h x))) =
        some (haltList (iterTM h.tm φ) (out h (f^[N + 1] x)))
    rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog h.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (prog h.tm φ)))]
    erw [h₁, h₂]
    exact h₃
  · change _ ≤ (C 4 * Polynomial.X + C 2 +
      (Polynomial.X + 1) * (h.time.comp p + C 4 * p + C 3)).eval N
    simp only [List.append_nil, List.length_reverse, hn, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_comp]
    omega

private def pack (c xs out : Bits) : Bits := delimit c ++ (delimit xs ++ out)

private def context (s : Bits) : Bits := firstFrame s

private def cursor (s : Bits) : Bits := firstFrame (afterFrame s)

private def accumulated (s : Bits) : Bits := afterFrame (afterFrame s)

private def collectStep (F : Bits → Bits) (s : Bits) : Bits :=
  if (cursor s).isEmpty then s else
    pack (context s) (afterFrame (cursor s))
      (accumulated s ++ F (delimit (context s) ++ cursor s))

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyCollectStep {F : Bits → Bits} (hF : IsPolyTime F) :
    IsPolyTime (collectStep F) := by
  have hc : IsPolyTime context := polyFirstFrame
  have hx : IsPolyTime cursor := polyAfterFrame.comp polyFirstFrame
  have ho : IsPolyTime accumulated := polyAfterFrame.comp polyAfterFrame
  exact polyIte (hx.comp polyIsEmpty) polyId
    (polyPack hc (polyPack (hx.comp polyAfterFrame) (polyAppend ho ((polyPack hc hx).comp hF))))

private def collect (F : Bits → Bits) (s : Bits) : Bits :=
  let t := pack (firstFrame s) (afterFrame s) []
  accumulated ((collectStep F)^[(bitEncode t).length + 1] t)

private theorem polyCollect {F : Bits → Bits} (hF : IsPolyTime F) : IsPolyTime (collect F) := by
  obtain ⟨p, hp⟩ := hF.length_bound
  have framed (s : Bits) :
      2 * (context s).length + 2 * (cursor s).length + (accumulated s).length ≤ s.length := by
    have h₁ := length_frames s
    have h₂ := length_frames (afterFrame s)
    dsimp [context, cursor, accumulated]
    omega
  have growth (s : Bits) (k : ℕ) :
      let t := (collectStep F)^[k] s
      (context t).length ≤ (context s).length ∧ (cursor t).length ≤ (cursor s).length ∧
        t.length ≤ s.length + k * (2 + p.eval (s.length + 1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply']
      let t := (collectStep F)^[k] s
      let b := 2 + p.eval (s.length + 1)
      change (context t).length ≤ _ ∧ (cursor t).length ≤ _ ∧ t.length ≤ _ at ih
      obtain ⟨hc, hx, ht⟩ := ih
      change (context (collectStep F t)).length ≤ _ ∧
        (cursor (collectStep F t)).length ≤ _ ∧ (collectStep F t).length ≤ s.length + (k + 1) * b
      by_cases he : (cursor t).isEmpty
      · simp only [collectStep, he, ite_true, Nat.add_mul, Nat.one_mul]
        refine ⟨hc, hx, ?_⟩
        change t.length ≤ s.length + k * b at ht
        omega
      · have hsub := length_afterFrame_le (cursor t)
        have hparts := framed t
        have hbase := framed s
        have hF' := hp (delimit (context t) ++ cursor t)
        simp only [List.length_append, length_delimit] at hF'
        have hmon := eval_mono p (show 2 * (context t).length + 1 + (cursor t).length ≤
            s.length + 1 by omega)
        have hstep : collectStep F t = pack (context t) (afterFrame (cursor t))
            (accumulated t ++ F (delimit (context t) ++ cursor t)) := by
          simp [collectStep, he]
        rw [hstep]
        refine ⟨?_, ?_, ?_⟩
        · simpa only [context, pack, firstFrame_delimit] using hc
        · simpa only [cursor, pack, firstFrame_delimit, afterFrame_delimit] using hsub.trans hx
        · simp only [pack, List.length_append, length_delimit, Nat.add_mul, Nat.one_mul]
          change t.length ≤ s.length + k * b at ht
          have hb : (F (delimit (context t) ++ cursor t)).length + 2 ≤ b := by
            dsimp only [b]
            omega
          omega
  let q : Polynomial ℕ :=
    Polynomial.X + C 3 * (Polynomial.X + 1) * (C 2 + p.comp (Polynomial.X + 1))
  have hiter := polyIterate (polyCollectStep hF) q (fun x i hi => by
    have h := (growth x i).2.2
    simp only [length_bitEncode_bits] at hi ⊢
    have hm := eval_mono p (show x.length + 1 ≤ 3 * x.length + 1 by omega)
    have hh := Nat.mul_le_mul hi (Nat.add_le_add_left hm 2)
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
    calc
      3 * ((collectStep F)^[i] x).length ≤
          3 * (x.length + i * (2 + p.eval (x.length + 1))) := Nat.mul_le_mul_left 3 h
      _ = 3 * x.length + 3 * (i * (2 + p.eval (x.length + 1))) := Nat.mul_add _ _ _
      _ ≤ _ := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_left (Nat.mul_le_mul_left 3 hh)
          (3 * x.length))
  exact ((polyPack polyFirstFrame (polyPack polyAfterFrame (polyConst []))).comp hiter).comp
    (polyAfterFrame.comp polyAfterFrame)

private def frames (xs : List Bits) : Bits := xs.flatMap delimit

private def collectList (F : Bits → Bits) (c : Bits) : List Bits → Bits
  | [] => []
  | x :: xs => F (delimit c ++ frames (x :: xs)) ++ collectList F c xs

private theorem collect_eq (F : Bits → Bits) (c : Bits) (xs : List Bits) :
    collect F (delimit c ++ frames xs) = collectList F c xs := by
  have walk (k : ℕ) (ys : List Bits) (out : Bits) (hk : ys.length ≤ k) :
      (collectStep F)^[k] (pack c (frames ys) out) = pack c [] (out ++ collectList F c ys) := by
    induction k generalizing ys out with
    | zero =>
      have : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ys
      simp [frames, collectList]
    | succ k ih =>
      rw [iterate_succ_apply]
      rcases ys with _ | ⟨y, ys⟩
      · simpa [collectStep, pack, cursor, frames, collectList] using
          (ih [] out (by simp))
      · have hy : (delimit y ++ ys.flatMap delimit).isEmpty = false := by cases y <;> rfl
        simp only [collectStep, pack, frames, List.flatMap_cons, context, cursor, accumulated,
          firstFrame_delimit, afterFrame_delimit, hy, Bool.false_eq_true, ite_false]
        change (collectStep F)^[k] (pack c (frames ys)
          (out ++ F (delimit c ++ frames (y :: ys)))) = _
        rw [ih _ _ (by simp at hk; omega)]
        simp [pack, collectList, List.append_assoc]
  have hlen : xs.length ≤ (frames xs).length := by
    induction xs with
    | nil => simp [frames]
    | cons x xs ih => simp [frames, length_delimit] at *; omega
  simp only [collect, firstFrame_delimit, afterFrame_delimit]
  rw [walk _ _ _ (by simp [pack, length_delimit, length_bitEncode_bits]; omega)]
  simp [accumulated, pack]

private theorem collect_nil (F : Bits → Bits) (c : Bits) :
    collect F (delimit c) = [] := by
  simpa [frames, collectList] using collect_eq F c []

private theorem collect_cons (F : Bits → Bits) (c x : Bits) (xs : List Bits) :
    collect F (delimit c ++ frames (x :: xs)) =
      F (delimit c ++ frames (x :: xs)) ++ collect F (delimit c ++ frames xs) := by
  rw [collect_eq, collect_eq, collectList]

open Cslib.Complexity.ClosestBinarySucc (incBits incBits_encodeNat)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)

private def incStep : Bool → Bool → Bool × Bits
  | true, true => (true, [false])
  | true, false => (false, [true])
  | false, b => (false, [b])

private theorem polyInc : IsPolyTime incBits := by
  let fin := fun q : Bool => if q then [true] else []
  have off (s : Bits) : scan incStep fin false s = s := by
    induction s with
    | nil => rfl
    | cons b s ih => simp [scan, incStep, ih]
  have carry (s : Bits) : scan incStep fin true s = incBits s := by
    induction s with
    | nil => rfl
    | cons b s ih => cases b <;> simp [scan, incStep, off, ih, incBits]
  simpa only [show scan incStep fin true = incBits from funext carry] using
    (polyScan incStep fin true)

private def countStep (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ incBits (afterFrame s)

private def binary (s : Bits) : Bits :=
  let t := delimit s
  afterFrame (countStep^[(bitEncode t).length + 1] t)

private theorem polyBinary : IsPolyTime binary := by
  have hstep : IsPolyTime countStep :=
    polyIte (polyFirstFrame.comp polyIsEmpty) polyId
      (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyInc))
  have hlen (l : Bits) : (incBits l).length ≤ l.length + 1 := by
    induction l with
    | nil => decide
    | cons b l ih => cases b <;> simp [incBits, *]
  have hit := IsPolyTime.iterate hstep 6 (fun s => by
    simp only [length_bitEncode_bits, countStep]
    split
    · omega
    · have hf := length_frames s
      have ht : (firstFrame s).tail.length ≤ (firstFrame s).length := by
        rw [List.length_tail]
        exact Nat.sub_le _ _
      have hi := hlen (afterFrame s)
      simp only [List.length_append, length_delimit]
      omega)
  exact (polyDelimit.comp hit).comp polyAfterFrame

private theorem binary_eq (s : Bits) : binary s = Computability.encodeNat s.length := by
  have walk (k : ℕ) (xs : Bits) (a : ℕ) (h : xs.length ≤ k) :
      countStep^[k] (delimit xs ++ Computability.encodeNat a) =
        delimit [] ++ Computability.encodeNat (a + xs.length) := by
    induction k generalizing xs a with
    | zero =>
      have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst xs
      simp
    | succ k ih =>
      rw [iterate_succ_apply]
      cases xs with
      | nil => simpa [countStep] using ih [] a (by simp)
      | cons b xs =>
        simp only [countStep, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
          Bool.false_eq_true, ite_false, List.tail_cons, incBits_encodeNat]
        rw [ih _ _ (by simp at h; omega)]
        simp [Nat.add_assoc, Nat.add_comm 1]
  have h := walk ((bitEncode (delimit s)).length + 1) s 0
    (by simp [length_bitEncode_bits, length_delimit]; omega)
  simp only [show Computability.encodeNat 0 = [] by rfl, List.append_nil, Nat.zero_add] at h
  simp [binary, h, afterFrame_delimit]

private def unary (n : ℕ) : Bits := List.replicate n false

private def edgePayload (e : ℕ × ℕ) : Bits := delimit (unary e.1) ++ delimit (unary e.2)

private def graphScan : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [true, false])
  | 0, false => (1, [false])
  | 1, true => (1, [true, true, true, false])
  | 1, false => (2, [true, false])
  | _, true => (2, [true, true, true, false])
  | _, false => (1, [true, false, false])

private def graphFields : Bits → Bits := scan graphScan (fun _ => []) 0

private theorem graphFields_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    graphFields (encodeE n es) = delimit (unary n) ++ frames (es.map edgePayload) := by
  have header (k : ℕ) (r : Bits) :
      scan graphScan (fun _ => []) 0 (List.replicate k true ++ false :: r) =
        delimit (unary k) ++ scan graphScan (fun _ => []) 1 r := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, scan, graphScan, unary, delimit, ih]
  have snd (k : ℕ) (r : Bits) :
      scan graphScan (fun _ => []) 2 (List.replicate k true ++ false :: r) =
        delimit (delimit (unary k)) ++ scan graphScan (fun _ => []) 1 r := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, scan, graphScan, unary, delimit, ih]
  have fst (k l : ℕ) (r : Bits) :
      scan graphScan (fun _ => []) 1
        (List.replicate k true ++ false :: (List.replicate l true ++ false :: r)) =
        delimit (edgePayload (k, l)) ++ scan graphScan (fun _ => []) 1 r := by
    induction k with
    | zero => simp [scan, graphScan, edgePayload, unary, delimit, snd]
    | succ k ih => simp [List.replicate_succ, scan, graphScan, edgePayload, unary, delimit, ih]
  have edges (fs : List (ℕ × ℕ)) :
      scan graphScan (fun _ => []) 1 (edgeBits fs) = frames (fs.map edgePayload) := by
    induction fs with
    | nil => rfl
    | cons e fs ih =>
      obtain ⟨u, v⟩ := e
      simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append,
        List.nil_append, List.map_cons]
      rw [← edgeBits, fst, ih]
      rfl
  rw [graphFields, encodeE_eq, header, edges]

private def triple : Bits → Bits := scan (fun (_ : Unit) _ => ((), [false, false, false]))
  (fun _ => []) ()

private theorem triple_length (x : Bits) : (triple x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [triple, scan, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
    omega

private theorem polyTriple : IsPolyTime triple := polyScan _ _ _

private theorem polyFrameMarks : IsPolyTime frameMarks :=
  polyScan Cslib.Complexity.PolynomialEncoding.FrameMap.marksStep (fun _ => []) false

private theorem frameMarks_length (xs : List Bits) :
    (frameMarks (frames xs)).length = xs.length := by
  have h : frames xs = (xs.map delimit).flatten := rfl
  rw [h, frameMarks_frames, List.length_replicate]

private theorem unaryFrames (n : ℕ) : unary n = frames (List.replicate n []) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [unary, frames, List.replicate_succ, delimit] using congrArg (false :: ·) ih

private def portBits (c : Fin 3) (n rest : Bits) : Bits :=
  delimit (binary (n ++ triple (frameMarks rest) ++ unary c.val))

private theorem polyPort (c : Fin 3) {n r : Bits → Bits} (hn : IsPolyTime n) (hr : IsPolyTime r) :
    IsPolyTime (fun s => portBits c (n s) (r s)) :=
  (polyAppend (polyAppend hn ((hr.comp polyFrameMarks).comp polyTriple))
    (polyConst _)).comp (polyBinary.comp polyDelimit)

private theorem portBits_eq (c : Fin 3) (n : ℕ) (xs : List Bits) :
    portBits c (unary n) (frames xs) = delimit (bitEncode (port n xs.length c)) := by
  simp [portBits, binary_eq, triple_length, frameMarks_length, unary, port, Nat.add_assoc]

-- An input to the inner loop consists of the graph's size, the vertex in unary,
-- and the edge frames beginning with the edge being inspected.
private def emitPort (c : Fin 3) (s : Bits) : Bits :=
  let t := firstFrame s
  let v := Computability.decodeNat (binary (firstFrame (afterFrame t)))
  let xs := afterFrame s
  let e := firstFrame xs
  let a := Computability.decodeNat (binary (firstFrame e))
  let b := Computability.decodeNat (binary (firstFrame (afterFrame e)))
  if decide (v = a) || decide (v = b) then portBits c (firstFrame t) (afterFrame xs) else []

private theorem polyEmitPort (c : Fin 3) : IsPolyTime (emitPort c) := by
  have ht := polyFirstFrame
  have hv := ((ht.comp polyAfterFrame).comp polyFirstFrame).comp polyBinary
  have hx := polyAfterFrame
  have he := hx.comp polyFirstFrame
  have ha := (he.comp polyFirstFrame).comp polyBinary
  have hb := ((he.comp polyAfterFrame).comp polyFirstFrame).comp polyBinary
  exact polyIte (IsPolyTime.combine Bool.or (polyNatEq hv ha) (polyNatEq hv hb))
    (polyPort c (ht.comp polyFirstFrame) (hx.comp polyAfterFrame)) (polyConst [])

private theorem incident_cons (u : ℕ) (e : ℕ × ℕ) (es : List (ℕ × ℕ)) (j : ℕ)
    (hj : j < es.length) : incident u (e :: es) j = incident u es j := by
  unfold incident
  rw [List.reverse_cons, List.getElem?_append_left (by simpa using hj)]

private theorem incident_head (u : ℕ) (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    incident u (e :: es) es.length = (u == e.1 || u == e.2) := by
  unfold incident
  rw [List.reverse_cons, List.getElem?_append_right (by simp)]
  simp

private theorem encode_cons_nat (x : ℕ) (xs : List ℕ) :
    bitEncode (x :: xs) = delimit (bitEncode x) ++ bitEncode xs := rfl

private theorem vertexPorts_eq (n u : ℕ) (c : Fin 3) (es : List (ℕ × ℕ)) :
    collect (emitPort c) (delimit (delimit (unary n) ++ delimit (unary u)) ++
      frames (es.map edgePayload)) =
        bitEncode (((descending es.length).filter (incident u es)).map (fun j => port n j c)) := by
  induction es with
  | nil => simp [frames, collect_nil, descending]; rfl
  | cons e es ih =>
    rw [List.map_cons, collect_cons, ih]
    have hf : (descending es.length).filter (incident u (e :: es)) =
        (descending es.length).filter (incident u es) := by
      apply List.filter_congr
      intro j hj
      exact incident_cons u e es j ((mem_descending _ _).1 hj)
    have hp (b : Bits) : firstFrame (delimit b) = b := by
      simpa only [List.append_nil] using firstFrame_delimit b []
    have len (k : ℕ) : (unary k).length = k := List.length_replicate
    have hout : emitPort c (delimit (delimit (unary n) ++ delimit (unary u)) ++
        frames (edgePayload e :: es.map edgePayload)) =
        if (u == e.1 || u == e.2) then delimit (bitEncode (port n es.length c)) else [] := by
      change emitPort c (_ ++ (delimit (edgePayload e) ++ frames (es.map edgePayload))) = _
      simp only [emitPort, firstFrame_delimit, afterFrame_delimit, edgePayload, hp, binary_eq,
        len, Computability.decode_encodeNat, portBits_eq, List.length_map, beq_eq_decide]
    rw [hout]
    simp only [List.length_cons, descending, List.filter_cons, hf, incident_head]
    by_cases h : (u == e.1 || u == e.2) = true <;>
      simp [h, encode_cons_nat]

private def emitVertexColor (c : Fin 3) (s : Bits) : Bits :=
  let g := firstFrame s
  let u := afterFrame (afterFrame s)
  delimit (delimit (binary u) ++
    collect (emitPort c) (delimit (delimit (firstFrame g) ++ delimit u) ++ afterFrame g))

private theorem polyEmitVertexColor (c : Fin 3) : IsPolyTime (emitVertexColor c) := by
  have hg := polyFirstFrame
  have hu := polyAfterFrame.comp polyAfterFrame
  exact (polyPack (hu.comp polyBinary)
    ((polyPack (polyPack (hg.comp polyFirstFrame) (hu.comp polyDelimit))
      (hg.comp polyAfterFrame)).comp (polyCollect (polyEmitPort c)))).comp polyDelimit

private def emitVertex (s : Bits) : Bits :=
  emitVertexColor 0 s ++ (emitVertexColor 1 s ++ emitVertexColor 2 s)

private theorem polyEmitVertex : IsPolyTime emitVertex :=
  polyAppend (polyEmitVertexColor _) (polyAppend (polyEmitVertexColor _) (polyEmitVertexColor _))

private theorem palette_eq : List.finRange 3 = [0, 1, 2] := by decide

private theorem encode_cons_rows (r : List ℕ) (rs : List (List ℕ)) :
    bitEncode (r :: rs) = delimit (bitEncode r) ++ bitEncode rs := rfl

private theorem encode_nil_rows : bitEncode ([] : List (List ℕ)) = [] := rfl

private theorem encode_nil_nat : bitEncode ([] : List ℕ) = [] := rfl

private theorem emitVertex_eq (n u : ℕ) (es : List (ℕ × ℕ)) :
    emitVertex (delimit (delimit (unary n) ++ frames (es.map edgePayload)) ++ false :: unary u) =
      bitEncode ((List.finRange 3).map (vertexRow n es u)) := by
  have h (c : Fin 3) : emitVertexColor c
      (delimit (delimit (unary n) ++ frames (es.map edgePayload)) ++ false :: unary u) =
        delimit (bitEncode (vertexRow n es u c)) := by
    change emitVertexColor c (delimit _ ++ (delimit [] ++ unary u)) = _
    rw [emitVertexColor, firstFrame_delimit, afterFrame_delimit, afterFrame_delimit,
      firstFrame_delimit, afterFrame_delimit, vertexPorts_eq, vertexRow, encode_cons_nat,
      binary_eq, show (unary u).length = u by simp [unary]]
    rfl
  rw [emitVertex, h, h, h, palette_eq]
  simp only [List.map_cons, List.map_nil, encode_cons_rows, encode_nil_rows, List.append_nil]

private def emitSpareColor (c : Fin 3) (s : Bits) : Bits :=
  delimit (portBits c (firstFrame s) (afterFrame (afterFrame s)))

private theorem polyEmitSpareColor (c : Fin 3) : IsPolyTime (emitSpareColor c) :=
  (polyPort c polyFirstFrame (polyAfterFrame.comp polyAfterFrame)).comp polyDelimit

private def emitSpare (s : Bits) : Bits :=
  emitSpareColor 0 s ++ (emitSpareColor 1 s ++ emitSpareColor 2 s)

private theorem polyEmitSpare : IsPolyTime emitSpare :=
  polyAppend (polyEmitSpareColor _) (polyAppend (polyEmitSpareColor _) (polyEmitSpareColor _))

private theorem encode_append_rows (a b : List (List ℕ)) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  induction a with
  | nil => rfl
  | cons r a ih =>
    change delimit (bitEncode r) ++ bitEncode (a ++ b) =
      (delimit (bitEncode r) ++ bitEncode a) ++ bitEncode b
    rw [ih, List.append_assoc]

private theorem vertices_eq (n k : ℕ) (es : List (ℕ × ℕ)) :
    collect emitVertex (delimit (delimit (unary n) ++ frames (es.map edgePayload)) ++ unary k) =
      bitEncode ((descending k).flatMap fun u => (List.finRange 3).map (vertexRow n es u)) := by
  induction k with
  | zero =>
    simpa only [unary, List.replicate_zero, List.append_nil, descending, List.flatMap_nil,
      encode_nil_rows] using
      collect_nil emitVertex (delimit (unary n) ++ frames (es.map edgePayload))
  | succ k ih =>
    have hframe : unary (k + 1) = frames ([] :: List.replicate k []) := by
      rw [unaryFrames (k + 1), List.replicate_succ]
    have hcons : frames ([] :: List.replicate k []) = false :: unary k := by
      rw [unaryFrames k]
      rfl
    rw [hframe, collect_cons, hcons, ← unaryFrames k, emitVertex_eq, ih]
    simp only [descending, List.flatMap_cons, encode_append_rows]

private theorem spares_eq (n : ℕ) (xs : List Bits) :
    collect emitSpare (delimit (unary n) ++ frames xs) =
      bitEncode ((descending xs.length).flatMap fun j => (List.finRange 3).map
        (fun c => [port n j c])) := by
  induction xs with
  | nil =>
    simpa only [frames, List.flatMap_nil, List.append_nil, List.length_nil, descending,
      encode_nil_rows] using collect_nil emitSpare (unary n)
  | cons x xs ih =>
    rw [collect_cons, ih]
    have h (c : Fin 3) : emitSpareColor c (delimit (unary n) ++ frames (x :: xs)) =
        delimit (delimit (bitEncode (port n xs.length c))) := by
      change delimit (portBits c (firstFrame (delimit (unary n) ++ (delimit x ++ frames xs)))
        (afterFrame (afterFrame (delimit (unary n) ++ (delimit x ++ frames xs))))) = _
      rw [firstFrame_delimit, afterFrame_delimit, afterFrame_delimit, portBits_eq]
    rw [emitSpare, h, h, h]
    simp only [List.length_cons, descending, List.flatMap_cons, encode_append_rows, palette_eq,
      List.map_cons, List.map_nil, encode_cons_rows, encode_nil_rows, encode_cons_nat,
      encode_nil_nat, List.append_nil]

private def encodeCover (s : Bits) : Bits :=
  delimit (binary (firstFrame s ++ triple (frameMarks (afterFrame s)))) ++
    (collect emitVertex (delimit s ++ firstFrame s) ++ collect emitSpare s)

private theorem polyEncodeCover : IsPolyTime encodeCover :=
  polyPack
    ((polyAppend polyFirstFrame ((polyAfterFrame.comp polyFrameMarks).comp polyTriple)).comp
      polyBinary)
    (polyAppend ((polyPack polyId polyFirstFrame).comp (polyCollect polyEmitVertex))
      (polyCollect polyEmitSpare))

private theorem encodeCover_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    encodeCover (graphFields (encodeE n es)) = bitEncode (graphInstance n es) := by
  rw [graphFields_eq, encodeCover, firstFrame_delimit, afterFrame_delimit, vertices_eq, spares_eq]
  simp only [binary_eq, List.length_append, triple_length, frameMarks_length, List.length_map,
    unary, List.length_replicate]
  change _ = delimit (bitEncode (n + 3 * es.length)) ++
    bitEncode ((rows n es.length).map (rowElements n es))
  simp [rows, rowElements, List.map_flatMap, List.map_map, encode_append_rows, Function.comp_def]

private theorem graph_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = exactCoverDec (encodeCover (graphFields (encodeE n es))) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, encodeCover_eq]
  simp only [and_iff_right hr, exactCoverDec, bitDecode_bitEncode, decide_eq_true_eq,
    graph_wellFormed, true_and, colorable_iff_exists_colProper hb]
  exact ⟨fun ⟨v, hv⟩ => graph_complete hr hv, graph_sound hb⟩

private theorem reduction : Cslib.Complexity.PolyManyOneRed satDec exactCoverDec := by
  refine ⟨encodeCover ∘ graphFields ∘ reduceCol,
    isPolyTime_reduceCol.comp ((polyScan graphScan (fun _ => []) 0).comp polyEncodeCover), ?_⟩
  intro x
  apply (satDec_eq_col3Dec_reduceCol x).trans
  cases hd : decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, reduceCol, hd, toCol]
    apply graph_correct
    intro e he
    exact (colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  | none =>
    simp only [Function.comp_apply, reduceCol, hd, noCol]
    apply graph_correct
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Helpers

/-- **SAT reduces to EXACT COVER.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), EXACT COVER; R. M. Karp, "Reducibility among combinatorial problems"
(1972). -/
public theorem satDec_polyManyOneRed_exactCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec exactCoverDec
    := by
  exact reduction

end MetaMathlibExt.Complexity.NPComplete.ExactCover
