/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumCommonInducedSubgraphDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to MAXIMUM COMMON INDUCED SUBGRAPH

`satDec_polyManyOneRed_maximumCommonInducedSubgraph` compares the complement of the
literal-occurrence graph with an edgeless graph on as many vertices as there are clauses.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCommonInducedSubgraph

section Helpers

open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.UnaryNat (component run_raw)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Function
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyFromRaw)

private def edges (ps : List (ℕ × ℕ)) (bs : List Bool) : List (ℕ × ℕ) :=
  ((ps.zip bs).filter fun pb => !pb.2).map Prod.fst

private theorem mem_edges {ps : List (ℕ × ℕ)} {bs : List Bool} {e : ℕ × ℕ} :
    e ∈ edges ps bs ↔ (e, false) ∈ ps.zip bs := by
  simp [edges, List.mem_map, List.mem_filter, Prod.exists]

private abbrev instanceOf (k n : ℕ) (bs : List Bool) : MaximumCommonInducedSubgraphInstance :=
  (n, (edges (pairs n) bs).reverse, k, [], k)

private theorem edge_bounds {n : ℕ} {bs : List Bool} {e : ℕ × ℕ}
    (he : e ∈ (edges (pairs n) bs).reverse) : e.1 < e.2 ∧ e.2 < n :=
  mem_pairs.mp (List.of_mem_zip (mem_edges.mp (List.mem_reverse.mp he))).1

private theorem wellFormed_instance (k n : ℕ) (bs : List Bool)
    (hlen : bs.length = (pairs n).length) : WellFormed (instanceOf k n bs) := by
  have hnd : (edges (pairs n) bs).Nodup := by
    apply (List.Sublist.map Prod.fst List.filter_sublist).nodup
    rw [List.map_fst_zip hlen.ge]
    exact pairs_nodup n
  refine ⟨List.nodup_reverse.mpr hnd, ?_, List.nodup_nil, by simp⟩
  intro e he
  obtain ⟨huv, hv⟩ := edge_bounds he
  exact ⟨huv.trans hv, hv, huv.ne, fun hr => (edge_bounds hr).1.not_gt huv⟩

private theorem graphFirst_instance (k n : ℕ) (bs : List Bool)
    (hlen : bs.length = (pairs n).length) :
    GraphFirst (instanceOf k n bs) = (toGraph n bs)ᶜ := by
  ext a b
  change (edgeGraph n (edges (pairs n) bs).reverse).Adj a b ↔ ((toGraph n bs)ᶜ).Adj a b
  wlog hab : a ≤ b generalizing a b
  · rw [SimpleGraph.adj_comm (G := edgeGraph _ _), SimpleGraph.adj_comm (G := (toGraph n bs)ᶜ)]
    exact this b a (le_of_not_ge hab)
  by_cases h : a = b
  · subst b
    simp
  have hlt : (a : ℕ) < b := lt_of_le_of_ne hab (Fin.val_ne_of_ne h)
  have hrev : ((b : ℕ), (a : ℕ)) ∉ edges (pairs n) bs := fun hm =>
    (edge_bounds (List.mem_reverse.mpr hm)).1.not_gt hlt
  have hkeys : ((pairs n).zip bs).map Prod.fst = pairs n := List.map_fst_zip hlen.ge
  let e : ℕ × ℕ := (a, b)
  have hb : (e, adjBits n bs a b) ∈ (pairs n).zip bs := by
    obtain ⟨⟨p, bit⟩, hm, hp⟩ := List.mem_map.mp
      (show e ∈ ((pairs n).zip bs).map Prod.fst by rw [hkeys]; exact mem_pairs.mpr ⟨hlt, b.isLt⟩)
    change p = e at hp
    subst p
    have hl := KGVerify.lookup_of_mem (by rw [hkeys]; exact pairs_nodup n) hm
    simpa [adjBits, min_eq_left hlt.le, max_eq_right hlt.le, ← show e = (a.val, b.val) from rfl,
      hl] using hm
  have hbit : (e, false) ∈ (pairs n).zip bs ↔ adjBits n bs a b = false := by
    refine ⟨fun hm => ?_, fun he => he ▸ hb⟩
    have hn : (((pairs n).zip bs).map Prod.fst).Nodup := by rw [hkeys]; exact pairs_nodup n
    exact Option.some.inj ((KGVerify.lookup_of_mem hn hb).symm.trans
      (KGVerify.lookup_of_mem hn hm))
  change (a ≠ b ∧ ((a.val, b.val) ∈ _ ∨ (b.val, a.val) ∈ _)) ↔
    a ≠ b ∧ ¬ (a ≠ b ∧ adjBits n bs a b = true)
  simpa [h, hrev, mem_edges, e] using hbit

private theorem feasible_instance (k n : ℕ) (bs : List Bool) :
    MaximumCommonInducedSubgraphFeasible (instanceOf k n bs) ↔
      ∃ A : Finset (Fin n), (GraphFirst (instanceOf k n bs)).IsNIndepSet k A := by
  classical
  have hempty (x y : Fin k) : ¬ (GraphSecond (instanceOf k n bs)).Adj x y := by
    simp [GraphSecond, instanceOf, edgeGraph]
  constructor
  · rintro ⟨A, B, hA, hB, f, _, hf⟩
    have hb : B.card ≤ k := by simpa only [Fintype.card_fin] using Finset.card_le_univ B
    have hc : A.card = k := by change k ≤ A.card at hA; omega
    refine ⟨A, ?_, hc⟩
    intro a ha b hb' _
    exact fun hab => hempty _ _ ((hf ⟨a, ha⟩ ⟨b, hb'⟩).mp hab)
  · rintro ⟨A, hA, hc⟩
    let B : Finset (Fin k) := Finset.univ
    have hB : B.card = A.card := by simpa only [B, Finset.card_univ, Fintype.card_fin] using hc.symm
    let f : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simpa using hB.symm)
    refine ⟨A, B, hc.ge, hB, f, f.bijective, fun a b => ?_⟩
    have ha : ¬ (GraphFirst (instanceOf k n bs)).Adj a b := by
      by_cases h : a.val = b.val
      · simpa only [h] using (GraphFirst (instanceOf k n bs)).loopless.irrefl b.val
      · exact hA a.2 b.2 h
    exact iff_of_false ha (hempty _ _)

private theorem decision_instance (k n : ℕ) (bs : List Bool)
    (hlen : bs.length = (pairs n).length) :
    cliqueDec (encodeKG k n bs) =
      maximumCommonInducedSubgraphDec (bitEncode (instanceOf k n bs)) := by
  rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true]
  simp [maximumCommonInducedSubgraphDec, bitDecode_bitEncode, hlen, wellFormed_instance k n bs hlen,
    feasible_instance, graphFirst_instance k n bs hlen]

private def binaryLength (s : List Bool) : List Bool := Computability.encodeNat s.length

private theorem polyBinaryLength : IsPolyTime binaryLength := by
  apply Cslib.Complexity.Host.isPolyTime_reduction
    (c := component false) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    binaryLength (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S : (k : EmitSS.K) → List (EmitSS.Γ k) :=
    update (fun _ => []) EmitSS.K.A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := run_raw x.length [] false S
    (by simp [S, TM2Program.cnt, List.map_const']) (by simp [S]) (by simp [S])
    (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [S, List.map_const'] using hr, by simpa [binaryLength] using ho⟩

private def pack (x y : List Bool) : List Bool := delimit x ++ y

private def payload : List Bool → List Bool := field true false

private def suffix : List Bool → List Bool := field false true

@[simp] private theorem payload_pack (x y : List Bool) : payload (pack x y) = x := by
  simp [payload, pack, field_delimit]

@[simp] private theorem suffix_pack (x y : List Bool) : suffix (pack x y) = y := by
  simp [suffix, pack, field_delimit]

private theorem polyPayload : IsPolyTime payload := polyField true false

private theorem polySuffix : IsPolyTime suffix := polyField false true

-- Keep the vertex count and pair indices in unary. The output holds canonical edge frames
-- in reverse traversal order, so each newly selected edge can be prepended.
private structure ScanState where
  width : List Bool
  left : List Bool
  right : List Bool
  bits : List Bool
  output : List Bool

private def stateCode (s : ScanState) : List Bool :=
  pack s.width (pack s.left (pack s.right (pack s.bits s.output)))

private instance : BitstringEncoding ScanState where
  encode := stateCode
  decode x := do
    let (n, x) ← undelimit x
    let (i, x) ← undelimit x
    let (j, x) ← undelimit x
    let (bits, out) ← undelimit x
    return ⟨n, i, j, bits, out⟩
  decode_encode s := by cases s; simp [stateCode, pack]

private theorem stateLength (s : ScanState) :
    (bitEncode s).length = 2 * (s.width.length + s.left.length + s.right.length +
      s.bits.length) + 4 + s.output.length := by
  change (stateCode s).length = _
  simp [stateCode, pack]
  omega

private def step (s : ScanState) : ScanState :=
  if s.bits.isEmpty then s else
    let last := s.right.length = s.left.length + 1
    ⟨s.width, if last then true :: s.left else s.left,
      if last then s.width.tail else s.right.tail, s.bits.tail,
      if s.bits.headD true then s.output else
        pack (pack (binaryLength s.left) (binaryLength s.right)) s.output⟩

private theorem polyStep : IsPolyTime step := by
  let n := payload
  let i := payload ∘ suffix
  let j := payload ∘ suffix ∘ suffix
  let bs := payload ∘ suffix ∘ suffix ∘ suffix
  let out := suffix ∘ suffix ∘ suffix ∘ suffix
  have hn : IsPolyTime n := polyPayload
  have hi : IsPolyTime i := polySuffix.comp polyPayload
  have hj : IsPolyTime j := polySuffix.comp (polySuffix.comp polyPayload)
  have hb : IsPolyTime bs := polySuffix.comp (polySuffix.comp (polySuffix.comp polyPayload))
  have ho : IsPolyTime out := polySuffix.comp (polySuffix.comp (polySuffix.comp polySuffix))
  have hid : IsPolyTime (fun x : List Bool => x) := by
    simpa [Function.comp_def, show ∀ x, field true true (delimit x) = x from
      fun x => by simpa using field_delimit true true x []] using
      (polyDelimit.comp (polyField true true))
  have hcons : IsPolyTime (fun x : List Bool => true :: x) :=
    polyAppend (polyConst [true]) hid
  have heq := polyNatEq (hj.comp polyBinaryLength) ((hi.comp hcons).comp polyBinaryLength)
  have ht := polyHead hb
  let last := fun x => decide (Computability.decodeNat (binaryLength (j x)) =
    Computability.decodeNat (binaryLength (true :: i x)))
  let f := fun x => if (bs x).isEmpty then x else
    pack (n x) (pack (if last x then true :: i x else i x)
      (pack (if last x then (n x).tail else (j x).tail)
        (pack (bs x).tail (if (bs x).headD false then out x else
          pack (pack (binaryLength (i x)) (binaryLength (j x))) (out x)))))
  have hf : IsPolyTime f := polyIte (hb.comp polyIsEmpty) hid
    (polyPack hn (polyPack (polyIte heq (hi.comp hcons) hi)
      (polyPack (polyIte heq (hn.comp polyTail) (hj.comp polyTail))
        (polyPack (hb.comp polyTail)
          (polyIte ht ho (polyPack (polyPack (hi.comp polyBinaryLength)
            (hj.comp polyBinaryLength)) ho))))))
  apply polyEncoded hf
  intro s
  change f (stateCode s) = stateCode (step s)
  cases h : s.bits with
  | nil => simp [f, n, i, j, bs, out, step, stateCode, h, Function.comp_def]
  | cons b t =>
    cases b <;>
      simp [f, n, i, j, bs, out, last, binaryLength, step, stateCode, h, Function.comp_def,
        Computability.decode_encodeNat]

private def counterBound (s : ScanState) : ℕ :=
  max s.width.length (max s.left.length s.right.length)

private theorem tail_length_le (s : List Bool) : s.tail.length ≤ s.length := by
  cases s <;> simp

private theorem counterBound_step (s : ScanState) : counterBound (step s) ≤ counterBound s + 1 := by
  unfold step
  split
  · omega
  · dsimp only
    have hn := tail_length_le s.width
    have hj := tail_length_le s.right
    unfold counterBound
    by_cases h : s.right.length = s.left.length + 1 <;> simp [h] <;> omega

private theorem growth_step (s : ScanState) :
    (bitEncode (step s)).length ≤ (bitEncode s).length + 24 * (counterBound s + 1) := by
  unfold step
  split
  · omega
  · rw [stateLength]
    dsimp only
    have hn := tail_length_le s.width
    have hj := tail_length_le s.right
    have hb := tail_length_le s.bits
    have hi' := EmitSS.encodeNat_length_le s.left.length
    have hj' := EmitSS.encodeNat_length_le s.right.length
    have hk' := EmitSS.encodeNat_length_le (s.left.length + 1)
    rw [stateLength]
    by_cases h : s.right.length = s.left.length + 1 <;>
      cases s.bits.headD true <;>
      simp [h, pack, binaryLength, counterBound, -BinaryNatEncoding.length_encodeNat] <;> omega

private theorem length_iterates (s : ScanState) (t : ℕ)
    (ht : t ≤ (bitEncode s).length + 1) :
    (bitEncode (step^[t] s)).length ≤ 50 * ((bitEncode s).length + 1) ^ 2 := by
  let N := (bitEncode s).length
  have hc : counterBound s ≤ N := by
    dsimp [N]
    rw [stateLength]
    simp [counterBound]
    omega
  have hc' (u : ℕ) : counterBound (step^[u] s) ≤ N + u := by
    induction u with
    | zero => simpa using hc
    | succ u ih =>
      rw [iterate_succ_apply']
      have := counterBound_step (step^[u] s)
      omega
  have hl (u : ℕ) (hu : u ≤ N + 1) :
      (bitEncode (step^[u] s)).length ≤ N + u * (48 * N + 48) := by
    induction u with
    | zero => simp [N]
    | succ u ih =>
      rw [iterate_succ_apply', Nat.succ_mul]
      have h₁ := growth_step (step^[u] s)
      have h₂ := hc' u
      have h₃ := ih (by omega)
      omega
  have hmul := Nat.mul_le_mul_right (48 * N + 48) ht
  have hlen := hl t ht
  change _ ≤ 50 * (N + 1) ^ 2
  nlinarith

-- Reuse the bounded iteration machine with a quadratic bound on its intermediate encodings.
open MetaMathlibExt.TM2Iteration MetaMathlibExt.TM2Composition Turing in
private theorem polyIterate :
    IsPolyTime (fun s : ScanState => step^[(bitEncode s).length + 1] s) := by
  obtain ⟨h⟩ := polyStep
  let L : Polynomial ℕ := Polynomial.C 50 * (Polynomial.X + 1) ^ 2
  refine ⟨{ tm := iterTM h.tm (glue h h)
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
              (h.time.comp L + Polynomial.C 4 * L + Polynomial.C 3)
            outputsFun := fun b => Classical.choice ?_ }⟩
  let N := (bitEncode b).length
  let φ := glue h h
  have hN : (inp h b).length = N := by rw [inp, List.length_map]; rfl
  have P₁ := cnt_loop φ (inp h b) h.tm.initialState none (initList h.tm (inp h b)).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at P₁
  have P₂ := rst_loop φ ((inp h b).reverse ++ []) h.tm.initialState none (fun _ => [])
    ((inp h b).reverse ++ [])
  have ht : ((inp h b).reverse ++ []).reverse ++ (fun _ => []) h.tm.k₀ = inp h b := by simp
  rw [ht, update_nil_eq_initList] at P₂
  obtain ⟨s, hs, P₃⟩ := run_loop h (L.eval N) N b ((inp h b).reverse ++ [])
    (by simp [hN]) (fun i hi => by
      change (bitEncode (step^[i] b)).length ≤ L.eval N
      simpa [L, N] using length_iterates b i hi)
  refine ⟨⟨⟨s + (2 * ((inp h b).reverse ++ []).length + 1) + (2 * (inp h b).length + 1), ?_⟩, ?_⟩⟩
  · change (flip bind (iterTM h.tm φ).step)^[_]
        (some (initList (iterTM h.tm φ) (inp h b))) =
      some (haltList (iterTM h.tm φ) (out h (step^[N + 1] b)))
    rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog h.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (prog h.tm φ)))]
    erw [P₁, P₂]
    exact P₃
  · change _ ≤ (Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
        (h.time.comp L + Polynomial.C 4 * L + Polynomial.C 3)).eval N
    simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    change s ≤ (N + 1) * (h.time.eval (L.eval N) + 4 * L.eval N + 3) at hs
    omega

-- A row visits the higher endpoint in descending order.
private def row (i : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | r + 1 => (i, i + (r + 1)) :: row i r

private def rows (i : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | r + 1 => row i (r + 1) ++ rows (i + 1) r

private theorem row_range (i r : ℕ) :
    row i r = (List.range r).reverse.map fun j => (i, i + (j + 1)) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [row, List.range_succ, ih]

private theorem rows_shift (i r : ℕ) :
    (rows i r).map (fun p => (p.1 + 1, p.2 + 1)) = rows (i + 1) r := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [rows, List.map_append, ih, rows]
    congr 1
    simp [row_range, Function.comp_def, Nat.add_comm, Nat.add_left_comm]

private theorem pairs_rows (n : ℕ) : pairs n = rows 0 (n - 1) := by
  cases n with
  | zero => rfl
  | succ n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      change pairs (n + 1 + 1) = row 0 (n + 1) ++ rows 1 n
      rw [KGVerify.pairs_succ, ih, rows_shift, row_range]
      simp

private def register (n i j : ℕ) (bs out : List Bool) : ScanState :=
  ⟨List.replicate n true, List.replicate i true, List.replicate j true, bs, out⟩

private def edgeFrame (i j : ℕ) (out : List Bool) : List Bool :=
  pack (bitEncode ((i, j) : ℕ × ℕ)) out

private theorem step_register (n i j : ℕ) (b : Bool) (bs out : List Bool) :
    step (register n i j (b :: bs) out) =
      register n (if j = i + 1 then i + 1 else i) (if j = i + 1 then n - 1 else j - 1) bs
        (if b then out else edgeFrame i j out) := by
  cases b <;> by_cases h : j = i + 1 <;>
    simp [step, register, h, edgeFrame, pack, binaryLength, List.replicate_succ] <;> rfl

private theorem empty_iterate (s : ScanState) (h : s.bits = []) (t : ℕ) :
    step^[t] s = s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply', ih]; simp [step, h]

private theorem edge_reverse_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) (out : List Bool) :
    bitEncode ((e :: es).reverse) ++ out = bitEncode es.reverse ++ edgeFrame e.1 e.2 out := by
  change (((e :: es).reverse.map bitEncode).map delimit).flatten ++ out =
    ((es.reverse.map bitEncode).map delimit).flatten ++ edgeFrame e.1 e.2 out
  simp [edgeFrame, pack, List.append_assoc]

-- Starting partway through a row leaves its remaining pairs followed by all later rows.
private theorem register_compute (n : ℕ) (bs : List Bool) :
    ∀ (i r : ℕ) (out : List Bool), r ≤ n - (i + 1) → (r = 0 → n ≤ i + 2) →
      bs.length = (row i r ++ rows (i + 1) (n - (i + 2))).length →
      (step^[bs.length] (register n i (i + r) bs out)).output =
        bitEncode (edges (row i r ++ rows (i + 1) (n - (i + 2))) bs).reverse ++ out := by
  induction bs with
  | nil =>
    intros
    simp [edges, register]
    rfl
  | cons b bs ih =>
    intro i r out hr hz hlen
    cases r with
    | zero =>
      have hn := hz rfl
      have he : n - (i + 2) = 0 := by omega
      simp [row, rows, he] at hlen
    | succ r =>
      rw [List.length_cons, iterate_succ_apply, step_register]
      simp only [row, List.cons_append, List.length_cons, Nat.add_right_cancel_iff] at hlen ⊢
      let acc := if b then out else edgeFrame i (i + (r + 1)) out
      have hm :
          (step^[bs.length] (register n (if i + (r + 1) = i + 1 then i + 1 else i)
            (if i + (r + 1) = i + 1 then n - 1 else i + (r + 1) - 1) bs acc)).output =
          bitEncode (edges (row i r ++ rows (i + 1) (n - (i + 2))) bs).reverse ++ acc := by
        cases r with
        | zero =>
          simp only [Nat.zero_add, ↓reduceIte, row, List.nil_append] at hlen ⊢
          have hn : n - 1 = i + 1 + (n - (i + 2)) := by omega
          have hd : rows (i + 1) (n - (i + 2)) =
              row (i + 1) (n - (i + 2)) ++ rows (i + 1 + 1) (n - (i + 1 + 2)) := by
            cases he : n - (i + 2) with
            | zero =>
              have hh : n - (i + 1 + 2) = 0 := by omega
              simp [rows, row, hh]
            | succ u =>
              have hh : n - (i + 1 + 2) = u := by omega
              simp [rows, hh]
          rw [hn, hd]
          exact ih (i + 1) (n - (i + 2)) acc (by omega) (by omega) (by rwa [← hd])
        | succ r =>
          have hne : i + (r + 1 + 1) ≠ i + 1 := by omega
          have hsub : i + (r + 1 + 1) - 1 = i + (r + 1) := by omega
          simp only [hne, ite_false, hsub]
          exact ih i (r + 1) acc (by omega) (by omega) hlen
      change (step^[bs.length] (register n _ _ bs acc)).output = _
      rw [hm]
      cases b with
      | false => simpa [edges, acc] using
          (edge_reverse_cons (i, i + (r + 1))
            (edges (row i r ++ rows (i + 1) (n - (i + 2))) bs) out).symm
      | true => rfl

private theorem register_finish (n : ℕ) (bs : List Bool) (h : bs.length = (pairs n).length) :
    (step^[(bitEncode (register n 0 (n - 1) bs [])).length + 1]
      (register n 0 (n - 1) bs [])).output = bitEncode (edges (pairs n) bs).reverse := by
  have hd : pairs n = row 0 (n - 1) ++ rows (0 + 1) (n - (0 + 2)) := by
    rw [pairs_rows]
    cases n with
    | zero => rfl
    | succ n => cases n <;> rfl
  let s := register n 0 (n - 1) bs []
  have hs : bs.length ≤ (bitEncode s).length + 1 := by
    rw [stateLength]
    simp [s, register]
    omega
  have hdropped (t : ℕ) : (step^[t] s).bits = bs.drop t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [iterate_succ_apply', step]
      split
      · next hz =>
        have hnil : bs.drop t = [] := by simpa [ih] using hz
        rw [ih, ← List.tail_drop, hnil]
        rfl
      · dsimp only
        rw [ih, List.tail_drop]
  have hnil : (step^[bs.length] s).bits = [] := by simp [hdropped]
  rw [show (bitEncode s).length + 1 = ((bitEncode s).length + 1 - bs.length) + bs.length by omega,
    iterate_add_apply, empty_iterate _ hnil]
  simpa [hd, s] using register_compute n bs 0 (n - 1) [] (by omega) (by omega)
    (h.trans (congrArg List.length hd))

private def unaryStep (head : Bool) (past : Bool) (b : Bool) : Bool × List Bool :=
  (past || !b, if past then (if head then [] else [b]) else if head && b then [true] else [])

private def unary (head : Bool) : List Bool → List Bool :=
  scan (unaryStep head) (fun _ => []) false

private theorem unary_encode (head : Bool) (n : ℕ) (r : List Bool) :
    unary head (List.replicate n true ++ false :: r) =
      if head then List.replicate n true else r := by
  have hp : ∀ r, scan (unaryStep head) (fun _ => []) true r = if head then [] else r := by
    intro r
    induction r with
    | nil => cases head <;> rfl
    | cons b r ih => cases head <;> simp_all [scan, unaryStep]
  induction n with
  | zero => cases head <;> simpa [unary, scan, unaryStep] using hp r
  | succ n ih => cases head <;> simp_all [unary, scan, unaryStep, List.replicate_succ]

private def initialRegisters (x : List Bool) : ScanState :=
  let n := unary true (unary false x)
  ⟨n, [], n.tail, unary false (unary false x), []⟩

private theorem polyInitialize : IsPolyTime initialRegisters := by
  let polyUnary (h : Bool) : IsPolyTime (unary h) := polyScan _ _ _
  let hn := (polyUnary false).comp (polyUnary true)
  let hb := (polyUnary false).comp (polyUnary false)
  let he := polyConst []
  apply polyDecode
  exact polyPack hn (polyPack he (polyPack (hn.comp polyTail) (polyPack hb he)))

private theorem polyOutput : IsPolyTime (fun s : ScanState => s.output) := by
  apply polyFromRaw (polySuffix.comp (polySuffix.comp (polySuffix.comp polySuffix)))
  intro s
  change suffix (suffix (suffix (suffix (stateCode s)))) = _
  simp [stateCode]

private def collect (x : List Bool) : List Bool :=
  let s := initialRegisters x
  (step^[(bitEncode s).length + 1] s).output

private theorem polyCollect : IsPolyTime collect :=
  polyInitialize.comp (polyIterate.comp polyOutput)

private def convert (x : List Bool) : List Bool :=
  let k := binaryLength (unary true x)
  pack (binaryLength (unary true (unary false x))) (pack (collect x) (pack k (false :: k)))

private theorem polyConvert : IsPolyTime convert := by
  let polyUnary (h : Bool) : IsPolyTime (unary h) := polyScan _ _ _
  let hk := (polyUnary true).comp polyBinaryLength
  let hn := ((polyUnary false).comp (polyUnary true)).comp polyBinaryLength
  exact polyPack hn (polyPack polyCollect (polyPack hk (polyAppend
    (polyConst [false]) hk)))

private theorem convert_correct (k n : ℕ) (bs : List Bool) (h : bs.length = (pairs n).length) :
    convert (encodeKG k n bs) = bitEncode (instanceOf k n bs) := by
  have hi : initialRegisters (encodeKG k n bs) = register n 0 (n - 1) bs [] := by
    simp [initialRegisters, encodeKG, unary_encode, register, List.tail_replicate]
  have hc : collect (encodeKG k n bs) = bitEncode (edges (pairs n) bs).reverse := by
    unfold collect
    rw [hi, register_finish n bs h]
  unfold convert
  rw [hc]
  simp only [encodeKG, unary_encode, Bool.false_eq_true, ite_true, ite_false, List.length_replicate,
    binaryLength]
  rfl

end Helpers

/-- **SAT reduces to MAXIMUM COMMON INDUCED SUBGRAPH.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MAXIMUM COMMON INDUCED SUBGRAPH. -/
public theorem satDec_polyManyOneRed_maximumCommonInducedSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumCommonInducedSubgraphDec
    := by
      refine ⟨convert ∘ Cslib.Complexity.Karp.reduceClique,
        Cslib.Complexity.Karp.isPolyTime_reduceClique.comp polyConvert, ?_⟩
      intro x
      rw [Cslib.Complexity.Karp.satDec_eq_cliqueDec_reduceClique, Function.comp_apply]
      cases h : Cslib.CookLevin.decodeCNF x with
      | none =>
        simp only [Cslib.Complexity.Karp.reduceClique, h, Cslib.Complexity.Karp.noKG]
        rw [convert_correct 1 0 [] rfl, decision_instance 1 0 [] rfl]
      | some φ =>
        simp only [Cslib.Complexity.Karp.reduceClique, h, Cslib.Complexity.Karp.toClique]
        have hlen : (Cslib.Complexity.Karp.cliqueBits φ).length =
            (Cslib.Complexity.Karp.pairs (Cslib.Complexity.Karp.occs φ).length).length := by
          simp [Cslib.Complexity.Karp.cliqueBits]
        rw [convert_correct _ _ _ hlen, decision_instance _ _ _ hlen]

end MetaMathlibExt.Complexity.NPComplete.MaximumCommonInducedSubgraph
