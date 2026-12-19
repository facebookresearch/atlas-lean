/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DirectedHamiltonianPathDefs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to DIRECTED HAMILTONIAN PATH

`satDec_polyManyOneRed_directedHamiltonianPath` composes the reduction from SAT to Hamiltonian
path with fixed endpoints (`Cslib.Complexity.Karp.reduceHam`) with a polynomial-time map that
forgets the two endpoints and re-encodes the digraph. In the graph built from a formula the source
has no incoming arc and the target has no outgoing arc, so every Hamiltonian path runs between
them.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedHamiltonianPath

open HamiltonianCycleDirected (HamiltonianCycleDirectedInstance WellFormed)

section Helpers

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Complexity.KeyTheorems.PHCollapse (Bits polyConst polyDecode polyEncode)
open Turing Function TM2Composition TM2Iteration

-- A pass consumes part of a unary stream and appends a block of binary output.
-- The output can grow by more than a constant, so use the machine's loop bound
-- with a quadratic bound on intermediate lengths.
private structure Tape where
  rest : Bits
  acc : Bits

private instance : BitstringEncoding Tape where
  encode z := delimit z.rest ++ z.acc
  decode x := (undelimit x).map fun p => ⟨p.1, p.2⟩
  decode_encode z := by simp

private theorem tape_len (z : Tape) :
    (bitEncode z).length = 2 * z.rest.length + 1 + z.acc.length := by
  change (delimit z.rest ++ z.acc).length = _
  rw [List.length_append, length_delimit]

private def loop (f : Tape → Tape) (z : Tape) := f^[(bitEncode z).length + 1] z

private theorem loop_poly {f : Tape → Tape} (hf : IsPolyTime f)
    (hb : ∀ z, (f z).rest.length ≤ z.rest.length ∧
      (f z).acc.length ≤ z.acc.length + 100 * (z.rest.length + 1)) :
    IsPolyTime (loop f) := by
  obtain ⟨h⟩ : Nonempty (TM2ComputableInPolyTime bitEncode bitEncode f) := hf
  let L : Polynomial ℕ := Polynomial.X + Polynomial.C 100 * (Polynomial.X + 1) ^ 2
  let T := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (h.time.comp L + Polynomial.C 4 * L + Polynomial.C 3)
  refine ⟨{ tm := iterTM h.tm (glue h h)
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := T
            outputsFun := fun b => Classical.choice ?_ }⟩
  set N := (bitEncode b).length with hNdef
  have bound (i : ℕ) : (f^[i] b).rest.length ≤ b.rest.length ∧
      (bitEncode (f^[i] b)).length ≤ N + i * (100 * (N + 1)) := by
    induction i with
    | zero => simp [N]
    | succ i ih =>
      have := hb (f^[i] b)
      rw [iterate_succ_apply', Nat.succ_mul]
      simp only [tape_len] at hNdef ih ⊢
      omega
  let φ := glue h h
  have hN : (inp h b).length = N := by simp [inp, N]
  have P₁ := cnt_loop φ (inp h b) h.tm.initialState none (initList h.tm (inp h b)).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at P₁
  have P₂ := rst_loop φ ((inp h b).reverse ++ []) h.tm.initialState none (fun _ => [])
    ((inp h b).reverse ++ [])
  have ht : ((inp h b).reverse ++ []).reverse ++ (fun _ => ([] : List (X h.tm))) h.tm.k₀ =
      inp h b := by simp
  rw [ht, update_nil_eq_initList] at P₂
  obtain ⟨s', hs', P₃⟩ := run_loop h (L.eval N) N b ((inp h b).reverse ++ [])
    (by simp [hN]) (fun i hi => by
      refine (bound i).2.trans ?_
      simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_pow]
      have := Nat.mul_le_mul_right (100 * (N + 1)) hi
      nlinarith)
  refine ⟨⟨⟨s' + (2 * ((inp h b).reverse ++ []).length + 1) +
    (2 * (inp h b).length + 1), ?_⟩, ?_⟩⟩
  · change (flip bind (TM2.step (prog h.tm φ)))^[_]
      (some (initList (iterTM h.tm φ) (inp h b))) =
        some (haltList (iterTM h.tm φ) (out h (f^[N + 1] b)))
    rw [initList_iterTM, haltList_iterTM]
    erw [iterate_add_apply (flip bind (TM2.step (prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (prog h.tm φ)))]
    erw [P₁, P₂]
    exact P₃
  · change _ ≤ T.eval N
    simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN]
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
    omega

private def applyLoop (f : Tape → Tape) (x : Bits) := (loop f ⟨x, []⟩).acc

private theorem applyLoop_poly {f : Tape → Tape} (hf : IsPolyTime f)
    (hb : ∀ z, (f z).rest.length ≤ z.rest.length ∧
      (f z).acc.length ≤ z.acc.length + 100 * (z.rest.length + 1)) :
    IsPolyTime (applyLoop f) := by
  have hi : IsPolyTime (fun x : Bits => Tape.mk x []) := by
    apply polyDecode
    exact polyAppend polyDelimit (polyConst [])
  have he : IsPolyTime Tape.acc := by
    convert polyEncode.comp (polyField false true) using 1
    funext z
    change _ = field false true (delimit z.rest ++ z.acc)
    simp [field_delimit]
  exact (hi.comp (loop_poly hf hb)).comp he

private theorem step_poly {d : Bits → Bits} {a : Bits → Bits → Bits}
    (hd : IsPolyTime d)
    (ha : ∀ {r o : Bits → Bits}, IsPolyTime r → IsPolyTime o →
      IsPolyTime (fun x => a (r x) (o x))) :
    IsPolyTime (fun z : Tape => Tape.mk (d z.rest) (a z.rest z.acc)) := by
  apply polyEncoded (polyAppend (((polyField true false).comp hd).comp polyDelimit)
    (ha (polyField true false) (polyField false true)))
  intro z
  change delimit (d (field true false (delimit z.rest ++ z.acc))) ++
    a (field true false (delimit z.rest ++ z.acc)) (field false true (delimit z.rest ++ z.acc)) =
      delimit (d z.rest) ++ a z.rest z.acc
  simp [field_delimit]

open Cslib.Complexity.ClosestBinarySucc

private def flag (x : Bits) := [!x.isEmpty]

private theorem flag_poly : IsPolyTime flag := by
  let step (_ _ : Bool) : Bool × Bits := (true, [])
  have h (x : Bits) (q : Bool) : scan step (fun b => [b]) q x = [q || !x.isEmpty] := by
    induction x generalizing q <;> simp [scan, step, *]
  convert polyScan step (fun b => [b]) false using 1
  funext x
  simp [flag, h]

private def conditional (inc : Bool) : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some b, c => if inc then (some (b && c), [xor b c])
    else (some b, if b then [c] else [])

private def finish (inc : Bool) (q : Option Bool) : Bits :=
  if inc && q == some true then [true] else []

private theorem conditional_poly (inc : Bool) {r o : Bits → Bits}
    (hr : IsPolyTime r) (ho : IsPolyTime o) :
    IsPolyTime (fun x => if (r x).isEmpty then (if inc then o x else [])
      else (if inc then incBits (o x) else o x)) := by
  have keep (l : Bits) : scan (conditional true) (finish true) (some false) l = l := by
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp [scan, conditional, ih]
  have carry (l : Bits) : scan (conditional true) (finish true) (some true) l = incBits l := by
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp [scan, conditional, incBits, keep, ih]
  have gate (b : Bool) (l : Bits) :
      scan (conditional false) (finish false) (some b) l = if b then l else [] := by
    induction l with
    | nil => cases b <;> rfl
    | cons c l ih => cases b <;> simp_all [scan, conditional]
  convert (polyAppend (hr.comp flag_poly) ho).comp
    (polyScan (conditional inc) (finish inc) none) using 1
  funext x
  cases inc <;> cases h : (r x).isEmpty <;>
    simp [flag, h, scan, conditional, keep, carry, gate]

private def skip (first : Bool) : Bool → Bool → Bool × Bits
  | false, b => (false, if first then [] else [b])
  | true, b => (b, if first && b then [true] else [])

private def front (x : Bits) := x.takeWhile id
private def more (x : Bits) := (x.dropWhile id).tail

private theorem skip_poly (first : Bool) :
    IsPolyTime (if first then front else more) := by
  have h (x : Bits) : scan (skip first) (fun _ => []) false x = if first then [] else x := by
    induction x with
    | nil => cases first <;> rfl
    | cons b x ih => cases first <;> simp_all [scan, skip]
  convert polyScan (skip first) (fun _ => []) true using 1
  funext x
  induction x with
  | nil => cases first <;> rfl
  | cons b x ih => cases first <;> cases b <;> simp_all [scan, skip, front, more]

private theorem front_poly : IsPolyTime front := skip_poly true
private theorem more_poly : IsPolyTime more := skip_poly false

private theorem tail_poly : IsPolyTime (List.tail (α := Bool)) := by
  let st (q b : Bool) : Bool × Bits := (true, if q then [b] else [])
  have h (x : Bits) : scan st (fun _ => []) true x = x := by
    induction x <;> simp [scan, st, *]
  convert polyScan st (fun _ => []) false using 1
  funext x
  cases x <;> simp [scan, st, h]

private def countStep (z : Tape) : Tape :=
  ⟨z.rest.tail, if z.rest.isEmpty then z.acc else incBits z.acc⟩

private theorem count_poly : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  have step : IsPolyTime countStep := by
    apply step_poly (d := List.tail) (a := fun r o => if r.isEmpty then o else incBits o) tail_poly
    intro r o hr ho
    exact conditional_poly true hr ho
  have size (l : Bits) : (incBits l).length ≤ l.length + 1 := by
    induction l with
    | nil => decide
    | cons b l ih =>
      cases b <;> simp [incBits]
      omega
  have run (r : Bits) (n k : ℕ) (hk : r.length ≤ k) :
      (countStep^[k] ⟨r, bitEncode n⟩).acc = bitEncode (n + r.length) := by
    induction k generalizing r n with
    | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)]
    | succ k ih =>
      rw [iterate_succ_apply]
      cases r with
      | nil => exact ih [] n (by simp)
      | cons b r =>
        change (countStep^[k] ⟨r, incBits (Computability.encodeNat n)⟩).acc = _
        rw [incBits_encodeNat]
        exact (ih r (n + 1) (by simpa using hk)).trans (by congr 1; simp; omega)
  convert applyLoop_poly step (fun z => by
    have := size z.acc
    simp only [countStep, List.length_tail]
    split <;> omega) using 1
  funext x
  have hr := (run x 0 ((bitEncode (Tape.mk x [])).length + 1)
    (by rw [tape_len]; simp; omega)).symm
  rw [Nat.zero_add] at hr
  exact hr

private def emitStep (d e : Bits → Bits) (z : Tape) : Tape :=
  ⟨d z.rest, z.acc ++ (if z.rest.isEmpty then [] else e z.rest)⟩

private theorem emit_poly {d e : Bits → Bits} (hd : IsPolyTime d) (he : IsPolyTime e)
    (hd' : ∀ r, (d r).length ≤ r.length)
    (he' : ∀ r, (e r).length ≤ 100 * (r.length + 1)) :
    IsPolyTime (applyLoop (emitStep d e)) := by
  apply applyLoop_poly
  · apply step_poly (d := d) (a := fun r o => o ++ if r.isEmpty then [] else e r) hd
    intro r o hr ho
    exact polyAppend ho (conditional_poly false hr (hr.comp he))
  · intro z
    refine ⟨hd' _, ?_⟩
    simp only [emitStep, List.length_append]
    split
    · simp
    · exact Nat.add_le_add_left (he' _) _

private theorem emit_done {d e : Bits → Bits} (hd : d [] = []) (o : Bits) (k : ℕ) :
    ((emitStep d e)^[k] ⟨[], o⟩).acc = o := by
  rw [iterate_fixed (show emitStep d e ⟨[], o⟩ = ⟨[], o⟩ by simp [emitStep, hd])]

private def block (u v : ℕ) := delimit (bitEncode (u, v))

private theorem block_le (u v : ℕ) : (block u v).length ≤ 4*u + 2*v + 3 := by
  rw [block, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
  have hu : u.size ≤ u := Nat.size_le.mpr Nat.lt_two_pow_self
  have hv : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
  dsimp
  omega

private theorem more_le (x : Bits) : (more x).length ≤ x.length := by
  unfold more
  rw [List.length_tail]
  have := congrArg List.length (show x.takeWhile id ++ x.dropWhile id = x from
    List.takeWhile_append_dropWhile)
  rw [List.length_append] at this
  omega

private theorem unary (n : ℕ) (r : Bits) :
    front (List.replicate n true ++ false :: r) = List.replicate n true ∧
    more (List.replicate n true ++ false :: r) = r := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => simp_all [List.replicate_succ, front, more]

private theorem block_poly {u v : Bits → ℕ} (hu : IsPolyTime (fun x => bitEncode (u x)))
    (hv : IsPolyTime (fun x => bitEncode (v x))) : IsPolyTime (fun x => block (u x) (v x)) :=
  (polyAppend (hu.comp polyDelimit) hv).comp polyDelimit

private theorem num_poly {w : Bits → Bits} (hw : IsPolyTime w) (k : ℕ) :
    IsPolyTime (fun x => bitEncode ((w x).length + k)) := by
  convert (polyAppend hw (polyConst (List.replicate k true))).comp count_poly using 1
  funext x
  simp only [comp_apply, List.length_append, List.length_replicate]

private def external (x : Bits) := block (front x).length (front (more x)).length

private def arcs := emitStep (more ∘ more) external

private theorem front_le (y : Bits) : (front y).length ≤ y.length := by
  have := congrArg List.length (show y.takeWhile id ++ y.dropWhile id = y from
    List.takeWhile_append_dropWhile)
  rw [List.length_append] at this
  unfold front
  omega

private theorem arcs_poly : IsPolyTime (applyLoop arcs) := by
  apply emit_poly (more_poly.comp more_poly)
    (block_poly (u := fun x => (front x).length) (v := fun x => (front (more x)).length)
      (front_poly.comp count_poly) ((more_poly.comp front_poly).comp count_poly))
  · exact fun x => (more_le _).trans (more_le x)
  · intro x
    apply (block_le _ _).trans
    have := front_le x
    have := front_le (more x)
    have := more_le x
    omega

private theorem arcs_run (es : List (ℕ × ℕ)) (o : Bits) (k : ℕ) (hk : (edgeBits es).length ≤ k) :
    (arcs^[k] ⟨edgeBits es, o⟩).acc = o ++ bitEncode es := by
  induction es generalizing k o with
  | nil =>
    change _ = o ++ []
    rw [List.append_nil]
    exact emit_done (d := more ∘ more) (e := external) rfl o k
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have he : edgeBits ((u, v) :: es) = List.replicate u true ++
        false :: (List.replicate v true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    have hne : edgeBits ((u, v) :: es) ≠ [] := by simp [he]
    have ha : arcs ⟨edgeBits ((u, v) :: es), o⟩ = ⟨edgeBits es, o ++ block u v⟩ := by
      have h0 : (edgeBits ((u, v) :: es)).isEmpty = false := by simpa using hne
      simp only [arcs, emitStep, comp_apply, h0, Bool.false_eq_true, ↓reduceIte, external]
      rw [he, (unary _ _).2, (unary _ _).2, (unary _ _).1, (unary _ _).1]
      simp
    rw [he] at hk
    simp only [List.length_append, List.length_cons, List.length_replicate] at hk
    cases k with
    | zero => omega
    | succ k =>
      rw [iterate_succ_apply, ha, ih _ k (by omega), List.append_assoc]
      rfl
-- Drop the two endpoints of an encoded PATH instance and keep the digraph.
private def convertPath (x : Bits) : Bits :=
  let r := more (more x)
  delimit (bitEncode (front r).length) ++ applyLoop arcs (more r)

private theorem convert_poly : IsPolyTime convertPath := by
  have hn := (more_poly.comp more_poly).comp front_poly
  exact polyAppend ((hn.comp count_poly).comp polyDelimit)
    (((more_poly.comp more_poly).comp more_poly).comp arcs_poly)

private theorem convert_eq (s t n : ℕ) (es : List (ℕ × ℕ)) :
    convertPath (Cslib.Complexity.Path.encodeP s t n es) =
      bitEncode ((n, es) : HamiltonianCycleDirectedInstance) := by
  have ha : applyLoop arcs (edgeBits es) = bitEncode es := by
    exact arcs_run es [] _ (by rw [tape_len]; simp; omega)
  simp only [convertPath, Cslib.Complexity.Path.encodeP, encodeE_eq, (unary _ _).1,
    (unary _ _).2, ha, List.length_replicate]
  rfl

open Cslib.Logic.LegacyPL

-- Each arc in a diamond has a row endpoint strictly between its two tops.
private theorem diamond_shape (φ : CNF) (i x u v : ℕ) (h : (u, v) ∈ diamondEdges φ i x) :
    let a := hpT φ.length i
    let b := a + 3 * φ.length + 2
    (a < u ∧ u < b ∧ (v < φ.length ∨ a ≤ v ∧ v ≤ b)) ∨
    (a < v ∧ v < b ∧ (u < φ.length ∨ a ≤ u ∧ u ≤ b)) := by
  simp only [diamondEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range, List.mem_ite_nil_right, Prod.mk.injEq, hpR, hpT_succ] at h
  dsimp only
  rcases h with (h | ⟨l, hl, h⟩) | ⟨j, hj, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega

private theorem diamond_nodup (φ : CNF) (i x : ℕ) (hm : 0 < φ.length) :
    (diamondEdges φ i x).Nodup := by
  have := le_hpT φ.length i
  unfold diamondEdges
  dsimp only
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      Prod.mk.injEq, hpR, hpT_succ, or_false, and_true, not_false_eq_true]
    omega
  · refine List.nodup_flatMap.mpr ⟨fun l _ => ?_,
      List.pairwise_lt_range.imp fun {l k} hl => ?_⟩
    · simp [hpR]
    · rintro ⟨u, v⟩ hu hv
      simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, hpR, or_false] at hu hv
      omega
  · rintro ⟨u, v⟩ hu _ hv rfl
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      Prod.mk.injEq, hpR, hpT_succ, or_false] at hu hv
    obtain ⟨l, hl, hv⟩ := hv
    omega
  · refine List.nodup_flatMap.mpr ⟨fun j _ => ?_,
      List.pairwise_lt_range.imp fun {j k} hj => ?_⟩
    · split <;> split <;> simp [hpR] <;> omega
    · rintro ⟨u, v⟩ hu hv
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil,
        Prod.mk.injEq, hpR, or_false] at hu hv
      rcases hu with ⟨_, hu⟩ | ⟨_, hu⟩ <;> rcases hv with ⟨_, hv⟩ | ⟨_, hv⟩ <;> omega
  · rintro ⟨u, v⟩ hu _ hv rfl
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right,
      List.mem_cons, List.not_mem_nil, Prod.mk.injEq, hpR, hpT_succ, or_false] at hu hv
    obtain ⟨j, hj, ⟨_, hv⟩ | ⟨_, hv⟩⟩ := hv <;>
      rcases hu with hu | ⟨l, hl, hu⟩ <;> omega

private theorem ham_nodup (φ : CNF) : (hamEdges φ).Nodup := by
  by_cases h : φ = []
  · subst φ
    exact List.nodup_nil
  refine List.nodup_flatMap.mpr ⟨fun i _ => diamond_nodup φ i _ (List.length_pos_iff.mpr h),
    List.pairwise_lt_range.imp fun {i j} hij => ?_⟩
  rintro ⟨u, v⟩ hu hv
  have := hpT_add_le (m := φ.length) hij
  have := le_hpT φ.length i
  have := diamond_shape φ i _ u v hu
  have := diamond_shape φ j _ u v hv
  dsimp only at *
  omega

open Cslib.CookLevin

private def satGraph (φ : CNF) : HamiltonianCycleDirectedInstance :=
  (hpT φ.length (hamVars φ).length + 1, hamEdges φ)

private lemma edge_properties {φ : CNF} {u v : ℕ} (h : (u, v) ∈ hamEdges φ) :
    u < hpT φ.length (hamVars φ).length + 1 ∧
      v < hpT φ.length (hamVars φ).length + 1 ∧ u ≠ v ∧
      v ≠ hpT φ.length 0 ∧ u ≠ hpT φ.length (hamVars φ).length := by
  obtain ⟨i, hi, h⟩ := hamEdges_cases h
  have htop := hpT_add_le (m := φ.length) hi
  have hnext := hpT_mono (m := φ.length) (show i + 1 ≤ (hamVars φ).length by omega)
  have hbase := le_hpT φ.length i
  have hstep := hpT_succ φ.length i
  rw [hpT_zero]
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ |
    ⟨l, hl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨j, hj, ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ <;>
    dsimp only [hpR] <;> omega

private lemma satGraph_wellFormed (φ : CNF) : WellFormed (satGraph φ) := by
  refine ⟨Nat.zero_lt_succ _, ham_nodup φ, ?_⟩
  intro e he
  have h := edge_properties (φ := φ) (u := e.1) (v := e.2)
    (by simpa [satGraph] using he)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private lemma head_of_no_incoming {n s t a : ℕ} {es : List (ℕ × ℕ)} {p : List ℕ}
    (h : IsHamPath n es s t p) (ha : a < n) (hin : ∀ u, (u, a) ∉ es) :
    p.head? = some a := by
  have hm := mem_of_isHamPath h ha
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  cases i with
  | zero => simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] using he
  | succ i =>
    have hc := h.2.2.2.2.2
    rw [List.isChain_iff_getElem] at hc
    have harc := hc i hi
    exact False.elim (hin p[i] (he ▸ harc.1))

private lemma last_of_no_outgoing {n s t a : ℕ} {es : List (ℕ × ℕ)} {p : List ℕ}
    (h : IsHamPath n es s t p) (ha : a < n) (hout : ∀ v, (a, v) ∉ es) :
    p.getLast? = some a := by
  by_contra hn
  obtain ⟨v, hv⟩ := exists_pair_infix_right (mem_of_isHamPath h ha) hn
  exact hout v (List.isChain_pair.mp (h.2.2.2.2.2.infix hv)).1

private lemma satGraph_feasible_iff (φ : CNF) :
    DirectedHamiltonianPathFeasible (satGraph φ) ↔ CNFSat φ := by
  constructor
  · rintro ⟨s, t, p, hp⟩
    have h : IsHamPath (hpT φ.length (hamVars φ).length + 1) (hamEdges φ) s t p :=
      hp
    have hs : p.head? = some (hpT φ.length 0) :=
      head_of_no_incoming h (by rw [hpT_zero]; have := le_hpT φ.length (hamVars φ).length; omega)
        (fun u hu => (edge_properties hu).2.2.2.1 rfl)
    have ht : p.getLast? = some (hpT φ.length (hamVars φ).length) :=
      last_of_no_outgoing h (Nat.lt_succ_self _)
        (fun v hv => (edge_properties hv).2.2.2.2 rfl)
    exact (exists_isHamPath_iff_cnfSat φ).mp
      ⟨p, h.1, h.2.1, h.2.2.1, hs, ht, h.2.2.2.2.2⟩
  · intro hsat
    obtain ⟨p, hp⟩ := (exists_isHamPath_iff_cnfSat φ).mpr hsat
    exact ⟨_, _, p, hp⟩

private lemma directedHamiltonianPathDec_satGraph (φ : CNF) :
    directedHamiltonianPathDec (bitEncode (satGraph φ)) = true ↔ CNFSat φ := by
  classical
  simp only [directedHamiltonianPathDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact and_iff_right (satGraph_wellFormed φ) |>.trans (satGraph_feasible_iff φ)

private def satReduction : List Bool → List Bool := convertPath ∘ reduceHam

private lemma satReduction_poly : IsPolyTime satReduction :=
  isPolyTime_reduceHam.comp convert_poly

private lemma satReduction_correct (x : List Bool) :
    satDec x = directedHamiltonianPathDec (satReduction x) := by
  classical
  simp only [satReduction, Function.comp_apply]
  cases hd : decodeCNF x with
  | none =>
    rw [Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none hd,
      show reduceHam x = noHam by simp [reduceHam, hd], noHam, convert_eq]
    simp only [directedHamiltonianPathDec, bitDecode_bitEncode]
    rw [eq_comm, decide_eq_false_iff_not]
    rintro ⟨_, _, _, p, _, hlen, _, _, _, hc⟩
    match p, hlen with
    | [_, _], _ => simp [Cslib.Complexity.Path.arc] at hc
  | some φ =>
    have hx := (decodeCNF_eq_some_iff x φ).mp hd
    rw [show reduceHam x = toHam φ by simp [reduceHam, hd], toHam, convert_eq,
      Bool.eq_iff_iff, ← satGraph, directedHamiltonianPathDec_satGraph, hx,
      Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]

end Helpers

/-- **SAT reduces to DIRECTED HAMILTONIAN PATH.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT39] and Section 3.1.4; Karp
(1972). -/
public theorem satDec_polyManyOneRed_directedHamiltonianPath :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec directedHamiltonianPathDec
    := by
  exact ⟨satReduction, satReduction_poly, satReduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedHamiltonianPath
