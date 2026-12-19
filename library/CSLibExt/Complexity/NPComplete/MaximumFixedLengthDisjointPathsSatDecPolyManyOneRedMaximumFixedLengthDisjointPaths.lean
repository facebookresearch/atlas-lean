/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsDefs

import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to MAXIMUM FIXED-LENGTH DISJOINT PATHS

`satDec_polyManyOneRed_maximumFixedLengthDisjointPaths` composes the reduction from SAT to
directed Hamiltonian path with a vertex-splitting step. Each vertex `v` of the digraph becomes
the undirected path `3v - (3v+1) - (3v+2)`, and each arc `(u, v)` becomes the edge
`{3u+2, 3v}`. The target instance asks for one path with `3n - 1` edges from `3s` to `3t+2`,
which is a Hamiltonian path of the split graph. Such a path traverses every triple from its
entrance to its exit, so it is the expansion of a directed Hamiltonian path from `s` to `t`.
The edge list is produced by a stream-scanning converter, which is polynomial-time.

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
  Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND42] MAXIMUM FIXED-LENGTH
  DISJOINT PATHS.
* A. Itai, Y. Perl and Y. Shiloach, "The complexity of finding maximum disjoint paths with
  length constraints", Networks 12 (1982), 277-286, doi:10.1002/net.3230120306.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths

section Helpers

section Converter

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

private theorem pid : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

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


/-- The two edges of the three-vertex path that replaces vertex `i`. -/
private def inside (i : ℕ) : List (ℕ × ℕ) := [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2)]

/-- The undirected edge that replaces the arc `e`. -/
private def link (e : ℕ × ℕ) : ℕ × ℕ := (3 * e.1 + 2, 3 * e.2)

private def block (u v : ℕ) := delimit (bitEncode (u, v))

private theorem num_poly {w : Bits → Bits} (hw : IsPolyTime w) (k : ℕ) :
    IsPolyTime (fun x => bitEncode (3 * (w x).length + k)) := by
  convert (polyAppend (polyAppend hw (polyAppend hw hw))
    (polyConst (List.replicate k true))).comp count_poly using 1
  funext x
  simp only [comp_apply, List.length_append, List.length_replicate]
  congr 1
  omega

private theorem block_poly {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
    (i j : ℕ) : IsPolyTime (fun x => block (3 * (u x).length + i) (3 * (v x).length + j)) :=
  (polyAppend ((num_poly hu i).comp polyDelimit) (num_poly hv j)).comp polyDelimit

private theorem block_le (u v : ℕ) : (block u v).length ≤ 4 * u + 2 * v + 3 := by
  rw [block, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
  have hu : u.size ≤ u := Nat.size_le.mpr Nat.lt_two_pow_self
  have hv : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
  dsimp
  omega

private def internal (x : Bits) :=
  block (3 * x.tail.length + 0) (3 * x.tail.length + 1) ++
    block (3 * x.tail.length + 1) (3 * x.tail.length + 2)

private def external (x : Bits) :=
  block (3 * (front x).length + 2) (3 * (front (more x)).length + 0)

private def vertices := emitStep List.tail internal
private def arcs := emitStep (more ∘ more) external

private theorem more_le (x : Bits) : (more x).length ≤ x.length := by
  unfold more
  rw [List.length_tail]
  have := congrArg List.length (show x.takeWhile id ++ x.dropWhile id = x from
    List.takeWhile_append_dropWhile)
  rw [List.length_append] at this
  omega

private theorem vertices_poly : IsPolyTime (applyLoop vertices) := by
  apply emit_poly tail_poly (polyAppend (block_poly tail_poly tail_poly 0 1)
    (block_poly tail_poly tail_poly 1 2))
  · simp
  · intro x
    change (internal x).length ≤ _
    unfold internal
    rw [List.length_append]
    have := block_le (3 * x.tail.length + 0) (3 * x.tail.length + 1)
    have := block_le (3 * x.tail.length + 1) (3 * x.tail.length + 2)
    rw [List.length_tail] at *
    omega

private theorem arcs_poly : IsPolyTime (applyLoop arcs) := by
  apply emit_poly (more_poly.comp more_poly) (block_poly front_poly (more_poly.comp front_poly) 2 0)
  · exact fun x => (more_le _).trans (more_le x)
  · intro x
    apply (block_le _ _).trans
    simp only [comp_apply]
    have h (y : Bits) : (front y).length ≤ y.length := by
      have := congrArg List.length (show y.takeWhile id ++ y.dropWhile id = y from
        List.takeWhile_append_dropWhile)
      rw [List.length_append] at this
      unfold front
      omega
    have := h x
    have := h (more x)
    have := more_le x
    omega

private theorem encode_append (l r : List (ℕ × ℕ)) :
    bitEncode (l ++ r) = bitEncode l ++ bitEncode r := by
  change ((((l ++ r).map bitEncode).map delimit).flatten) =
    ((l.map bitEncode).map delimit).flatten ++ ((r.map bitEncode).map delimit).flatten
  simp

private theorem vertices_run (x o : Bits) (k : ℕ) (hk : x.length ≤ k) :
    (vertices^[k] ⟨x, o⟩).acc =
      o ++ bitEncode ((List.range x.length).reverse.flatMap inside) := by
  induction x generalizing k o with
  | nil =>
    change _ = o ++ []
    rw [List.append_nil]
    exact emit_done (d := List.tail) (e := internal) rfl o k
  | cons b x ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [iterate_succ_apply]
      change (vertices^[k] ⟨x, o ++ internal (b :: x)⟩).acc = _
      rw [ih _ k (by simpa using hk), List.length_cons, List.range_succ, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.flatMap_cons, encode_append,
        List.append_assoc]
      have eq : bitEncode (inside x.length) = internal (b :: x) := by
        change _ ++ (_ ++ ([] : Bits)) = _ ++ _
        rw [List.append_nil]
        rfl
      rw [eq]

private theorem unary (n : ℕ) (r : Bits) :
    front (List.replicate n true ++ false :: r) = List.replicate n true ∧
    more (List.replicate n true ++ false :: r) = r := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => simp_all [List.replicate_succ, front, more]

private theorem arcs_run (es : List (ℕ × ℕ)) (o : Bits) (k : ℕ) (hk : (edgeBits es).length ≤ k) :
    (arcs^[k] ⟨edgeBits es, o⟩).acc = o ++ bitEncode (es.map link) := by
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
    have ha : arcs ⟨edgeBits ((u, v) :: es), o⟩ =
        ⟨edgeBits es, o ++ block (3 * u + 2) (3 * v + 0)⟩ := by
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


/-- The converter from a directed Hamiltonian path encoding to the split instance. -/
private def convertPath (x : Bits) : Bits :=
  let s := front x
  let t := front (more x)
  let r := more (more x)
  let n := front r
  delimit (bitEncode (3 * n.length + 0)) ++
    (delimit (applyLoop vertices n ++ applyLoop arcs (more r)) ++
      (delimit (bitEncode (3 * s.length + 0)) ++ (delimit (bitEncode (3 * t.length + 2)) ++
        (delimit (bitEncode (1 : ℕ)) ++ bitEncode (3 * n.tail.length + 2)))))

private theorem convert_poly : IsPolyTime convertPath := by
  have hn := (more_poly.comp more_poly).comp front_poly
  exact polyAppend ((num_poly hn 0).comp polyDelimit)
    (polyAppend ((polyAppend (hn.comp vertices_poly)
        (((more_poly.comp more_poly).comp more_poly).comp arcs_poly)).comp polyDelimit)
      (polyAppend ((num_poly front_poly 0).comp polyDelimit)
        (polyAppend ((num_poly (more_poly.comp front_poly) 2).comp polyDelimit)
          (polyAppend (polyConst (delimit (bitEncode (1 : ℕ))))
            (num_poly (hn.comp tail_poly) 2)))))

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

variable {s t n : ℕ} {es : List (ℕ × ℕ)}

open Cslib.CookLevin in
private theorem reduceHam_shape (x : Bits) : ∃ s t n : ℕ, ∃ es : List (ℕ × ℕ), s < n ∧ t < n ∧
    es.Nodup ∧ (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧
      reduceHam x = Cslib.Complexity.Path.encodeP s t n es := by
  unfold reduceHam
  split
  · next φ _ =>
    refine ⟨_, _, _, hamEdges φ, ?_, Nat.lt_succ_self _, ham_nodup φ, fun e he => ?_, rfl⟩
    · exact Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _))
    · have := EmitHam.hamEdges_bound φ e he
      omega
  · exact ⟨0, 0, 2, [], by omega, by omega, List.nodup_nil, by simp, rfl⟩

end Converter

section Correct

open Cslib.Complexity
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)
open SimpleGraph


/-- The listed orientation of each edge goes from one residue class to the next modulo three. -/
private def splitEdge (n : ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  (a / 3 = b / 3 ∧ a % 3 < 2 ∧ b = a + 1) ∨
    (a % 3 = 2 ∧ b % 3 = 0 ∧ Path.arc n es (a / 3) (b / 3))

private abbrev splitAdj (n : ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  splitEdge n es a b ∨ splitEdge n es b a

private theorem splitEdge_asymm {n es a b} (h : splitEdge n es a b) :
    ¬ splitEdge n es b a := by
  intro hr
  rcases h with ⟨_, _, rfl⟩ | ⟨ha, hb, _⟩ <;>
    rcases hr with ⟨_, _, e⟩ | ⟨hc, hd, _⟩ <;> omega

/-- The two neighbors of the middle vertex of a split vertex. -/
private theorem middle_adj {n es v x} :
    splitAdj n es (3 * v + 1) x ↔ x = 3 * v ∨ x = 3 * v + 2 := by
  unfold splitAdj splitEdge
  constructor
  · rintro ((⟨_, _, h⟩ | ⟨h, _, _⟩) | (⟨_, _, h⟩ | ⟨_, h, _⟩)) <;> omega
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)
    · exact Or.inl (Or.inl ⟨by omega, by omega, rfl⟩)

private theorem out_adj {n es v x} (h : splitAdj n es (3 * v + 2) x) :
    x = 3 * v + 1 ∨ ∃ w, x = 3 * w ∧ Path.arc n es v w := by
  unfold splitAdj splitEdge at h
  rcases h with (⟨_, h, _⟩ | ⟨_, hx, ha⟩) | (⟨_, _, h⟩ | ⟨_, h, _⟩)
  · omega
  · exact Or.inr ⟨x / 3, by omega, by simpa only [show (3 * v + 2) / 3 = v by omega] using ha⟩
  · exact Or.inl (by omega)
  · omega

/-- Expand a list of directed vertices into the corresponding list of triples. -/
private def expand (p : List ℕ) : List ℕ :=
  p.flatMap fun v => [3 * v, 3 * v + 1, 3 * v + 2]

private theorem expand_cons (v : ℕ) (p : List ℕ) :
    expand (v :: p) = 3 * v :: (3 * v + 1) :: (3 * v + 2) :: expand p := rfl

private theorem expand_length (p : List ℕ) : (expand p).length = 3 * p.length := by
  induction p with
  | nil => rfl
  | cons v p ih => simp only [expand_cons, List.length_cons, ih]; omega

private theorem mem_expand {x : ℕ} {p : List ℕ} :
    x ∈ expand p ↔ ∃ v ∈ p, x = 3 * v ∨ x = 3 * v + 1 ∨ x = 3 * v + 2 := by
  simp [expand, List.mem_flatMap]

private theorem expand_nodup {p : List ℕ} (h : p.Nodup) : (expand p).Nodup := by
  induction p with
  | nil => simp [expand]
  | cons v p ih =>
    obtain ⟨hv, hp⟩ := List.nodup_cons.mp h
    change (3 * v :: (3 * v + 1) :: (3 * v + 2) :: expand p).Nodup
    have hdisj (a : ℕ) (ha : a < 3) : 3 * v + a ∉ expand p := by
      rintro h
      obtain ⟨w, hw, e | e | e⟩ := mem_expand.mp h <;>
        have he : w = v := by omega
      all_goals exact hv (he ▸ hw)
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨by omega, by omega, by simpa only [Nat.add_zero] using hdisj 0 (by decide)⟩,
      ⟨by omega, hdisj 1 (by decide)⟩, hdisj 2 (by decide), ih hp⟩

private theorem expand_head {p : List ℕ} {s : ℕ} (h : p.head? = some s) :
    (expand p).head? = some (3 * s) := by
  cases p <;> simp_all [expand]

private theorem expand_last {p : List ℕ} {t : ℕ} (h : p.getLast? = some t) :
    (expand p).getLast? = some (3 * t + 2) := by
  induction p with
  | nil => simp at h
  | cons v p ih =>
    cases p with
    | nil =>
      have : v = t := by simpa using h
      subst t
      rfl
    | cons w p =>
      simp only [List.getLast?_cons_cons] at h
      change ((3 * v) :: (3 * v + 1) :: (3 * v + 2) :: (3 * w) ::
        (3 * w + 1) :: (3 * w + 2) :: expand p).getLast? = _
      simpa only [expand_cons, List.getLast?_cons_cons] using ih h

private theorem expand_chain {n es p} (h : p.IsChain (Path.arc n es)) :
    (expand p).IsChain (splitAdj n es) := by
  induction p with
  | nil => simp [expand]
  | cons v p ih =>
    have h01 := (middle_adj (n := n) (es := es) (v := v) (x := 3 * v)).2 (Or.inl rfl)
    have h12 := (middle_adj (n := n) (es := es) (v := v) (x := 3 * v + 2)).2 (Or.inr rfl)
    cases p with
    | nil =>
      change [3 * v, 3 * v + 1, 3 * v + 2].IsChain _
      exact List.isChain_cons_cons.mpr
        ⟨Or.symm h01, List.isChain_cons_cons.mpr ⟨h12, List.isChain_singleton _⟩⟩
    | cons w p =>
      obtain ⟨hvw, hp⟩ := List.isChain_cons_cons.mp h
      change ((3 * v) :: (3 * v + 1) :: (3 * v + 2) :: (3 * w) ::
        (3 * w + 1) :: (3 * w + 2) :: expand p).IsChain _
      simp only [List.isChain_cons_cons]
      refine ⟨Or.symm h01, h12, Or.inl (Or.inr ⟨by omega, by omega, ?_⟩), ?_⟩
      · simpa only [show (3 * v + 2) / 3 = v by omega, show 3 * w / 3 = w by omega] using hvw
      · simpa only [expand_cons, List.isChain_cons_cons] using ih hp

/-- The edge list: the two edges of every three-vertex path, then one edge per arc. -/
private def splitEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range n).reverse.flatMap inside ++ es.map link

private theorem mem_splitEdges {n es a b} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (a, b) ∈ splitEdges n es ↔ a < 3 * n ∧ b < 3 * n ∧ splitEdge n es a b := by
  simp only [splitEdges, inside, link, List.mem_append, List.mem_flatMap, List.mem_reverse,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, Prod.exists,
    Prod.mk.injEq, splitEdge, Path.arc]
  constructor
  · rintro (⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨u, v, he, rfl, rfl⟩)
    · exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega, rfl⟩⟩
    · exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega, rfl⟩⟩
    · obtain ⟨hu, hv⟩ := hb (u, v) he
      refine ⟨by omega, by omega, Or.inr ⟨by omega, by omega, ?_⟩⟩
      rw [show (3 * u + 2) / 3 = u by omega, show 3 * v / 3 = v by omega]
      exact ⟨he, hu, hv⟩
  · rintro ⟨ha, _, ⟨_, _, rfl⟩ | ⟨h1, h2, he, _, _⟩⟩
    · exact Or.inl ⟨a / 3, by omega, by omega⟩
    · exact Or.inr ⟨a / 3, b / 3, he, by omega, by omega⟩

private theorem splitEdges_nodup {n es} (he : es.Nodup) : (splitEdges n es).Nodup := by
  refine List.nodup_append.mpr ⟨?_, he.map fun x y h => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun i _ => ?_,
      List.Pairwise.imp (R := (· ≠ ·)) (fun {i j} hij => ?_)
        (List.nodup_reverse.mpr List.nodup_range)⟩
    · simp only [inside, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        Prod.mk.injEq, or_false, and_true, not_false_eq_true]
      omega
    · rintro ⟨u, v⟩ hu hv
      simp only [inside, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hu hv
      omega
  · simp only [link, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨u, v⟩ hu _ hv rfl
    simp only [inside, link, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map, Prod.exists, Prod.mk.injEq] at hu hv
    obtain ⟨i, -, hi⟩ := hu
    obtain ⟨x, y, -, hx, hy⟩ := hv
    omega

/-- The single requested path has the length of a Hamiltonian path in the split graph. -/
private abbrev splitInstance (s t n : ℕ) (es : List (ℕ × ℕ)) :
    MaximumFixedLengthDisjointPathsInstance :=
  (3 * n, splitEdges n es, 3 * s, 3 * t + 2, 1, 3 * (n - 1) + 2)

private theorem split_wellFormed {s t n es} (hs : s < n) (ht : t < n) (he : es.Nodup)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (splitInstance s t n es) := by
  change ( _ ∧ ∀ e ∈ splitEdges n es, e.1 < 3 * n ∧ e.2 < 3 * n ∧
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ splitEdges n es) ∧
    3 * s < 3 * n ∧ 3 * t + 2 < 3 * n ∧ 3 * s ≠ 3 * t + 2 ∧
    0 < 1 ∧ 1 ≤ 3 * n ∧ 0 < 3 * (n - 1) + 2 ∧ 3 * (n - 1) + 2 ≤ 3 * n
  refine ⟨⟨?_, ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact splitEdges_nodup he
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb', he'⟩ := (mem_splitEdges hb).mp h
    refine ⟨ha, hb', ?_, fun hr => splitEdge_asymm he' ((mem_splitEdges hb).mp hr).2.2⟩
    intro hEq
    change a = b at hEq
    subst b
    exact splitEdge_asymm he' he'

private theorem split_graph_adj {s t n es} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    {a b : Fin (3 * n)} :
    (Graph (splitInstance s t n es)).Adj a b ↔ splitAdj n es a.val b.val := by
  simp only [Graph, splitInstance, Karp.edgeGraph, fromRel_adj, mem_splitEdges hb, a.isLt, b.isLt,
    true_and]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  exact h.elim (fun he => splitEdge_asymm he he) (fun he => splitEdge_asymm he he)

/-- If the middle vertex of the initial gadget occurs, its two neighbors force the first block. -/
private theorem split_prefix {n es v t} {l : List ℕ}
    (hhead : l.head? = some (3 * v)) (hlast : l.getLast? = some (3 * t + 2))
    (hnd : l.Nodup) (hc : l.IsChain (splitAdj n es)) (hm : 3 * v + 1 ∈ l) :
    ∃ r, l = 3 * v :: (3 * v + 1) :: (3 * v + 2) :: r := by
  have hne : l ≠ [] := fun e => by simp [e] at hm
  have hlen : 0 < l.length := List.length_pos_iff.mpr hne
  have h0 : l[0] = 3 * v := by
    cases l with
    | nil => simp at hlen
    | cons x xs => simpa using hhead
  have hf : l[l.length - 1]'(by omega) = 3 * t + 2 := by
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem] at hlast
    exact Option.some.inj hlast
  let i := l.idxOf (3 * v + 1)
  have hi : i < l.length := List.idxOf_lt_length_iff.mpr hm
  have hmid : l[i] = 3 * v + 1 := List.getElem_idxOf hi
  have hip : 0 < i := by
    by_contra! e
    have hz : i = 0 := by omega
    have he : l[0] = 3 * v + 1 := by simpa only [hz] using hmid
    omega
  have hin : i + 1 < l.length := by
    by_contra! e
    have he : i = l.length - 1 := by omega
    have he' : l[l.length - 1]'(by omega) = 3 * v + 1 := by
      simpa only [he] using hmid
    omega
  have hprev := hc.getElem (i - 1) (by omega)
  have hsucc := hc.getElem i hin
  have hprev' : splitAdj n es (3 * v + 1) (l[i - 1]'(by omega)) := by
    have e : i - 1 + 1 = i := by omega
    simpa only [e, hmid] using Or.symm hprev
  rw [hmid] at hsucc
  rcases middle_adj.mp hprev' with hA | hA <;> rcases middle_adj.mp hsucc with hB | hB
  · have := hnd.getElem_inj_iff.mp (hA.trans hB.symm)
    omega
  · have hi1 : i = 1 := by
      have := hnd.getElem_inj_iff.mp (hA.trans h0.symm)
      omega
    cases l with
    | nil => simp at hlen
    | cons a xs =>
      cases xs with
      | nil => simp at hin
      | cons b xs =>
        cases xs with
        | nil =>
          simp at hin
          omega
        | cons c r =>
          have ha : a = 3 * v := h0
          have hb : b = 3 * v + 1 := by simpa [hi1] using hmid
          have hz : c = 3 * v + 2 := by simpa [hi1] using hB
          exact ⟨r, by rw [ha, hb, hz]⟩
  · have := hnd.getElem_inj_iff.mp (hB.trans h0.symm)
    omega
  · have := hnd.getElem_inj_iff.mp (hA.trans hB.symm)
    omega

/-- A path from an entrance to an exit that visits the required middle vertices
traverses each of its gadgets from entrance to exit. -/
private theorem compress {n es v t} {l : List ℕ}
    (hhead : l.head? = some (3 * v)) (hlast : l.getLast? = some (3 * t + 2))
    (hnd : l.Nodup) (hc : l.IsChain (splitAdj n es))
    (hm : ∀ w, 3 * w ∈ l → 3 * w + 1 ∈ l) :
    ∃ p, p.head? = some v ∧ p.getLast? = some t ∧
      p.IsChain (Path.arc n es) ∧ expand p = l := by
  obtain ⟨r, hr⟩ := split_prefix hhead hlast hnd hc (hm v (List.mem_of_head? hhead))
  rw [hr] at hlast hnd hc hm ⊢
  cases r with
  | nil =>
    have hvt : v = t := by
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      omega
    exact ⟨[v], rfl, by simp [hvt], by simp, rfl⟩
  | cons a r =>
    simp only [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons, List.getLast?_cons_cons, List.getLast?_cons_cons] at hlast
    rcases out_adj hc.2.2.1 with he | ⟨w, rfl, hw⟩
    · subst a
      simp at hnd
    · have htail := (List.nodup_cons.mp (List.nodup_cons.mp
        (List.nodup_cons.mp hnd).2).2).2
      have hm' (x : ℕ) (hx : 3 * x ∈ 3 * w :: r) : 3 * x + 1 ∈ 3 * w :: r := by
        have hall := hm x (by simp [hx])
        simp only [List.mem_cons] at hall ⊢
        rcases hall with e | e | e | he | he
        · omega
        · have ev : x = v := by omega
          subst x
          exact ((List.nodup_cons.mp hnd).1 (by simp [hx])).elim
        · omega
        · exact Or.inl he
        · exact Or.inr he
      obtain ⟨p, hp₀, hp₁, hp₂, hp₃⟩ :=
        compress (v := w) rfl hlast htail hc.2.2.2 hm'
      refine ⟨v :: p, rfl, ?_, List.isChain_cons.mpr ⟨?_, hp₂⟩, ?_⟩
      · cases p with
        | nil => simp at hp₀
        | cons b p => simpa only [List.getLast?_cons_cons] using hp₁
      · intro b hb
        have : b = w := Option.some.inj (hb.symm.trans hp₀)
        simpa only [this] using hw
      · rw [expand_cons, hp₃]
termination_by l.length
decreasing_by simp [hr]

private theorem expand_nodup_iff {p : List ℕ} : (expand p).Nodup ↔ p.Nodup := by
  refine ⟨fun h => ?_, expand_nodup⟩
  induction p with
  | nil => simp
  | cons v p ih =>
    rw [expand_cons] at h
    obtain ⟨hv, h'⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨fun he => hv ?_, ih (List.nodup_cons.mp (List.nodup_cons.mp h').2).2⟩
    simp only [List.mem_cons]
    exact Or.inr (Or.inr (mem_expand.mpr ⟨v, he, Or.inl rfl⟩))

private theorem split_path_iff {s t n es} (hs : s < n) (ht : t < n)
    (hE : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    MaximumFixedLengthDisjointPathsFeasible (splitInstance s t n es) ↔
      ∃ p, Karp.IsHamPath n es s t p := by
  constructor
  · rintro ⟨_, _, P, _, hP, _⟩
    let w := P (0 : Fin 1)
    let l : List ℕ := w.support.map Fin.val
    have hpath := (hP (0 : Fin 1)).1
    have hlen : l.length = 3 * n := by
      have hw : w.length = 3 * (n - 1) + 2 := (hP (0 : Fin 1)).2
      simp only [l, List.length_map, Walk.length_support, hw]
      omega
    have hnd : l.Nodup := (List.nodup_map_iff Fin.val_injective).2
      hpath.support_nodup
    have hb (x : ℕ) (hx : x ∈ l) : x < 3 * n := by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact y.isLt
    have hsub : l.toFinset ⊆ Finset.range (3 * n) := fun x hx =>
      Finset.mem_range.mpr (hb x (List.mem_toFinset.mp hx))
    have hfin : l.toFinset = Finset.range (3 * n) :=
      Finset.eq_of_subset_of_card_le hsub (by simp [List.toFinset_card_of_nodup hnd, hlen])
    have hm (x : ℕ) (hx : 3 * x ∈ l) : 3 * x + 1 ∈ l := by
      have := hb _ hx
      rw [← List.mem_toFinset, hfin, Finset.mem_range]
      omega
    have hc : l.IsChain (splitAdj n es) :=
      (List.isChain_map Fin.val).mpr
        (w.isChain_adj_support.imp fun _ _ e => (split_graph_adj hE).mp e)
    have hhead : l.head? = some (3 * s) := by
      rw [List.head?_map, List.head?_eq_some_head w.support_ne_nil, w.head_support]
      rfl
    have hlast : l.getLast? = some (3 * t + 2) := by
      rw [List.getLast?_map, List.getLast?_eq_some_getLast w.support_ne_nil,
        w.getLast_support]
      rfl
    obtain ⟨p, hp₀, hp₁, hp₂, hp₃⟩ := compress hhead hlast hnd hc hm
    refine ⟨p, expand_nodup_iff.mp (hp₃.symm ▸ hnd), ?_, ?_, hp₀, hp₁, hp₂⟩
    · rw [← hp₃, expand_length] at hlen
      omega
    · intro x hx
      have := hb (3 * x) (hp₃ ▸ mem_expand.mpr ⟨x, hx, Or.inl rfl⟩)
      omega
  · rintro ⟨p, hp, hlen, hb, hhead, hlast, hc⟩
    let l := expand p
    have hbound (x : ℕ) (hx : x ∈ l) : x < 3 * n := by
      obtain ⟨v, hv, h | h | h⟩ := mem_expand.mp hx <;> have := hb v hv <;> omega
    let q := l.pmap (fun x h => (⟨x, h⟩ : Fin (3 * n))) hbound
    have hq : q.map Fin.val = l := by simp [q, List.map_pmap]
    have h₀ : q.head? = some (⟨3 * s, by omega⟩ : Fin (3 * n)) := by
      have h : l.head? = some (3 * s) := expand_head hhead
      rw [← hq, List.head?_map] at h
      cases he : q.head? with
      | none => simp [he] at h
      | some a => simp only [he, Option.map_some, Option.some.injEq] at h ⊢
                  exact Fin.ext h
    have h₁ : q.getLast? = some (⟨3 * t + 2, by omega⟩ : Fin (3 * n)) := by
      have h : l.getLast? = some (3 * t + 2) := expand_last hlast
      rw [← hq, List.getLast?_map] at h
      cases he : q.getLast? with
      | none => simp [he] at h
      | some a => simp only [he, Option.map_some, Option.some.injEq] at h ⊢
                  exact Fin.ext h
    have hne : q ≠ [] := fun e => by simp [e] at h₀
    have hqc : q.IsChain (Graph (splitInstance s t n es)).Adj :=
      ((List.isChain_map Fin.val).mp (hq ▸ expand_chain hc)).imp
        fun _ _ e => (split_graph_adj hE).mpr e
    have hsrc : q.head hne = (⟨3 * s, by omega⟩ : Fin (3 * n)) :=
      Option.some.inj ((List.head?_eq_some_head hne).symm.trans h₀)
    have htgt : q.getLast hne = (⟨3 * t + 2, by omega⟩ : Fin (3 * n)) :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans h₁)
    let w := (Walk.ofSupport q hne hqc).copy hsrc htgt
    have hwl : w.length = 3 * (n - 1) + 2 := by
      have hq_len : q.length = 3 * n := by
        rw [← List.length_map (f := Fin.val), hq, expand_length, hlen]
      dsimp only [w]
      rw [Walk.length_copy, Walk.length_ofSupport, hq_len]
      omega
    have hwp : w.IsPath := by
      dsimp only [w]
      rw [Walk.isPath_def, Walk.support_copy, Walk.support_ofSupport]
      exact (List.nodup_map_iff Fin.val_injective).mp (hq ▸ expand_nodup hp)
    have hs' : 3 * s < 3 * n := by omega
    have ht' : 3 * t + 2 < 3 * n := by omega
    exact ⟨hs', ht', fun _ => w, fun a b _ => Subsingleton.elim a b,
      fun _ => ⟨hwp, hwl⟩, fun a b h => (h (Subsingleton.elim a b)).elim⟩


private theorem split_dec {s t n es} (hs : s < n) (ht : t < n) (he : es.Nodup)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Karp.hamPathDec (Path.encodeP s t n es) =
      maximumFixedLengthDisjointPathsDec (bitEncode (splitInstance s t n es)) := by
  classical
  rw [Bool.eq_iff_iff, Karp.hamPathDec_encodeP]
  simp [maximumFixedLengthDisjointPathsDec, bitDecode_bitEncode, split_wellFormed hs ht he hb,
    split_path_iff hs ht hb]

end Correct

section Encode

open BitstringEncoding Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Complexity.KeyTheorems.PHCollapse (Bits)

private theorem convert_eq (s t n : ℕ) (es : List (ℕ × ℕ)) :
    convertPath (Cslib.Complexity.Path.encodeP s t n es) = bitEncode (splitInstance s t n es) := by
  have hv (x : Bits) : applyLoop vertices x =
      bitEncode ((List.range x.length).reverse.flatMap inside) :=
    vertices_run x [] _ (by rw [tape_len]; simp; omega)
  have ha : applyLoop arcs (edgeBits es) = bitEncode (es.map link) :=
    arcs_run es [] _ (by rw [tape_len]; simp; omega)
  simp only [convertPath, Cslib.Complexity.Path.encodeP, encodeE_eq, (unary _ _).1,
    (unary _ _).2, hv, ha, List.length_replicate, List.length_tail, ← encode_append]
  rfl

end Encode

end Helpers

/-- **SAT reduces to MAXIMUM FIXED-LENGTH DISJOINT PATHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND42]; Itai, Perl and Shiloach
(1982). -/
public theorem satDec_polyManyOneRed_maximumFixedLengthDisjointPaths :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumFixedLengthDisjointPathsDec
    := by
  refine ⟨convertPath ∘ Cslib.Complexity.Karp.reduceHam,
    Cslib.Complexity.Karp.isPolyTime_reduceHam.comp convert_poly, fun x => ?_⟩
  obtain ⟨s, t, n, es, hs, ht, he, hb, hx⟩ := reduceHam_shape x
  rw [Cslib.Complexity.Karp.satDec_eq_hamPathDec_reduceHam, Function.comp_apply, hx,
    convert_eq]
  exact split_dec hs ht he hb

end MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths
