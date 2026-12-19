/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumCardinalityKeyDefs
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to MINIMUM CARDINALITY KEY

`satDec_polyManyOneRed_minimumCardinalityKey` composes Karp's reduction from SAT to VERTEX COVER
with the following map. A graph `G` on the vertices `0, ..., n - 1` and a bound `k ≤ n` go to the
relational system with attributes `0, ..., n`, one functional dependency `N(v) → {v}` for each
vertex `v` (where `N(v)` is the set of neighbours of `v`), and the bound `k + 1`. The attribute `n`
occurs on no right side, so it lies in every key. A set of vertices `S` together with `n` is a key
exactly when `S` is a vertex cover: if `S` covers every edge, each vertex outside `S` has all its
neighbours in `S` and is determined; if an edge `{u, v}` misses `S`, the set of all attributes
other than `u` and `v` contains `S` and is closed under the dependencies, so it is not determined.
Degenerate inputs go to an instance with bound `0`, a no-instance.

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [SR26] MINIMUM CARDINALITY KEY.
* C. L. Lucchesi and S. L. Osborn, "Candidate keys for relations", Journal of Computer and
  System Sciences 17 (1978), 270-279, doi:10.1016/0022-0000(78)90009-0.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCardinalityKey

section Helpers

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability Turing Function
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

open TM2Composition TM2Iteration

private theorem polyBound {f : Bits → Bits} (hf : IsPolyTime f) :
    ∃ p : Polynomial ℕ, ∀ x, (f x).length ≤ p.eval x.length := by
  obtain ⟨h⟩ := hf
  refine ⟨(midPoly h).comp (Polynomial.C 3 * Polynomial.X), fun x => ?_⟩
  obtain ⟨⟨s, e⟩, hs⟩ := h.outputsFun x
  change (flip bind h.tm.step)^[s] (some (initList h.tm (inp h x))) =
    some (haltList h.tm (out h (f x))) at e
  have hl := length_iter h.tm h.tm.k₁ _ _ _ e
  rw [haltList_stk_self] at hl
  have hi := initList_stk_length_le h.tm (inp h x) h.tm.k₁
  change s ≤ h.time.eval (bitEncode x).length at hs
  have ho : (out h (f x)).length = 3 * (f x).length := by
    rw [out, List.length_map, ← length_bitEncode_bits]
    rfl
  have hx : (inp h x).length = 3 * x.length := by
    rw [inp, List.length_map, ← length_bitEncode_bits]
    rfl
  rw [length_bitEncode_bits] at hs
  have := Nat.mul_le_mul_left (pushBound h.tm) hs
  simp only [midPoly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  omega

-- Use the iteration machine with a polynomial bound on intermediate tape lengths.
private theorem polyLoop {f : Bits → Bits} (hf : IsPolyTime f) (p : Polynomial ℕ)
    (hp : ∀ b i, i ≤ (bitEncode b).length + 1 →
      (bitEncode (f^[i] b)).length ≤ p.eval (bitEncode b).length) :
    IsPolyTime (fun b => f^[(bitEncode b).length + 1] b) := by
  obtain ⟨h⟩ := hf
  let time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (h.time.comp p + Polynomial.C 4 * p + Polynomial.C 3)
  refine ⟨{ tm := iterTM h.tm (glue h h), inputAlphabet := h.inputAlphabet,
            outputAlphabet := h.outputAlphabet, time := time, outputsFun := fun b => ?_ }⟩
  apply Classical.choice
  set N := (bitEncode b).length
  let φ := glue h h
  have hN : (inp h b).length = N := List.length_map _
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
  · change (flip bind (iterTM h.tm φ).step)^[_]
      (some (initList (iterTM h.tm φ) (inp h b))) =
        some (haltList (iterTM h.tm φ) (out h (f^[N + 1] b)))
    rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (TM2Iteration.prog h.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (TM2Iteration.prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (TM2Iteration.prog h.tm φ))), h₁, h₂]
    exact h₃
  · change _ ≤ time.eval N
    simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN,
      time, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    omega

private theorem polySelf : IsPolyTime (fun x : Bits => x) := by
  convert polyScan (fun _ b => ((), [b])) (fun _ => []) () using 2 with x
  induction x with
  | nil => rfl
  | cons b x ih => exact congrArg (List.cons b) ih

private def emit (g : Bits → Bits) (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else
    let t := (firstFrame s).tail
    let x := firstFrame (afterFrame s)
    delimit t ++ (delimit x ++ (g (delimit t ++ x) ++ afterFrame (afterFrame s)))

private theorem polyEmit {g : Bits → Bits} (hg : IsPolyTime g) :
    IsPolyTime (fun s => (emit g)^[(bitEncode s).length + 1] s) := by
  have ht := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hf : IsPolyTime (emit g) :=
    polyIte (polyFirstFrame.comp polyIsEmpty) polySelf (polyPack ht (polyPack hx
      (polyAppend ((polyPack ht hx).comp hg) (polyAfterFrame.comp polyAfterFrame))))
  obtain ⟨p, hp⟩ := polyBound hg
  apply polyLoop hf (Polynomial.X + Polynomial.C 3 * (Polynomial.X + 1) *
    (p.comp (Polynomial.X + 1) + Polynomial.C 2))
  intro b i hi
  let w (s : Bits) := 2 * (firstFrame s).length + 2 * (firstFrame (afterFrame s)).length
  have hw : w b ≤ (bitEncode b).length := by
    unfold w
    rw [length_bitEncode_bits]
    have := length_frames b
    have := length_frames (afterFrame b)
    omega
  set n := (bitEncode b).length
  have aux : ∀ j, w ((emit g)^[j] b) ≤ n ∧
      ((emit g)^[j] b).length ≤ b.length + j * (p.eval (n + 1) + 2) := by
    intro j
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [iterate_succ_apply', Nat.succ_mul]
      generalize (emit g)^[j] b = s at ih ⊢
      unfold emit
      split
      · exact ⟨ih.1, by omega⟩
      · unfold w at *
        have h := hp (delimit (firstFrame s).tail ++ firstFrame (afterFrame s))
        have h' := h.trans (TM2Composition.eval_mono p (b := n + 1) (by
          simp only [List.length_append, length_delimit, List.length_tail]
          omega))
        have := length_frames s
        have := length_frames (afterFrame s)
        simp only [firstFrame_delimit, afterFrame_delimit, List.length_append,
          length_delimit, List.length_tail]
        omega
  have ha := (aux i).2
  have hm := Nat.mul_le_mul_right (p.eval (n + 1) + 2) hi
  have he : n = 3 * b.length := length_bitEncode_bits b
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_comp, length_bitEncode_bits]
  have heq := Nat.mul_assoc 3 (n + 1) (p.eval (n + 1) + 2)
  omega

private def u (n : ℕ) := List.replicate n true

@[simp] private theorem u_len (n : ℕ) : (u n).length = n := List.length_replicate

private theorem emit_run (g : Bits → Bits) (x : Bits) (n l : ℕ) (hl : n ≤ l) (a : Bits) :
    (emit g)^[l] (delimit (u n) ++ (delimit x ++ a)) =
      delimit [] ++ (delimit x ++
        ((List.range n).flatMap (fun i => g (delimit (u i) ++ x)) ++ a)) := by
  induction l generalizing n a with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hl; rfl
  | succ l ih =>
    rw [iterate_succ_apply]
    cases n with
    | zero =>
      rw [show emit g (delimit (u 0) ++ (delimit x ++ a)) =
        delimit (u 0) ++ (delimit x ++ a) by simp [emit, u]]
      exact ih 0 (Nat.zero_le _) a
    | succ n =>
      have e : u (n + 1) = true :: u n := List.replicate_succ
      simp only [emit, firstFrame_delimit, afterFrame_delimit, e, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons]
      rw [ih n (by omega), List.range_succ, List.flatMap_append]
      simp [List.append_assoc]

private def W {I : Type} (x y : I → Bits) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ i, f (x i) = y i
private def T {I : Type} (x : I → Bits) (b : I → Bool) : Prop :=
  ∃ f : Bits → Bool, IsPolyTime f ∧ ∀ i, f (x i) = b i
private abbrev U {I : Type} (x : I → Bits) (n : I → ℕ) := W x fun i => u (n i)

private theorem selfW {I : Type} (x : I → Bits) : W x x := ⟨_, polySelf, fun _ => rfl⟩

private theorem constW {I : Type} {x : I → Bits} (a : Bits) : W x (fun _ => a) :=
    ⟨_, polyConst a, fun _ => rfl⟩

private theorem W.map {I : Type} {x : I → Bits} {y : I → Bits} (h : W x y) {f : Bits → Bits}
    (hf : IsPolyTime f) :
    W x (fun i => f (y i)) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp hf, fun i => congrArg f (he i)⟩

private theorem W.app {I : Type} {x : I → Bits} {y : I → Bits} {z : I → Bits} (h : W x y)
    (k : W x z) : W x (fun i => y i ++ z i) := by
  obtain ⟨_, hf, he⟩ := h
  obtain ⟨_, hg, hd⟩ := k
  exact ⟨_, polyAppend hf hg, fun i => by rw [he, hd]⟩

private theorem W.pack {I : Type} {x : I → Bits} {y : I → Bits} {z : I → Bits} (h : W x y)
    (k : W x z) : W x (fun i => delimit (y i) ++ z i) :=
  (h.map polyDelimit).app k

private theorem T.cond {I : Type} {x : I → Bits} {y : I → Bits} {z : I → Bits} {b : I → Bool}
    (h : T x b) (k : W x y) (l : W x z) :
    W x (fun i => if b i then y i else z i) := by
  obtain ⟨_, hb, hd⟩ := h
  obtain ⟨_, hf, he⟩ := k
  obtain ⟨_, hg, ha⟩ := l
  exact ⟨_, polyIte hb hf hg, fun i => by rw [hd, he, ha]⟩

private def extX {I : Type} (x : I → Bits) (p : I × ℕ) := delimit (u p.2) ++ x p.1

private theorem W.up {I : Type} {x : I → Bits} {y : I → Bits} (h : W x y) : W (extX x)
    (fun p => y p.1) := by
  obtain ⟨f, hf, he⟩ := h
  exact ⟨_, polyAfterFrame.comp hf, fun i => by simp [comp_apply, extX, he]⟩

private theorem indexU {I : Type} {x : I → Bits} : U (extX x) Prod.snd :=
  ⟨_, polyFirstFrame, fun _ => firstFrame_delimit _ _⟩

private theorem W.loop {I : Type} {x : I → Bits} {n : I → ℕ} {g : I → ℕ → Bits} (hn : U x n)
    (hg : W (extX x) (fun p => g p.1 p.2)) :
    W x (fun i => (List.range (n i)).flatMap (g i)) := by
  obtain ⟨f, hf, he⟩ := hg
  have hh := ((hn.pack ((selfW x).pack (constW []))).map (polyEmit hf)).map
    (polyAfterFrame.comp polyAfterFrame)
  convert hh using 1
  funext i
  simp only [comp_apply]
  rw [emit_run f (x i) (n i) _ (by simp [length_bitEncode_bits, length_delimit]; omega),
    afterFrame_delimit, afterFrame_delimit, List.append_nil]
  exact congrArg (fun k : ℕ → Bits => (List.range (n i)).flatMap k)
    (funext fun j => (he (i, j)).symm)

open TM2Program Cslib.Complexity

private theorem binary : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  let c := UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, V, hr, ho, _, _, _, _, _⟩ := UnaryNat.run_raw x.length [] false S
    (by simp [S, TM2Program.cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, V, by simpa [c, S, UnaryNat.component] using hr,
    by change V .O = List.map id _; simpa using ho⟩

private theorem W.bin {I : Type} {x : I → Bits} {n : I → ℕ} (h : U x n) : W x
    (fun i => encodeNat (n i)) := by
  simpa only [u_len] using h.map binary

private theorem W.add {I : Type} {x : I → Bits} {m : I → ℕ} {n : I → ℕ} (h : U x m)
    (k : U x n) : U x (fun i => m i + n i) := by
  simpa only [U, u, List.replicate_add] using h.app k

private theorem W.lt {I : Type} {x : I → Bits} {m : I → ℕ} {n : I → ℕ} (h : U x m)
    (k : U x n) : T x (fun i => decide (m i < n i)) := by
  obtain ⟨_, hf, he⟩ := W.bin h
  obtain ⟨_, hg, hd⟩ := W.bin k
  exact ⟨_, polyNatLt hf hg, fun i => by simp [he, hd]⟩

private theorem constU {I : Type} {x : I → Bits} (a : ℕ) : U x (fun _ => a) := constW _

private theorem upU {I : Type} {x : I → Bits} {n : I → ℕ} (h : U x n) : U (extX x)
    (fun p => n p.1) := h.up

private theorem subU {I : Type} {x : I → Bits} {m : I → ℕ} {n : I → ℕ} (h : U x m)
    (k : U x n) : U x (fun i => m i - n i) := by
  have e (a d : ℕ) : u (a - d) =
      (List.range a).flatMap (fun j => if j < d then [] else [true]) := by
    induction a with
    | zero => simp [u]
    | succ a ih =>
      rw [List.range_succ, List.flatMap_append, ← ih]
      by_cases ha : a < d
      · simp [ha, show a + 1 - d = a - d by omega]
      · rw [show a + 1 - d = a - d + 1 by omega]
        simp [ha, u, List.replicate_add]
  unfold U
  simp_rw [e]
  apply W.loop h
  simpa only [decide_eq_true_eq] using
    (W.lt indexU (upU k)).cond (constW []) (constW [true])

private theorem eqT {I : Type} {x : I → Bits} {m : I → ℕ} {n : I → ℕ} (h : U x m)
    (k : U x n) : T x (fun i => decide (m i = n i)) := by
  obtain ⟨_, hf, he⟩ := W.bin h
  obtain ⟨_, hg, hd⟩ := W.bin k
  exact ⟨_, polyNatEq hf hg, fun i => by simp [he, hd]⟩

private theorem lengthU {I : Type} {x : I → Bits} {y : I → Bits} (h : W x y) : U x
    (fun i => (y i).length) := by
  have hp : IsPolyTime (fun s : Bits => u s.length) := by
    convert polyScan (fun _ _ => ((), [true])) (fun _ => []) () using 2 with s
    induction s with
    | nil => rfl
    | cons a s ih => exact (List.replicate_succ).trans (congrArg (List.cons true) ih)
  exact h.map hp

private theorem mapW {I : Type} {x : I → Bits} {y : I → Bits} (h : W x y) (f : Bool → Bits) :
    W x (fun i => (y i).flatMap f) := by
  have hp : IsPolyTime (fun s : Bits => s.flatMap f) := by
    convert polyScan (fun (_ : Unit) b => ((), f b)) (fun _ => []) () using 1
    funext s
    induction s with
    | nil => rfl
    | cons b s ih => exact congrArg (f b ++ ·) ih
  exact h.map hp

private def blocksOf (bs : List Bits) := (bs.map delimit).flatten

private theorem getW {I : Type} {x : I → Bits} {n : I → ℕ} {bs : I → List Bits}
    (h : W x (fun i => blocksOf (bs i)))
    (k : U x n) : W x (fun i => (bs i).getD (n i) []) := by
  obtain ⟨_, hf, he⟩ := W.bin k
  obtain ⟨_, hg, hd⟩ := h
  exact ⟨_, polyFrameAt hf hg, fun i => by
    simp [he, hd, frameAt, blocksOf, undelimitBlocks_flatten_delimit]⟩

private theorem bitT {I : Type} {x : I → Bits} {y : I → Bits} {n : I → ℕ} (h : W x y) (k : U x n) :
    T x (fun i => (y i).getD (n i) false) := by
  have hb : W x (fun i => blocksOf ((y i).map (fun a => [a]))) := by
    simpa [blocksOf, List.flatMap_def, comp_def] using mapW h (fun a => delimit [a])
  obtain ⟨_, hf, he⟩ := getW hb k
  refine ⟨_, polyHead hf, fun i => ?_⟩
  rw [he]
  simp only [List.getD, List.getElem?_map]
  cases (y i)[n i]? <;> rfl

private abbrev Edge := ℕ × ℕ

private theorem pairsW {I : Type} {x : I → Bits} {n : I → ℕ} {g : I → Edge → Bits} (hn : U x n)
    (h : W (extX (extX x)) (fun p => g p.1.1 (p.1.2, n p.1.1 - 1 - p.2))) :
    W x (fun i => (pairs (n i)).flatMap (g i)) := by
  have e (a : ℕ) : (List.range a).reverse =
      (List.range a).map (fun j => a - 1 - j) := by
    apply List.ext_getElem (by simp)
    intro j hj hk
    simp [List.getElem_reverse]
  have aux (a : ℕ) (f : Edge → Bits) : (pairs a).flatMap f =
      (List.range a).flatMap (fun i => (List.range a).flatMap fun j =>
        if i < a - 1 - j then f (i, a - 1 - j) else []) := by
    simp only [pairs, e, List.flatMap_assoc, List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    induction List.range a with
    | nil => rfl
    | cons j js ih =>
      by_cases h' : i < a - 1 - j <;> simp_all only [List.map_cons, List.filter_cons,
        decide_eq_true_eq, List.flatMap_cons, ↓reduceIte, List.nil_append]
  simp_rw [aux]
  apply W.loop hn
  apply W.loop (upU hn)
  have hj := subU (subU (upU (upU hn)) (constU 1)) indexU
  simpa only [decide_eq_true_eq] using
    (W.lt (upU indexU) hj).cond h (constW [])

private def rawEdge (e : Edge) := delimit (u e.1) ++ u e.2

private theorem delimit_isEmpty (l : Bits) : (delimit l).isEmpty = false := by
  cases l <;> rfl

private def stream (es : List Edge) := blocksOf (es.map rawEdge)

private theorem pairsStream {I : Type} {x : I → Bits} {n : I → ℕ} (hn : U x n) : W x
    (fun i => stream (pairs (n i))) := by
  have h : W x (fun i => (pairs (n i)).flatMap (fun e => delimit (rawEdge e))) := by
    apply pairsW hn
    exact ((upU indexU).pack (subU (subU (upU (upU hn)) (constU 1)) indexU)).map polyDelimit
  simpa [stream, blocksOf, List.flatMap_def, comp_def] using h

private def readE (es : List Edge) (j : ℕ) := es.getD j (0, 0)

private theorem readW {I : Type} {x : I → Bits} {n : I → ℕ} {es : I → List Edge}
    (h : W x (fun i => stream (es i)))
    (k : U x n) : W x (fun i => rawEdge (readE (es i) (n i))) := by
  have h' := getW (bs := fun i => (es i).map rawEdge) h k
  have hh : W x (fun i => if (List.getD ((es i).map rawEdge) (n i) []).isEmpty then
      rawEdge (0, 0) else List.getD ((es i).map rawEdge) (n i) []) := by
    apply T.cond _ (constW _) h'
    obtain ⟨_, hf, he⟩ := h'
    exact ⟨_, hf.comp polyIsEmpty, fun i => by simp [he]⟩
  convert hh using 1
  funext i
  simp only [readE, List.getD, List.getElem?_map]
  cases (es i)[n i]? with
  | none => rfl
  | some e => simp [rawEdge, List.isEmpty_append, delimit_isEmpty]

private def selected (a : ℕ) (bs : Bits) : List Edge :=
  (List.range bs.length).flatMap fun i =>
    if bs.getD i false then [readE (pairs a) i] else []

private theorem selectedW {I : Type} {x : I → Bits} {y : I → Bits} {n : I → ℕ} (hn : U x n)
    (hb : W x y) :
    W x (fun i => stream (selected (n i) (y i))) ∧
    U x (fun i => (selected (n i) (y i)).length) := by
  have hs := readW (pairsStream (upU hn)) indexU
  have ht := bitT hb.up indexU
  have aux (f : Edge → Bits) (a : ℕ) (bs : Bits) :
      (selected a bs).flatMap f = (List.range bs.length).flatMap fun j =>
        if bs.getD j false then f (readE (pairs a) j) else [] := by
    rw [selected, List.flatMap_assoc]
    apply List.flatMap_congr
    intro j _
    split <;> simp
  constructor
  · have e (es : List Edge) : stream es = es.flatMap (fun e => delimit (rawEdge e)) := by
      simp [stream, blocksOf, List.flatMap_def, comp_def]
    simp_rw [e, aux]
    exact W.loop (lengthU hb) (ht.cond (hs.map polyDelimit) (constW []))
  · have e (es : List Edge) : u es.length = es.flatMap (fun _ => [true]) := by
      induction es with
      | nil => rfl
      | cons a es ih => exact List.replicate_succ.trans (congrArg (List.cons true) ih)
    unfold U
    simp_rw [e, aux]
    exact W.loop (lengthU hb) (ht.cond (constW [true]) (constW []))


private theorem readE_eq {es : List Edge} {j : ℕ} (h : j < es.length) : readE es j = es[j] :=
  List.getD_eq_getElem _ _ h

private theorem readE_mem {es : List Edge} {j : ℕ} (h : j < es.length) : readE es j ∈ es := by
  rw [readE_eq h]
  exact List.getElem_mem h

private def Cov (hs : List Edge) (K : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ K ∧ ∀ e ∈ hs, e.1 ∈ S ∨ e.2 ∈ S

/-! ### Vertex covers of the encoded graph -/

private theorem mem_selected {n : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length)
    {e : Edge} : e ∈ selected n bits ↔
      ∃ q, ∃ hq : q < (pairs n).length, bits.getD q false = true ∧ (pairs n)[q] = e := by
  simp only [selected, List.mem_flatMap, List.mem_range, hb]
  constructor
  · rintro ⟨q, hq, he⟩
    split_ifs at he with hbq
    · rw [List.mem_singleton] at he
      exact ⟨q, hq, hbq, by rw [he, readE_eq hq]⟩
    · simp at he
  · rintro ⟨q, hq, hbq, rfl⟩
    exact ⟨q, hq, by simp only [hbq, ↓reduceIte, readE_eq hq, List.mem_singleton]⟩

private theorem selected_spec {n : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length) :
    ∀ e ∈ selected n bits, e.1 < e.2 ∧ e.2 < n := by
  intro e he
  obtain ⟨q, hq, -, rfl⟩ := (mem_selected hb).1 he
  exact mem_pairs.1 (List.getElem_mem hq)

private theorem vc_iff {n k : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      k ≤ n ∧ Cov (selected n bits) k := by
  classical
  constructor
  · rintro ⟨s, rfl, hs⟩
    refine ⟨by simpa using s.card_le_univ, s.image Fin.val, Finset.card_image_le, ?_⟩
    have hsS : ∀ i : Fin n, i ∈ s ↔ i.val ∈ s.image Fin.val := fun i =>
      ⟨fun h => Finset.mem_image_of_mem _ h, fun h => by
        obtain ⟨a, ha, he⟩ := Finset.mem_image.1 h
        rwa [← Fin.ext he]⟩
    have h := (isVertexCover_toGraph_iff hb hsS).1 hs
    intro e he
    obtain ⟨q, hq, hbq, rfl⟩ := (mem_selected hb).1 he
    exact h q hq hbq
  · rintro ⟨hk, S, hS, hc⟩
    let s0 := Finset.univ.filter (fun i : Fin n => i.val ∈ S)
    have hsS : ∀ i : Fin n, i ∈ s0 ↔ i.val ∈ S := by simp [s0]
    have hs0 : (toGraph n bits).IsVertexCover (s0 : Set (Fin n)) :=
      (isVertexCover_toGraph_iff hb hsS).2 fun q hq hbq =>
        hc _ ((mem_selected hb).2 ⟨q, hq, hbq, rfl⟩)
    have hc0 : s0.card ≤ k := by
      refine le_trans (Finset.card_le_card_of_injOn Fin.val (fun i hi => ?_) ?_) hS
      · exact (hsS i).1 hi
      · exact fun i _ j _ h => Fin.ext h
    obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hc0 (by simpa using hk)
    exact ⟨t, ht, hs0.subset (by exact_mod_cast hst)⟩

/-! ### Keys and closed attribute sets -/

open Cslib.Databases in
/-- A superkey lies in no proper attribute set closed under the dependencies. -/
private theorem superkey_closed {m : ℕ} {G : Finset (FD (Fin m))} {K C : Finset (Fin m)}
    (hK : IsSuperkey G K) (hKC : K ⊆ C) (hC : ∀ f ∈ G, f.lhs ⊆ C → f.rhs ⊆ C) :
    C = Finset.univ := by
  have hr : Satisfies ({fun _ => true, fun x => decide (x ∈ C)} : Set (Fin m → Bool)) G := by
    intro f hf t ht u hu hag a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht hu
    rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
    · rfl
    · have hl : f.lhs ⊆ C := fun b hb => by simpa using (hag b hb).symm
      simpa using hC f hf hl ha
    · have hl : f.lhs ⊆ C := fun b hb => by simpa using hag b hb
      simpa using hC f hf hl ha
    · rfl
  have he := hK.eq_of_agree hr (t := fun _ => true) (u := fun x => decide (x ∈ C))
    (by simp) (by simp) (fun a ha => by simp [hKC ha])
  ext x
  simpa using congrFun he x

/-! ### The instance of an edge list -/

private def memE (es : List Edge) (i j : ℕ) : Bool :=
  !((List.range es.length).flatMap fun t => if readE es t = (i, j) then [true] else []).isEmpty

private theorem memE_iff {es : List Edge} {i j : ℕ} : memE es i j = true ↔ (i, j) ∈ es := by
  constructor
  · intro h
    by_contra hn
    have he : ((List.range es.length).flatMap fun t =>
        if readE es t = (i, j) then [true] else []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro t ht
      rw [List.mem_range] at ht
      have hm := readE_mem ht
      split_ifs with h1
      · exact absurd (h1 ▸ hm) hn
      · rfl
    simp [memE, he] at h
  · intro h
    obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.1 h
    have he' : readE es t = (i, j) := by rw [readE_eq ht, he]
    have hne : ((List.range es.length).flatMap fun t =>
        if readE es t = (i, j) then [true] else []) ≠ [] := by
      rw [Ne, List.flatMap_eq_nil_iff]
      intro hc
      have := hc t (List.mem_range.2 ht)
      simp [he'] at this
    simp [memE, hne]

/-- The neighbours of `v` among `0, ..., n - 1`. -/
private def nbL (n : ℕ) (es : List Edge) (v : ℕ) : List ℕ :=
  (List.range n).flatMap fun j => if (memE es v j || memE es j v) then [j] else []

private theorem mem_nbL {n : ℕ} {es : List Edge} {v j : ℕ} :
    j ∈ nbL n es v ↔ j < n ∧ ((v, j) ∈ es ∨ (j, v) ∈ es) := by
  simp only [nbL, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j', hj', hm⟩
    split_ifs at hm with hc
    · rw [List.mem_singleton] at hm
      subst hm
      simpa [memE_iff, hj'] using hc
    · simp at hm
  · rintro ⟨hj, hc⟩
    refine ⟨j, hj, ?_⟩
    have hc' : (memE es v j || memE es j v) = true := by simpa [memE_iff] using hc
    simp [hc']

/-- One dependency `N(v) → {v}` for each vertex `v`. -/
private def fdsL (n : ℕ) (es : List Edge) : List (List ℕ × List ℕ) :=
  (List.range n).map fun v => (nbL n es v, [v])

private abbrev Inst := MinimumCardinalityKeyInstance

private def Good (n : ℕ) (es : List Edge) : Prop := ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

private theorem mem_lhs {n : ℕ} {es : List Edge} {v : ℕ} {x : Fin (n + 1)} :
    x ∈ attrs (n + 1) (nbL n es v) ↔ (x : ℕ) ∈ nbL n es v := by
  simp [attrs]

private theorem mem_deps {n : ℕ} {es : List Edge} {k : ℕ} {f : Cslib.Databases.FD (Fin (n + 1))} :
    f ∈ deps ((n + 1, fdsL n es, k) : Inst) ↔
      ∃ v < n, f = ⟨attrs (n + 1) (nbL n es v), attrs (n + 1) [v]⟩ := by
  simp only [deps, fdsL, List.mem_toFinset, List.map_map, List.mem_map, List.mem_range,
    Function.comp_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩

private theorem wf_out (n : ℕ) (es : List Edge) (k : ℕ) :
    WellFormed ((n + 1, fdsL n es, k + 1) : Inst) := by
  refine ⟨fun f hf => ?_, Nat.succ_pos k⟩
  simp only [fdsL, List.mem_map, List.mem_range] at hf
  obtain ⟨v, hv, rfl⟩ := hf
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have := (mem_nbL.1 hx).1
    omega
  · simp only [List.mem_singleton] at hx
    omega

open Cslib.Databases in
private theorem feasible_iff {n : ℕ} {es : List Edge} (hes : Good n es) (k : ℕ) :
    MinimumCardinalityKeyFeasible ((n + 1, fdsL n es, k + 1) : Inst) ↔ Cov es k := by
  classical
  constructor
  · rintro ⟨K, hcard, hK⟩
    change K.card ≤ k + 1 at hcard
    have hlast : Fin.last n ∈ K := by
      by_contra hl
      have h := superkey_closed hK (C := Finset.univ.erase (Fin.last n))
        (fun x hx => Finset.mem_erase.2 ⟨fun h => hl (h ▸ hx), Finset.mem_univ x⟩)
        (fun f hf _ => by
          obtain ⟨v, hv, rfl⟩ := mem_deps.1 hf
          intro x hx
          simp only [attrs, List.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx
          refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ x⟩
          rw [h, Fin.val_last] at hx
          omega)
      have := Finset.mem_univ (Fin.last n)
      rw [← h] at this
      exact Finset.notMem_erase _ _ this
    refine ⟨(K.erase (Fin.last n)).image Fin.val, ?_, ?_⟩
    · have h1 := Finset.card_image_le (s := K.erase (Fin.last n)) (f := Fin.val)
      have h2 := Finset.card_erase_of_mem hlast
      omega
    · intro e he
      by_contra hc
      simp only [not_or, Finset.mem_image, Finset.mem_erase, not_exists, not_and] at hc
      obtain ⟨hab, hb⟩ := hes e he
      have hnot : ∀ x ∈ K, (x : ℕ) ≠ e.1 ∧ (x : ℕ) ≠ e.2 := by
        intro x hx
        have hxl : ∀ c < n, (x : ℕ) = c → x ≠ Fin.last n := by
          intro c hc' hxc h
          rw [h, Fin.val_last] at hxc
          omega
        exact ⟨fun h => hc.1 x ⟨hxl _ (by omega) h, hx⟩ h,
          fun h => hc.2 x ⟨hxl _ hb h, hx⟩ h⟩
      have h := superkey_closed hK
        (C := Finset.univ.filter fun x : Fin (n + 1) => (x : ℕ) ≠ e.1 ∧ (x : ℕ) ≠ e.2)
        (fun x hx => by simpa using hnot x hx)
        (fun f hf hl => by
          obtain ⟨v, hv, rfl⟩ := mem_deps.1 hf
          intro x hx
          simp only [attrs, List.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx ⊢
          by_cases h1 : v = e.1
          · exfalso
            have hm : e.2 ∈ nbL n es v := mem_nbL.2 ⟨hb, Or.inl (by rw [h1]; exact he)⟩
            have := hl ((mem_lhs (x := ⟨e.2, by omega⟩)).2 hm)
            simp at this
          · by_cases h2 : v = e.2
            · exfalso
              have hm : e.1 ∈ nbL n es v :=
                mem_nbL.2 ⟨by omega, Or.inr (by rw [h2]; exact he)⟩
              have := hl ((mem_lhs (x := ⟨e.1, by omega⟩)).2 hm)
              simp at this
            · omega)
      have := Finset.mem_univ (⟨e.1, by omega⟩ : Fin (n + 1))
      rw [← h] at this
      simp at this
  · rintro ⟨S, hS, hc⟩
    refine ⟨Finset.univ.filter fun x : Fin (n + 1) => (x : ℕ) ∈ S ∨ (x : ℕ) = n, ?_, ?_⟩
    · refine le_trans (Finset.card_le_card_of_injOn Fin.val (t := insert n S) ?_ ?_)
        ((Finset.card_insert_le n S).trans (show S.card + 1 ≤ k + 1 by omega))
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
        rcases hx with h | h
        · exact Or.inr h
        · exact Or.inl h
      · exact fun x _ y _ h => Fin.ext h
    · rw [IsSuperkey, derives_iff_subset_attrClosure]
      intro x _
      by_cases hx : (x : ℕ) ∈ S ∨ (x : ℕ) = n
      · exact subset_attrClosure _ _ (by simpa using hx)
      · simp only [not_or] at hx
        have hxn : (x : ℕ) < n := by omega
        have hg := mem_deps (k := k + 1) (es := es) |>.2 ⟨x, hxn, rfl⟩
        refine rhs_subset_attrClosure hg ?_ (by simp [attrs])
        intro y hy
        apply subset_attrClosure
        have hy' := mem_nbL.1 (mem_lhs.1 hy)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        left
        rcases hy'.2 with h | h
        · have := hc _ h
          simp only at this
          tauto
        · have := hc _ h
          simp only at this
          tauto

private theorem out_iff {n : ℕ} {es : List Edge} (hes : Good n es) (k : ℕ) :
    (WellFormed ((n + 1, fdsL n es, k + 1) : Inst) ∧
      MinimumCardinalityKeyFeasible ((n + 1, fdsL n es, k + 1) : Inst)) ↔ Cov es k := by
  rw [← feasible_iff hes k]
  exact and_iff_right (wf_out n es k)

/-! ### The reduction on decoded instances -/

private noncomputable abbrev tgt := minimumCardinalityKeyDec

private def OUTi (k n : ℕ) (bits : Bits) : Bits :=
  bitEncode ((n + 1, fdsL n (selected n bits), k + 1) : Inst)

private def NO : Bits := bitEncode ((0, [], 0) : Inst)

private def core (k n : ℕ) (bits : Bits) : Bits :=
  if decide (bits.length = (pairs n).length) then
    if decide (n < k) then NO else OUTi k n bits
  else NO

private theorem tgt_enc (i : Inst) :
    tgt (bitEncode i) = true ↔ WellFormed i ∧ MinimumCardinalityKeyFeasible i := by
  simp [tgt, minimumCardinalityKeyDec, bitDecode_bitEncode]

private theorem tgt_no : tgt NO = false := by
  rw [Bool.eq_false_iff, Ne, NO, tgt_enc]
  exact fun h => absurd h.1.2 (lt_irrefl 0)

private theorem core_spec (k n : ℕ) (bits : Bits) :
    tgt (core k n bits) = true ↔ bits.length = (pairs n).length ∧
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  unfold core
  by_cases hb : bits.length = (pairs n).length
  · rw [vc_iff hb, and_iff_right hb]
    simp only [decide_eq_true hb, ↓reduceIte]
    by_cases hk : n < k
    · simp only [decide_eq_true hk, ↓reduceIte, tgt_no, Bool.false_eq_true, false_iff]
      rintro ⟨h, -⟩
      omega
    · simp only [decide_eq_false hk, Bool.false_eq_true, ↓reduceIte, OUTi]
      rw [tgt_enc, out_iff (selected_spec hb)]
      exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, tgt_no, false_and, iff_self]

/-! ### Parsing the vertex cover instance -/

private def stG (o : Option Bool → Bool → Bits) : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, o none true)
  | none, false => (some false, [])
  | some false, true => (some false, o (some false) true)
  | some false, false => (some true, [])
  | some true, a => (some true, o (some true) a)

private def pk : Bits → Bits :=
  scan (stG fun q _ => if q = none then [true] else []) (fun _ => []) none

private def pn : Bits → Bits :=
  scan (stG fun q _ => if q = some false then [true] else []) (fun _ => []) none

private def pb : Bits → Bits :=
  scan (stG fun q a => if q = some true then [a] else []) (fun _ => []) none

private def pf (s : Bits) : Bool :=
  (scan (stG fun _ _ => []) (fun q => [decide (q = some true)]) none s).headD false

private theorem scan_cons {Q : Type} (st : Q → Bool → Q × Bits) (fin : Q → Bits) (q : Q)
    (a : Bool) (l : Bits) : scan st fin q (a :: l) = (st q a).2 ++ scan st fin (st q a).1 l :=
  rfl

private theorem scanRep (o : Option Bool → Bool → Bits) (fin : Option Bool → Bits)
    (q : Option Bool) (hq : (stG o q true).1 = q) (k : ℕ) (r : Bits) :
    scan (stG o) fin q (List.replicate k true ++ r) =
      (List.replicate k (stG o q true).2).flatten ++ scan (stG o) fin q r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, List.flatten_cons, List.append_assoc]
    rw [scan_cons, hq, ih]

private theorem scanTop (o : Option Bool → Bool → Bits) (fin : Option Bool → Bits) (l : Bits) :
    scan (stG o) fin (some true) l = l.flatMap (o (some true)) ++ fin (some true) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.append_assoc, ← ih]
    rfl

private theorem scan_enc (o : Option Bool → Bool → Bits) (fin : Option Bool → Bits)
    (k n : ℕ) (bits : Bits) :
    scan (stG o) fin none (encodeKG k n bits) = (List.replicate k (o none true)).flatten ++
      ((List.replicate n (o (some false) true)).flatten ++
        (bits.flatMap (o (some true)) ++ fin (some true))) := by
  unfold encodeKG
  rw [scanRep o fin none rfl, scan_cons]
  change _ ++ ([] ++ scan (stG o) fin (some false) _) = _
  rw [List.nil_append, scanRep o fin (some false) rfl, scan_cons]
  change _ ++ (_ ++ ([] ++ scan (stG o) fin (some true) _)) = _
  rw [List.nil_append, scanTop]
  rfl

private theorem flatMap_nil' (l : Bits) : l.flatMap (fun _ => ([] : Bits)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

private theorem pk_enc (k n : ℕ) (bits : Bits) : pk (encodeKG k n bits) = u k := by
  simp [pk, scan_enc, flatMap_nil', u]

private theorem pn_enc (k n : ℕ) (bits : Bits) : pn (encodeKG k n bits) = u n := by
  simp [pn, scan_enc, flatMap_nil', u]

private theorem pb_enc (k n : ℕ) (bits : Bits) : pb (encodeKG k n bits) = bits := by
  simp [pb, scan_enc]

private theorem pf_enc (k n : ℕ) (bits : Bits) : pf (encodeKG k n bits) = true := by
  simp [pf, scan_enc, flatMap_nil']

private theorem split1 (s : Bits) :
    (∃ k r, s = List.replicate k true ++ false :: r) ∨ s = List.replicate s.length true := by
  induction s with
  | nil => exact Or.inr rfl
  | cons a s ih =>
    cases a with
    | false => exact Or.inl ⟨0, s, rfl⟩
    | true =>
      rcases ih with ⟨k, r, hs⟩ | hs
      · exact Or.inl ⟨k + 1, r, by rw [hs]; rfl⟩
      · exact Or.inr (by rw [List.length_cons, List.replicate_succ, ← hs])

private theorem pf_bad1 (a : ℕ) : pf (List.replicate a true) = false := by
  rw [pf, ← List.append_nil (List.replicate a true), scanRep _ _ none rfl]
  simp [stG, scan]

private theorem pf_bad2 (a c : ℕ) : pf (List.replicate a true ++ false :: List.replicate c true) =
    false := by
  rw [pf, scanRep _ _ none rfl, scan_cons, ← List.append_nil (List.replicate c true)]
  change (_ ++ ([] ++ scan _ _ (some false) _)).headD false = false
  rw [scanRep _ _ (some false) rfl]
  simp [stG, scan]

private theorem pf_shape {s : Bits} (h : pf s = true) : ∃ k n bits, s = encodeKG k n bits := by
  rcases split1 s with ⟨k, r, rfl⟩ | hs
  · rcases split1 r with ⟨n, bits, rfl⟩ | hr
    · exact ⟨k, n, bits, rfl⟩
    · rw [hr, pf_bad2] at h
      exact absurd h Bool.false_ne_true
  · rw [hs, pf_bad1] at h
    exact absurd h Bool.false_ne_true

private def F (s : Bits) : Bits := if pf s then core (pk s).length (pn s).length (pb s) else NO

open Classical in
private theorem F_spec (s : Bits) : vertexCoverDec s = tgt (F s) := by
  unfold vertexCoverDec kgDec F
  by_cases hf : pf s = true
  · obtain ⟨k, n, bits, rfl⟩ := pf_shape hf
    simp only [hf, ↓reduceIte, pk_enc, pn_enc, pb_enc, u_len]
    apply Bool.eq_iff_iff.2
    rw [decide_eq_true_iff, core_spec]
    constructor
    · rintro ⟨k', n', bits', he, hl, hP⟩
      have e1 := congrArg (fun t => (pk t).length) he
      have e2 := congrArg (fun t => (pn t).length) he
      have e3 := congrArg pb he
      simp only [pk_enc, pn_enc, pb_enc, u_len] at e1 e2 e3
      subst e1 e2 e3
      exact ⟨hl, hP⟩
    · rintro ⟨hl, hP⟩
      exact ⟨k, n, bits, rfl, hl, hP⟩
  · have hn : ¬ ∃ k n bits, encodeKG k n bits = s ∧ bits.length = (pairs n).length ∧
        ∃ t : Finset (Fin n), t.card = k ∧ (toGraph n bits).IsVertexCover (t : Set (Fin n)) := by
      rintro ⟨k, n, bits, rfl, -⟩
      exact hf (pf_enc k n bits)
    simp only [hf, Bool.false_eq_true, ↓reduceIte, tgt_no]
    exact decide_eq_false hn

/-! ### Polynomial time -/

private theorem T.or {I : Type} {x : I → Bits} {b : I → Bool} {c : I → Bool} (h : T x b)
    (k : T x c) : T x (fun i => b i || c i) := by
  obtain ⟨f, hf, he⟩ := h.cond (constW [true]) (k.cond (constW [true]) (constW [false]))
  exact ⟨_, polyHead hf, fun i => by simp only [he]; cases b i <;> cases c i <;> rfl⟩

private theorem fstU {I : Type} {x : I → Bits} {e : I → Edge} (h : W x (fun i => rawEdge (e i))) :
    U x (fun i => (e i).1) := by
  simpa [rawEdge] using h.map polyFirstFrame

private theorem sndU {I : Type} {x : I → Bits} {e : I → Edge} (h : W x (fun i => rawEdge (e i))) :
    U x (fun i => (e i).2) := by
  simpa [rawEdge] using h.map polyAfterFrame

private theorem edgeW {I : Type} {x : I → Bits} {e : I → Edge} (h1 : U x (fun i => (e i).1))
    (h2 : U x (fun i => (e i).2)) :
    W x (fun i => rawEdge (e i)) :=
  h1.pack h2
private theorem u_flat (l : List Edge) : u l.length = l.flatMap (fun _ => [true]) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact List.replicate_succ.trans (congrArg (List.cons true) ih)

private theorem pairsLenU {I : Type} {x : I → Bits} {n : I → ℕ} (hn : U x n) : U x
    (fun i => (pairs (n i)).length) := by
  have h := pairsW (g := fun _ _ => [true]) hn (constW [true])
  simpa only [U, u_flat] using h
/-! ### Polynomial time of the emitter -/

private theorem notEmptyT {I : Type} {x : I → Bits} {y : I → Bits} (h : W x y) :
    T x (fun i => !(y i).isEmpty) := by
  obtain ⟨f, hf, he⟩ := h
  have h1 : T x (fun i => (y i).isEmpty) := ⟨_, hf.comp polyIsEmpty, fun i => by simp [he]⟩
  obtain ⟨g, hg, hd⟩ := h1.cond (constW [false]) (constW [true])
  exact ⟨_, polyHead hg, fun i => by simp only [hd]; cases (y i).isEmpty <;> rfl⟩

private theorem enc_list {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap fun a => delimit (bitEncode a) := by
  change ((l.map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

private theorem enc_fds (n : ℕ) (es : List Edge) : bitEncode (fdsL n es) =
    (List.range n).flatMap (fun v => delimit (delimit ((List.range n).flatMap fun j =>
      if (memE es v j || memE es j v) then delimit (encodeNat j) else []) ++
        delimit (encodeNat v))) := by
  rw [enc_list, fdsL, List.flatMap_map]
  apply List.flatMap_congr
  intro v _
  change delimit (delimit (bitEncode (nbL n es v)) ++ bitEncode [v]) = _
  rw [enc_list, enc_list, nbL, List.flatMap_assoc]
  congr 3
  · apply List.flatMap_congr
    intro j _
    split
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl
    · rfl
  · simp

private theorem memT {I : Type} {x : I → Bits} {es : I → List Edge} {a b : I → ℕ}
    (hs : W x (fun i => stream (es i))) (hm : U x (fun i => (es i).length)) (ha : U x a)
    (hb : U x b) : T x (fun i => memE (es i) (a i) (b i)) := by
  unfold memE
  apply notEmptyT
  apply W.loop hm
  have hr := readW hs.up indexU
  have ci := eqT (fstU hr) (upU ha)
  have cj := eqT (sndU hr) (upU hb)
  have e : ∀ r : I × ℕ, (if readE (es r.1) r.2 = (a r.1, b r.1) then [true] else []) =
      if decide ((readE (es r.1) r.2).1 = a r.1) then
        (if decide ((readE (es r.1) r.2).2 = b r.1) then [true] else []) else [] := by
    intro r
    simp only [Prod.ext_iff, decide_eq_true_eq, ite_and]
  simp_rw [e]
  exact ci.cond (cj.cond (constW _) (constW _)) (constW _)

private theorem outW {I : Type} {x : I → Bits} {y : I → Bits} {m : I → ℕ} {n : I → ℕ}
    (hk : U x m) (hn : U x n) (hb : W x y) :
    W x (fun i => OUTi (m i) (n i) (y i)) := by
  have sel := selectedW hn hb
  have e : ∀ i, OUTi (m i) (n i) (y i) = delimit (encodeNat (n i + 1)) ++
      (delimit ((List.range (n i)).flatMap (fun v => delimit (delimit
        ((List.range (n i)).flatMap fun j =>
          if (memE (selected (n i) (y i)) v j || memE (selected (n i) (y i)) j v) then
            delimit (encodeNat j) else []) ++ delimit (encodeNat v)))) ++
        encodeNat (m i + 1)) := by
    intro i
    rw [OUTi, ← enc_fds]
    rfl
  simp_rw [e]
  have hs2 := sel.1.up.up
  have hm2 := sel.2.up.up
  have c1 := memT hs2 hm2 (upU indexU) indexU
  have c2 := memT hs2 hm2 indexU (upU indexU)
  have inner : W (extX (extX x)) (fun q =>
      if (memE (selected (n q.1.1) (y q.1.1)) q.1.2 q.2 ||
        memE (selected (n q.1.1) (y q.1.1)) q.2 q.1.2) then
        delimit (encodeNat q.2) else []) :=
    (c1.or c2).cond ((W.bin indexU).map polyDelimit) (constW [])
  have body : W (extX x) (fun p => delimit (delimit
      ((List.range (n p.1)).flatMap fun j =>
        if (memE (selected (n p.1) (y p.1)) p.2 j || memE (selected (n p.1) (y p.1)) j p.2) then
          delimit (encodeNat j) else []) ++ delimit (encodeNat p.2))) :=
    ((W.loop (upU hn) inner).pack ((W.bin indexU).map polyDelimit)).map polyDelimit
  exact (W.bin (W.add hn (constU 1))).pack ((W.loop hn body).pack (W.bin (W.add hk (constU 1))))

private theorem coreW {I : Type} {x : I → Bits} {y : I → Bits} {m : I → ℕ} {n : I → ℕ}
    (hk : U x m) (hn : U x n) (hb : W x y) :
    W x (fun i => core (m i) (n i) (y i)) := by
  have c1 : T x (fun i => decide ((y i).length = (pairs (n i)).length)) :=
    eqT (lengthU hb) (pairsLenU hn)
  have c2 : T x (fun i => decide (n i < m i)) := W.lt hn hk
  exact c1.cond (c2.cond (constW _) (outW hk hn hb)) (constW _)

private theorem FW : W (fun s : Bits => s) F := by
  have hpf : T (fun s : Bits => s) pf := ⟨pf, polyHead (polyScan _ _ _), fun _ => rfl⟩
  have hk : U (fun s : Bits => s) (fun s => (pk s).length) := lengthU
      ⟨pk, polyScan _ _ _, fun _ => rfl⟩
  have hn : U (fun s : Bits => s) (fun s => (pn s).length) := lengthU
      ⟨pn, polyScan _ _ _, fun _ => rfl⟩
  have hb : W (fun s : Bits => s) pb := ⟨pb, polyScan _ _ _, fun _ => rfl⟩
  exact hpf.cond (coreW hk hn hb) (constW _)

end Helpers

/-- **SAT reduces to MINIMUM CARDINALITY KEY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR26]; Lucchesi and Osborn
(1978). -/
public theorem satDec_polyManyOneRed_minimumCardinalityKey :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumCardinalityKeyDec
    := by
  refine Cslib.Complexity.PolyManyOneRed.trans (Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.PolyManyOneRed.trans Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec
      Cslib.Complexity.Karp.cliqueDec_polyManyOneRed_indSetDec)
    Cslib.Complexity.Karp.indSetDec_polyManyOneRed_vertexCoverDec) ?_
  obtain ⟨f, hf, he⟩ := FW
  exact ⟨f, hf, fun s => by rw [he]; exact F_spec s⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumCardinalityKey
