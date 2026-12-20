/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DeadlockExposurePacketSwitchingDefs
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to deadlock exposure in packet switching networks

`satDec_polyManyOneRed_deadlockExposurePacketSwitching` composes the library reductions
SAT ≤ VERTEX-COVER ≤ SUBSET-SUM with a network built from a SUBSET-SUM instance
`(a₀, …, a_{m-1}; t)`. Vertex `0` has `t` buffers, vertex `1` has one, and item vertex `j + 2`
has `max(a_j, 1)` buffers. The routes are `[0]` with window `1`, `[0, j + 2]` with window `a_j`,
and `[1, 0]` together with `[1, j + 2, 0]`, which share one window `t`. In a deadlock vertex `0`
is full, each packet there waits for a full item vertex, and the packets filling those item
vertices use the shared window. So the full item vertices pick a sublist summing to exactly `t`.
Target `0` goes to the empty network, which is a yes-instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockExposurePacketSwitching

section Helpers

-- The bounded output loop is adapted from the ATLAS line graph clique partition reduction.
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

private theorem constW {I : Type} {x : I → Bits}
    (a : Bits) : W x (fun _ => a) := ⟨_, polyConst a, fun _ => rfl⟩

private theorem W.map {I : Type} {x y : I → Bits}
    (h : W x y) {f : Bits → Bits} (hf : IsPolyTime f) :
    W x (fun i => f (y i)) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp hf, fun i => congrArg f (he i)⟩

private theorem W.app {I : Type} {x y z : I → Bits}
    (h : W x y) (k : W x z) : W x (fun i => y i ++ z i) := by
  obtain ⟨_, hf, he⟩ := h
  obtain ⟨_, hg, hd⟩ := k
  exact ⟨_, polyAppend hf hg, fun i => by rw [he, hd]⟩

private theorem W.pack {I : Type} {x y z : I → Bits}
    (h : W x y) (k : W x z) : W x (fun i => delimit (y i) ++ z i) :=
  (h.map polyDelimit).app k

private theorem T.cond {I : Type} {x y z : I → Bits} {b : I → Bool}
    (h : T x b) (k : W x y) (l : W x z) :
    W x (fun i => if b i then y i else z i) := by
  obtain ⟨_, hb, hd⟩ := h
  obtain ⟨_, hf, he⟩ := k
  obtain ⟨_, hg, ha⟩ := l
  exact ⟨_, polyIte hb hf hg, fun i => by rw [hd, he, ha]⟩

private def extX {I : Type} (x : I → Bits) (p : I × ℕ) := delimit (u p.2) ++ x p.1

private theorem W.up {I : Type} {x y : I → Bits}
    (h : W x y) : W (extX x) (fun p => y p.1) := by
  obtain ⟨f, hf, he⟩ := h
  exact ⟨_, polyAfterFrame.comp hf, fun i => by simp [comp_apply, extX, he]⟩

private theorem indexU {I : Type} {x : I → Bits} : U (extX x) Prod.snd :=
  ⟨_, polyFirstFrame, fun _ => firstFrame_delimit _ _⟩

private theorem W.loop {I : Type} {x : I → Bits} {n : I → ℕ}
    {g : I → ℕ → Bits}
    (hn : U x n)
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

private theorem W.bin {I : Type} {x : I → Bits} {n : I → ℕ}
    (h : U x n) : W x (fun i => encodeNat (n i)) := by
  simpa only [u_len] using h.map binary

private theorem W.add {I : Type} {x : I → Bits} {m n : I → ℕ}
    (h : U x m) (k : U x n) : U x (fun i => m i + n i) := by
  simpa only [U, u, List.replicate_add] using h.app k

private theorem constU {I : Type} {x : I → Bits}
    (a : ℕ) : U x (fun _ => a) := constW _
private def blocksOf (bs : List Bits) := (bs.map delimit).flatten

private theorem getW {I : Type} {x : I → Bits} {n : I → ℕ} {bs : I → List Bits}
    (h : W x (fun i => blocksOf (bs i)))
    (k : U x n) : W x (fun i => (bs i).getD (n i) []) := by
  obtain ⟨_, hf, he⟩ := W.bin k
  obtain ⟨_, hg, hd⟩ := h
  exact ⟨_, polyFrameAt hf hg, fun i => by
    simp [he, hd, frameAt, blocksOf, undelimitBlocks_flatten_delimit]⟩

private abbrev Inst := DeadlockExposurePacketSwitchingInstance

private def wt (a : List ℕ) (j : ℕ) := a.getD j 0

private def cap (w : ℕ) := if w = 0 then 1 else w

private def net (a : List ℕ) (t : ℕ) : Inst :=
  let r := List.range a.length
  (a.length + 2,
   r.map (fun j => (0, j + 2)) ++ r.map (fun j => (1, j + 2)) ++ [(0, 1)],
   t :: 1 :: r.map (fun j => cap (wt a j)),
   [0] :: [1, 0] :: (r.map (fun j => [0, j + 2]) ++ r.map (fun j => [1, j + 2, 0])),
   (0, 0, 1) :: (1, 0, t) :: r.map (fun j => (0, j + 2, wt a j)))

private def emptyNet : Inst := (0, [], [], [], [])

private def output (a : List ℕ) (t : ℕ) :=
  if t = 0 then bitEncode emptyNet else bitEncode (net a t)

private theorem W.empty {I : Type} {x y : I → Bits}
    (h : W x y) : T x (fun i => (y i).isEmpty) := by
  obtain ⟨_, hf, he⟩ := h
  exact ⟨_, hf.comp polyIsEmpty, fun i => by simp [he]⟩

private theorem empty_num (v : ℕ) : (encodeNat v).isEmpty = decide (v = 0) := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq]
  simpa using (decodeNat_eq_zero_iff (encodeNat v)).symm

private theorem W.rangeMap {I : Type} {x : I → Bits} {n : I → ℕ}
    {α : Type} [BitstringEncoding α] {g : I → ℕ → α}
    (hn : U x n) (hg : W (extX x) (fun p => bitEncode (g p.1 p.2))) :
    W x (fun i => bitEncode ((List.range (n i)).map (g i))) := by
  convert W.loop (g := fun i j => delimit (bitEncode (g i j))) hn (hg.map polyDelimit) using 1
  funext i
  change (((List.range _).map _ |>.map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, comp_def]

private theorem enc_append {α : Type} [BitstringEncoding α] (a b : List α) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  change (((a ++ b).map bitEncode).map delimit).flatten =
    ((a.map bitEncode).map delimit).flatten ++ ((b.map bitEncode).map delimit).flatten
  simp

private theorem polyOutput :
    W (fun p : List ℕ × ℕ => encodeSS p.1 p.2) (fun p => output p.1 p.2) := by
  let s (p : List ℕ × ℕ) := encodeSS p.1 p.2
  have ht : W s (fun p => encodeNat p.2) :=
    ⟨_, polyFirstFrame, fun _ => firstFrame_delimit _ _⟩
  have ha : W s (fun p => blocksOf (p.1.map encodeNat)) :=
    ⟨_, polyAfterFrame, fun p => by
      simp [s, encodeSS, blocksOf, List.flatMap_def, comp_def]⟩
  have hn : U s (fun p => p.1.length) := by
    have h := ha.map (show IsPolyTime (marks [true]) from polyBlocks _ _ _)
    convert h using 1
    funext p
    rw [blocksOf, marks_frames, List.length_map]
    change u p.1.length = _
    generalize p.1.length = l
    induction l with
    | zero => rfl
    | succ l ih => simp [u, List.replicate_succ] at ih ⊢
  have hw : W (extX s) (fun p => encodeNat (wt p.1.1 p.2)) := by
    convert getW (bs := fun p : (List ℕ × ℕ) × ℕ => p.1.1.map encodeNat) ha.up indexU using 1
    funext p
    simp only [wt, List.getD, List.getElem?_map]
    cases p.1.1[p.2]? <;> rfl
  have hc : W (extX s) (fun p => encodeNat (cap (wt p.1.1 p.2))) := by
    simpa only [cap, empty_num, decide_eq_true_eq, apply_ite encodeNat] using
      hw.empty.cond (constW (encodeNat 1)) hw
  have hj := W.bin (W.add (indexU (x := s)) (constU 2))
  have he (v : ℕ) : W s (fun p =>
      bitEncode ((List.range p.1.length).map fun j => (v, j + 2))) :=
    W.rangeMap hn ((constW (encodeNat v)).pack hj)
  have hr : W s (fun p =>
      bitEncode ((List.range p.1.length).map fun j => [0, j + 2])) :=
    W.rangeMap hn ((constW (encodeNat 0)).pack (hj.pack (constW [])))
  have hk : W s (fun p =>
      bitEncode ((List.range p.1.length).map fun j => [1, j + 2, 0])) :=
    W.rangeMap hn ((constW (encodeNat 1)).pack (hj.pack (constW (bitEncode ([0] : List ℕ)))))
  have hb : W s (fun p =>
      bitEncode ((List.range p.1.length).map fun j => cap (wt p.1 j))) :=
    W.rangeMap hn hc
  have hv : W s (fun p =>
      bitEncode ((List.range p.1.length).map fun j => (0, j + 2, wt p.1 j))) :=
    W.rangeMap hn ((constW (encodeNat 0)).pack (hj.pack hw))
  have hnet : W s (fun p => bitEncode (net p.1 p.2)) := by
    have edges := ((he 0).app (he 1)).app (constW (bitEncode ([(0, 1)] : List (ℕ × ℕ))))
    have routes := hr.app hk
    simp only [← enc_append] at edges routes
    have one (v w : ℕ) : W s (fun p => bitEncode ((v, w, p.2) : ℕ × ℕ × ℕ)) :=
      (constW (encodeNat v)).pack ((constW (encodeNat w)).pack ht)
    exact (W.bin (W.add hn (constU 2))).pack (edges.pack
      ((ht.pack ((constW (encodeNat 1)).pack hb)).pack
      (((constW (bitEncode ([0] : List ℕ))).pack
        ((constW (bitEncode ([1, 0] : List ℕ))).pack routes)).pack
      ((constW (bitEncode ((0, 0, 1) : ℕ × ℕ × ℕ))).pack
        ((one 1 0).pack hv)))))
  simpa only [output, empty_num, decide_eq_true_eq] using
    ht.empty.cond (constW (bitEncode emptyNet)) hnet

private theorem routesLen (a : List ℕ) (t : ℕ) :
    (net a t).2.2.2.1.length = a.length + a.length + 2 := by simp [net]

private theorem routeA (a : List ℕ) (t j : ℕ) (hj : j < a.length) :
    route (net a t) (j + 2) = [0, j + 2] := by
  simp [route, net, List.getD, List.getElem?_append, hj]

private theorem routeB (a : List ℕ) (t j : ℕ) (hj : j < a.length) :
    route (net a t) (a.length + j + 2) = [1, j + 2, 0] := by
  simp [route, net, List.getD, hj]

private theorem splitRoute (a : List ℕ) (t ρ : ℕ) (h : ρ < (net a t).2.2.2.1.length) :
    ρ = 0 ∨ ρ = 1 ∨ (∃ j < a.length, ρ = j + 2) ∨
      ∃ j < a.length, ρ = a.length + j + 2 := by
  rw [routesLen] at h
  by_cases e : ρ < 2
  · omega
  by_cases k : ρ < a.length + 2
  · exact .inr (.inr (.inl ⟨ρ - 2, by omega, by omega⟩))
  exact .inr (.inr (.inr ⟨ρ - a.length - 2, by omega, by omega⟩))

private theorem buf (a : List ℕ) (t j : ℕ) (hj : j < a.length) :
    buffers (net a t) (j + 2) = cap (wt a j) := by
  simp [buffers, net, List.getD, hj]

private theorem win (a : List ℕ) (t j : ℕ) (hj : j < a.length) :
    window (net a t) 0 (j + 2) = wt a j := by
  have aux (l : List ℕ) (h : j ∈ l) :
      ((l.map fun k => (0, k + 2, wt a k)).find?
        fun e => decide (e.1 = 0 ∧ e.2.1 = j + 2)) = some (0, j + 2, wt a j) := by
    induction l with
    | nil => contradiction
    | cons k l ih =>
      by_cases e : k = j
      · simp [e]
      · have h' := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
        simpa [e] using h'
  simpa [window, net] using congrArg (fun x : Option (ℕ × ℕ × ℕ) =>
    (x.map fun e => e.2.2).getD 0) (aux (List.range a.length) (List.mem_range.mpr hj))

private theorem wf (a : List ℕ) (t : ℕ) (ht : 0 < t) : WellFormed (net a t) := by
  have nd {α : Type} (f : ℕ → α) (h : Injective f) :
      ((List.range a.length).map f).Nodup := List.nodup_range.map h
  refine ⟨⟨?_, ?_⟩, by simp [net], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [net, List.nodup_append, nd (fun j => (0, j + 2)) (by intro i j; simp),
      nd (fun j => (1, j + 2)) (by intro i j; simp)]
    grind
  · simp [net]
    grind
  · simp [net, ht, cap]
    grind
  · simp [net, List.nodup_append, nd (fun j => [0, j + 2]) (by intro i j; simp),
      nd (fun j => [1, j + 2, 0]) (by intro i j; simp)]
  · simp [net, List.isChain_cons_cons]
    grind
  · simp [net, comp_def, nd (fun j => (0, j + 2)) (by intro i j; simp)]
  · intro e he
    simp only [net, List.mem_cons, List.mem_map, List.mem_range] at he
    rcases he with rfl | rfl | ⟨j, hj, rfl⟩
    · exact ⟨0, by rw [routesLen]; omega, rfl, rfl⟩
    · exact ⟨1, by rw [routesLen]; omega, rfl, rfl⟩
    · exact ⟨j + 2, by rw [routesLen]; omega, by simp [source, dest, routeA a t j hj]⟩
  · intro ρ h
    rcases splitRoute a t ρ h with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact ⟨(0, 0, 1), by simp [net], rfl, rfl⟩
    · exact ⟨(1, 0, t), by simp [net], rfl, rfl⟩
    · exact ⟨(0, j + 2, wt a j), by simp [net, hj], by simp [source, dest, routeA a t j hj]⟩
    · exact ⟨(1, 0, t), by simp [net], by simp [source, dest, routeB a t j hj]⟩

private theorem weights (a : List ℕ) : (List.range a.length).map (wt a) = a := by
  apply List.ext_getElem
  · simp
  · intro j _ hj
    simp [wt, List.getD, hj]

private theorem single (l : List ℕ) (hl : l.Nodup) (j : ℕ) (f : ℕ → ℕ) :
    (l.map fun i => if i = j then f i else 0).sum = if j ∈ l then f j else 0 := by
  induction l with
  | nil => simp
  | cons k l ih =>
    obtain ⟨hk, hn⟩ := List.nodup_cons.mp hl
    by_cases e : k = j
    · subst k
      simp [ih hn, hk]
    · simp [ih hn, e, Ne.symm e]

private abbrev Packet := ℕ × ℕ

private theorem countSum (l : List ℕ) (P : List Packet) (p : ℕ → Packet → Bool)
    (q : Packet → Bool) (h : ∀ z ∈ P,
      (l.map fun j => if p j z then 1 else 0).sum = if q z then 1 else 0) :
    (l.map fun j => P.countP (p j)).sum = P.countP q := by
  induction P with
  | nil => simp
  | cons z P ih =>
    simp only [List.countP_cons, List.sum_map_add, ih (fun w hw => h w (by simp [hw])),
      h z (by simp)]

private theorem sumLe (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ j ∈ l, f j ≤ g j) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h j (by simp)) (ih fun k hk => h k (by simp [hk]))

private def send (j : ℕ) : Packet := (j + 2, 0)
private def back (a : List ℕ) (j : ℕ) : Packet := (a.length + j + 2, 1)

private def batch (a l : List ℕ) (f : ℕ → Packet) :=
  l.flatMap fun j => List.replicate (wt a j) (f j)

private theorem countBatch (a l : List ℕ) (f : ℕ → Packet) (p : Packet → Bool) :
    (batch a l f).countP p = (l.map fun j => if p (f j) then wt a j else 0).sum := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [batch, List.flatMap_cons, List.countP_append, List.countP_replicate,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private theorem memBatch (a l : List ℕ) (f : ℕ → Packet) (z : Packet) :
    z ∈ batch a l f → ∃ j ∈ l, wt a j ≠ 0 ∧ z = f j := by
  simp [batch, List.mem_flatMap, List.mem_replicate]

private theorem mapEq (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ j ∈ l, f j = g j) :
    (l.map f).sum = (l.map g).sum := congrArg List.sum (List.map_congr_left h)

private theorem forward (a : List ℕ) (t : ℕ)
    (h : ∃ s : List ℕ, s.Sublist a ∧ s.sum = t) :
    DeadlockExposurePacketSwitchingFeasible (net a t) := by
  obtain ⟨s, hs, ht⟩ := h
  rw [← weights a] at hs
  obtain ⟨l, hl, rfl⟩ := List.sublist_map_iff.mp hs
  have hn := hl.nodup List.nodup_range
  have lt (j : ℕ) (hj : j ∈ l) := List.mem_range.mp (hl.subset hj)
  let i := net a t
  let P := batch a l send ++ batch a l (back a)
  have count (p : ℕ → ℕ → ℕ → Bool) :
      (P.countP fun z => p (location i z) (source i z.1) (dest i z.1)) =
        (l.map fun j => if p 0 0 (j + 2) then wt a j else 0).sum +
        (l.map fun j => if p (j + 2) 1 0 then wt a j else 0).sum := by
    rw [List.countP_append, countBatch, countBatch]
    apply congrArg₂ Nat.add
    · apply mapEq
      intro j hj
      simp [i, send, location, source, dest, routeA a t j (lt j hj)]
    · apply mapEq
      intro j hj
      simp [i, back, location, source, dest, routeB a t j (lt j hj)]
  have occ (v : ℕ) := count (fun x _ _ => decide (x = v))
  have tr (v w : ℕ) := count (fun _ x y => decide (x = v ∧ y = w))
  have o : occupancy i P 0 = t := by simpa [occupancy, ht] using occ 0
  have o1 : occupancy i P 1 = 0 := by simpa [occupancy] using occ 1
  have oj (j : ℕ) : occupancy i P (j + 2) = if j ∈ l then wt a j else 0 := by
    simpa [occupancy, single l hn j (wt a)] using occ (j + 2)
  have tr0 : inTransit i P 0 0 = 0 := by simpa [inTransit] using tr 0 0
  have tr1 : inTransit i P 1 0 = t := by simpa [inTransit, ht] using tr 1 0
  have trj (j : ℕ) : inTransit i P 0 (j + 2) = if j ∈ l then wt a j else 0 := by
    simpa [inTransit, single l hn j (wt a)] using tr 0 (j + 2)
  have packets (z : Packet) (hz : z ∈ P) :
      z.1 < i.2.2.2.1.length ∧ z.2 < (route i z.1).length ∧
      z.2 + 1 ≠ (route i z.1).length ∧
      buffers i ((route i z.1).getD (z.2 + 1) 0) ≤
        occupancy i P ((route i z.1).getD (z.2 + 1) 0) := by
    rcases List.mem_append.mp hz with h | h
    · obtain ⟨j, hj, hw, rfl⟩ := memBatch _ _ _ _ h
      have hr : route i (j + 2) = _ := routeA a t j (lt j hj)
      have hb : buffers i (j + 2) = _ := buf a t j (lt j hj)
      have len : i.2.2.2.1.length = _ := routesLen a t
      have := lt j hj
      simp [send, hr, hb, oj, hj, cap, hw, len]
      omega
    · obtain ⟨j, hj, _, rfl⟩ := memBatch _ _ _ _ h
      have hr : route i (a.length + j + 2) = _ := routeB a t j (lt j hj)
      have hb : buffers i 0 = t := rfl
      have len : i.2.2.2.1.length = _ := routesLen a t
      have := lt j hj
      simp [back, hr, hb, o, len]
      omega
  have bounds (ρ : ℕ) (hρ : ρ < i.2.2.2.1.length) :
      inTransit i P (source i ρ) (dest i ρ) ≤ window i (source i ρ) (dest i ρ) ∧
      (window i (source i ρ) (dest i ρ) ≤ inTransit i P (source i ρ) (dest i ρ) ∨
        buffers i (source i ρ) ≤ occupancy i P (source i ρ)) := by
    have zero : buffers i 0 ≤ occupancy i P 0 := o.ge
    have one : inTransit i P 1 0 = window i 1 0 := tr1
    rcases splitRoute a t ρ hρ with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact ⟨tr0.le.trans (Nat.zero_le _), Or.inr zero⟩
    · exact ⟨one.le, Or.inl one.ge⟩
    · have hr : route i (j + 2) = _ := routeA a t j hj
      have hw : window i 0 (j + 2) = _ := win a t j hj
      simp [source, dest, hr, trj, hw, zero]
      split <;> omega
    · have hr : route i (a.length + j + 2) = _ := routeB a t j hj
      simp [source, dest, hr, one]
  refine ⟨P, fun z hz => ⟨(packets z hz).1, (packets z hz).2.1⟩, ?_,
    fun ρ hρ => (bounds ρ hρ).1, fun ρ hρ => (bounds ρ hρ).2,
    fun z hz => (packets z hz).2.2.1, fun z hz => (packets z hz).2.2.2⟩
  intro v hv
  change occupancy i P v ≤ buffers i v
  match v with
  | 0 => exact o.le
  | 1 => exact o1.le.trans (Nat.zero_le _)
  | j + 2 =>
    change j + 2 < a.length + 2 at hv
    rw [oj, buf a t j (by omega)]
    unfold cap
    split_ifs <;> omega

private theorem countLe (P : List Packet) (p q : Packet → Bool)
    (h : ∀ z ∈ P, p z → q z) : P.countP p ≤ P.countP q := by
  induction P with
  | nil => exact le_rfl
  | cons z P ih =>
    rw [List.countP_cons, List.countP_cons]
    have hz := h z (by simp)
    have := ih fun w hw => h w (by simp [hw])
    split_ifs <;> grind

-- The singleton route forces vertex zero to be full. Every packet there points to a
-- full item. Conversely all packets occupying those items use the shared window.
private theorem backward (a : List ℕ) (t : ℕ)
    (h : DeadlockExposurePacketSwitchingFeasible (net a t)) :
    ∃ s : List ℕ, s.Sublist a ∧ s.sum = t := by
  obtain ⟨P, pos, _, windows, starts, finish, stuck⟩ := h
  let i := net a t
  let l := (List.range a.length).filter fun j =>
    decide (buffers i (j + 2) ≤ occupancy i P (j + 2))
  have sub : l.Sublist (List.range a.length) := List.filter_sublist
  have hn := sub.nodup List.nodup_range
  have mem (j : ℕ) : j ∈ l ↔ j < a.length ∧
      buffers i (j + 2) ≤ occupancy i P (j + 2) := by simp [l]
  have shape (z : Packet) (hz : z ∈ P) :
      (∃ j ∈ l, location i z = 0 ∧ source i z.1 = 0 ∧ dest i z.1 = j + 2) ∨
      (location i z ≠ 0 ∧ source i z.1 = 1 ∧ dest i z.1 = 0) := by
    obtain ⟨ρ, k⟩ := z
    obtain ⟨hr, hk⟩ := pos _ hz
    have he := finish _ hz
    have hs := stuck _ hz
    change ρ < i.2.2.2.1.length at hr
    change k < (route i ρ).length at hk
    change k + 1 ≠ (route i ρ).length at he
    change buffers i ((route i ρ).getD (k + 1) 0) ≤
      occupancy i P ((route i ρ).getD (k + 1) 0) at hs
    rcases splitRoute a t ρ hr with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · change k < 1 at hk
      change k + 1 ≠ 1 at he
      omega
    · change k < 2 at hk
      change k + 1 ≠ 2 at he
      obtain rfl : k = 0 := by omega
      exact .inr ⟨by simp [i, location, route, net], rfl, rfl⟩
    · have e : route i (j + 2) = _ := routeA a t j hj
      rw [e, List.length_cons, List.length_cons, List.length_nil] at hk he
      obtain rfl : k = 0 := by omega
      rw [e] at hs
      exact .inl ⟨j, (mem j).mpr ⟨hj, hs⟩, by simp [location, source, dest, e]⟩
    · have e : route i (a.length + j + 2) = _ := routeB a t j hj
      simp only [e, List.length_cons, List.length_nil] at hk he
      right
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
        simp [location, source, dest, e]
  have none : inTransit i P 0 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    have hz := countLe P (fun z => decide (source i z.1 = 0 ∧ dest i z.1 = 0))
      (fun _ => false) (by
        intro z hz hp
        obtain ⟨h1, h2⟩ := of_decide_eq_true hp
        exfalso
        rcases shape z hz with ⟨j, _, _, _, hd⟩ | ⟨_, hs, _⟩ <;> omega)
    simpa [inTransit] using hz
  have full : t ≤ occupancy i P 0 := by
    have h0 := starts 0 (by rw [routesLen]; omega)
    change 1 ≤ inTransit i P 0 0 ∨ t ≤ occupancy i P 0 at h0
    omega
  have lower : (l.map fun j => inTransit i P 0 (j + 2)).sum = occupancy i P 0 := by
    apply countSum l P (fun j z => decide (source i z.1 = 0 ∧ dest i z.1 = j + 2))
      (fun z => decide (location i z = 0))
    intro z hz
    rcases shape z hz with ⟨j, hj, hv, hs, hd⟩ | ⟨hv, hs, _⟩
    · simpa [hv, hs, hd, eq_comm, hj] using single l hn j (fun _ => 1)
    · simp [hv, hs]
  have upper : (l.map fun j => occupancy i P (j + 2)).sum ≤ inTransit i P 1 0 := by
    let q (z : Packet) := decide (∃ j ∈ l, location i z = j + 2)
    refine le_trans (countSum l P (fun j z => decide (location i z = j + 2)) q ?_).le
      (countLe P q (fun z => decide (source i z.1 = 1 ∧ dest i z.1 = 0)) ?_)
    · intro z _
      unfold q
      generalize location i z = v
      match v with
      | 0 => simp
      | 1 => simp
      | j + 2 => simpa [eq_comm] using single l hn j (fun _ => 1)
    · intro z hz
      rcases shape z hz with ⟨j, _, hv, _, _⟩ | ⟨_, hs, hd⟩
      · simp [q, hv]
      · simp [hs, hd]
  have hsub := sub.map (wt a)
  rw [weights] at hsub
  refine ⟨l.map (wt a), hsub, ?_⟩
  apply Nat.le_antisymm
  · refine le_trans (sumLe l _ _ ?_) (upper.trans ?_)
    · intro j hj
      obtain ⟨hj, hb⟩ := (mem j).mp hj
      rw [buf a t j hj] at hb
      exact le_trans (by unfold cap; split <;> omega) hb
    · exact windows 1 (by rw [routesLen]; omega)
  · rw [← lower] at full
    refine full.trans (sumLe l _ _ ?_)
    intro j hj
    have hj' := ((mem j).mp hj).1
    have hw := windows (j + 2) (by rw [routesLen]; omega)
    simpa [source, dest, routeA a t j hj', win a t j hj'] using hw

private theorem emptyFeasible :
    WellFormed emptyNet ∧ DeadlockExposurePacketSwitchingFeasible emptyNet := by
  refine ⟨?_, [], ?_⟩
  · simp [WellFormed, emptyNet]
  · simp [IsDeadlockState, emptyNet]

private theorem correct (a : List ℕ) (t : ℕ) :
    subsetSumDec (encodeSS a t) = deadlockExposurePacketSwitchingDec (output a t) := by
  rw [Bool.eq_iff_iff, subsetSumDec_encodeSS_eq_true, deadlockExposurePacketSwitchingDec]
  unfold output
  split_ifs with ht
  · subst ht
    simp only [bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨fun _ => emptyFeasible, fun _ => ⟨[], List.nil_sublist _, rfl⟩⟩
  · simp only [bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨fun h => ⟨wf a t (Nat.pos_of_ne_zero ht), forward a t h⟩,
      fun h => backward a t h.2⟩

private theorem reduceSS_range (x : Bits) : ∃ as t, reduceSS x = encodeSS as t := by
  unfold reduceSS
  split
  · split
    · exact ⟨_, _, rfl⟩
    · exact ⟨[], 1, rfl⟩
  · exact ⟨[], 1, rfl⟩

end Helpers

/-- **SAT reduces to DEADLOCK EXPOSURE IN PACKET SWITCHING NETWORKS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1984), NP-completeness column; Toueg and Steiglitz
(1981). -/
public theorem satDec_polyManyOneRed_deadlockExposurePacketSwitching :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec deadlockExposurePacketSwitchingDec
    := by
  obtain ⟨g, hg, hgc⟩ := Cslib.Complexity.Karp.vertexCoverDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨f, hf, hfe⟩ := polyOutput
  refine ⟨f ∘ Cslib.Complexity.Karp.reduceSS ∘ g,
    (hg.comp Cslib.Complexity.Karp.isPolyTime_reduceSS).comp hf, fun x => ?_⟩
  rw [hgc, Cslib.Complexity.Karp.vertexCoverDec_eq_subsetSumDec_reduceSS]
  obtain ⟨as, t, h⟩ := reduceSS_range (g x)
  rw [Function.comp_apply, Function.comp_apply, h, hfe (as, t)]
  exact correct as t

end MetaMathlibExt.Complexity.NPComplete.DeadlockExposurePacketSwitching
