/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetBipartiteDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to connected domination on bipartite graphs

`satDec_polyManyOneRed_connectedDominatingSetBipartite`: SAT reduces in polynomial time to
CONNECTED DOMINATING SET on bipartite graphs.

The reduction composes the SAT to 3-COLOR reduction `Cslib.Complexity.Karp.reduceCol` with a
graph construction. For a loop-free graph on `n` vertices, the new graph has a root joined to a
hub; three choice vertices per vertex (one per color), each joined to the hub and to a gate of
that vertex; and, for every listed edge `(u, v)` and color `b`, a test vertex joined to the
choices of `u` and of `v` with colors other than `b`. The bound is `n + 1`. Every edge joins a
vertex below the hub to one at or above it, so the graph is bipartite.

The hub together with the choices of a proper 3-coloring is a connected dominating set. Conversely,
a connected dominating set with at most `n + 1` vertices contains the root or the hub and exactly
one vertex next to each gate, connectivity makes that vertex a choice, and since every test is
dominated the chosen colors form a proper coloring.

The construction is computed from the unary graph encoding with finite-state scans, a
unary-to-binary converter and a padded iteration that emits one block of output per list item.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetBipartite

open MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet
  (ConnectedDominatingSetInstance Graph ConnectedDominatingSetFeasible)

section Helpers

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open ComplexityTheory BitstringEncoding

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def pack (x y : Bits) := delimit x ++ y

@[simp] private theorem fst_pack (x y : Bits) : firstFrame (pack x y) = x :=
  firstFrame_delimit _ _

@[simp] private theorem snd_pack (x y : Bits) : afterFrame (pack x y) = y :=
  afterFrame_delimit _ _

@[simp] private theorem len_pack (x y : Bits) :
    (pack x y).length = 2 * x.length + 1 + y.length := by simp [pack]

private def shrink (s : Bits) :=
  if (firstFrame s).isEmpty then s else pack (firstFrame s).tail (afterFrame s).tail

private theorem shrink_iter (x y : Bits) (k : ℕ) (hk : x.length ≤ k) :
    afterFrame (shrink^[k] (pack x y)) = y.drop x.length := by
  induction k generalizing x y with
  | zero => simp_all
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases x with
    | nil => simpa [show shrink (pack [] y) = pack [] y by simp [shrink]] using ih [] y (by simp)
    | cons b x =>
      simp only [List.length_cons] at hk
      rw [show shrink (pack (b :: x) y) = pack x y.tail by simp [shrink], List.length_cons]
      rw [ih x y.tail (by omega)]
      cases y <;> simp

private theorem polyDrop {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (g x).drop (f x).length) := by
  have hs : IsPolyTime shrink := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := IsPolyTime.iterate hs 3 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    unfold shrink
    split
    · omega
    · rw [len_pack, List.length_tail, List.length_tail]
      omega
  convert ((polyPack hf hg).comp hi).comp polyAfterFrame using 2 with x
  exact (shrink_iter _ _ _ (by
    simp only [length_bitEncode_bits, List.length_append, length_delimit]; omega)).symm

-- Each iteration pays for its output by dropping the same number of padding bits.
private def state (c xs i p a : Bits) := pack c (pack xs (pack i (pack p a)))

private def advance (f : Bits → Bits) (s : Bits) :=
  let c := firstFrame s
  let xs := firstFrame (afterFrame s)
  let i := firstFrame (afterFrame (afterFrame s))
  let r := afterFrame (afterFrame (afterFrame s))
  let v := f (pack c (pack i (firstFrame xs)))
  if xs.isEmpty then s else
    state c (afterFrame xs) (false :: i) ((firstFrame r).drop v.length) (afterFrame r ++ v)

private def bounded (f : Bits → Bits) (s : Bits) :=
  if decide ((advance f s).length ≤ (s ++ [false, false]).length) then advance f s else s

private theorem polyBounded {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (bounded f) := by
  have a := polyAfterFrame
  have b := polyFirstFrame
  have xs := a.comp b
  have i := (a.comp a).comp b
  have r := (a.comp a).comp a
  have v := (polyPack b (polyPack i (xs.comp b))).comp hf
  have ha : IsPolyTime (advance f) :=
    polyIte (xs.comp polyIsEmpty) polyId (polyPack b (polyPack (xs.comp a)
      (polyPack (polyAppend (polyConst [false]) i)
        (polyPack (polyDrop v (r.comp b)) (polyAppend (r.comp a) v)))))
  exact polyIte ((polyPair (polyAppend polyId (polyConst [false, false])) ha).comp
    polyLengthLe) ha polyId

private def frames (xs : List Bits) := xs.flatMap delimit

private def unary (n : ℕ) := List.replicate n false

private def emit (f : Bits → Bits) (c : Bits) (xs : List Bits) (i : ℕ) :=
  (xs.zipIdx i).flatMap fun z => f (pack c (pack (unary z.2) z.1))

private theorem run (f : Bits → Bits) (c : Bits) (k : ℕ) (xs : List Bits) (i : ℕ)
    (p a : Bits) (hk : xs.length ≤ k) (hp : (emit f c xs i).length ≤ p.length) :
    afterFrame (afterFrame (afterFrame (afterFrame
      ((bounded f)^[k] (state c (frames xs) (unary i) p a))))) = a ++ emit f c xs i := by
  induction k generalizing xs i p a with
  | zero =>
    have : xs = [] := by simpa using hk
    simp [this, state, frames, emit]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      have he : bounded f (state c (frames []) (unary i) p a) =
          state c (frames []) (unary i) p a := by simp [bounded, advance, state, frames]
      rw [he]
      exact ih [] i p a (by simp) hp
    | cons x xs =>
      let v := f (pack c (pack (unary i) x))
      have ho : emit f c (x :: xs) i = v ++ emit f c xs (i + 1) := by
        simp [emit, v, List.zipIdx_cons]
      rw [ho, List.length_append] at hp
      have hx : frames (x :: xs) = pack x (frames xs) := rfl
      have hn : (pack x (frames xs)).isEmpty = false := by
        cases x <;> rfl
      have ha : advance f (state c (frames (x :: xs)) (unary i) p a) =
          state c (frames xs) (unary (i + 1)) (p.drop v.length) (a ++ v) := by
        simp [advance, state, hx, hn, v, unary, List.replicate_succ]
      have hl : (advance f (state c (frames (x :: xs)) (unary i) p a)).length ≤
          (state c (frames (x :: xs)) (unary i) p a ++ [false, false]).length := by
        rw [ha, hx]
        simp only [state, len_pack, List.length_drop, List.length_append, unary,
          List.length_replicate, List.length_cons, List.length_nil]
        omega
      rw [bounded, ite_eq_left (decide_eq_true hl), ha, ih xs (i + 1) _ _ (by simpa using hk)
        (by rw [List.length_drop]; omega), ho, List.append_assoc]

private theorem frame_bound (xs : List Bits) : xs.length ≤ (frames xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change xs.length + 1 ≤ (pack x (frames xs)).length
    rw [len_pack]
    omega

private theorem emit_bound {f : Bits → Bits} (q : Polynomial ℕ)
    (hq : ∀ x, (f x).length ≤ q.eval x.length) (c : Bits) (xs : List Bits) (i N : ℕ)
    (h : (pack c (frames xs)).length + i ≤ N) :
    (emit f c xs i).length ≤ xs.length * q.eval (3 * N + 1) := by
  induction xs generalizing i with
  | nil => simp [emit]
  | cons x xs ih =>
    change (pack c (pack x (frames xs))).length + i ≤ N at h
    simp only [len_pack] at h
    have h₁ := ih (i + 1) (by rw [len_pack]; omega)
    have h₂ := (hq (pack c (pack (unary i) x))).trans
      (TM2Composition.eval_mono q (b := 3 * N + 1) (by
        simp only [len_pack, unary, List.length_replicate]; omega))
    rw [show emit f c (x :: xs) i =
      f (pack c (pack (unary i) x)) ++ emit f c xs (i + 1) by
        simp [emit, List.zipIdx_cons], List.length_append, List.length_cons, Nat.succ_mul]
    omega

private theorem polyEmit {f : Bits → Bits} (hf : IsPolyTime f) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ c xs, g (pack c (frames xs)) = emit f c xs 0 := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let p : Polynomial ℕ := Polynomial.X * q.comp (3 * Polynomial.X + 1)
  have hi := IsPolyTime.iterate (polyBounded hf) 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold bounded
    split
    · rename_i h
      simp at h
      omega
    · omega
  have init := polyPack polyFirstFrame (polyPack polyAfterFrame
    (polyPack (polyConst []) (polyPack (polySize p) (polyConst []))))
  have a := polyAfterFrame
  refine ⟨_, ((((init.comp hi).comp a).comp a).comp a).comp a, ?_⟩
  intro c xs
  simp only [Function.comp_apply, fst_pack, snd_pack]
  let pad := unary (p.eval (pack c (frames xs)).length)
  have hs := frame_bound xs
  have hp : (emit f c xs 0).length ≤ pad.length := by
    simp only [pad, unary, List.length_replicate, p, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_one]
    exact (emit_bound q hq c xs 0 _ (by simp)).trans
      (Nat.mul_le_mul_right _ (by rw [len_pack]; omega))
  exact (run f c _ xs 0 pad [] (by
    simp only [length_bitEncode_bits, List.length_append, length_delimit]; omega) hp).trans
      (List.nil_append _)

private def Realizes {α : Type} (x y : α → Bits) :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ a, f (x a) = y a

variable {α β : Type} {x y z : α → List Bool}

private theorem Realizes.self (x : α → Bits) : Realizes x x := ⟨_, polyId, fun _ => rfl⟩

private theorem Realizes.const (x : α → Bits) (b : Bits) : Realizes x (fun _ => b) :=
  ⟨_, polyConst b, fun _ => rfl⟩

private theorem Realizes.thenMap (h : Realizes x y) {f : Bits → Bits} (hf : IsPolyTime f)
    (he : ∀ a, f (y a) = z a) : Realizes x z := by
  obtain ⟨g, hg, eg⟩ := h
  exact ⟨_, hg.comp hf, fun a => by rw [Function.comp_apply, eg, he]⟩

private theorem Realizes.append (hy : Realizes x y) (hz : Realizes x z) :
    Realizes x (fun a => y a ++ z a) := by
  obtain ⟨f, hf, ef⟩ := hy
  obtain ⟨g, hg, eg⟩ := hz
  exact ⟨_, polyAppend hf hg, fun a => by rw [ef, eg]⟩

private theorem Realizes.frame (hy : Realizes x y) : Realizes x (fun a => delimit (y a)) :=
  hy.thenMap polyDelimit fun _ => rfl

private theorem Realizes.left (h : Realizes x (fun a => pack (y a) (z a))) : Realizes x y :=
  h.thenMap polyFirstFrame fun _ => fst_pack _ _

private theorem Realizes.right (h : Realizes x (fun a => pack (y a) (z a))) : Realizes x z :=
  h.thenMap polyAfterFrame fun _ => snd_pack _ _

private def row (c : α → Bits) (e : β → Bits) (a : α × ℕ × β) :=
  pack (c a.1) (pack (unary a.2.1) (e a.2.2))

private theorem rows {c : α → Bits} {e : β → Bits} {xs : α → List β}
    {out : α × ℕ × β → Bits} (hc : Realizes x c)
    (hl : Realizes x (fun a => frames ((xs a).map e))) (ho : Realizes (row c e) out) :
    Realizes x (fun a => (xs a).zipIdx.flatMap fun z => out (a, z.2, z.1)) := by
  obtain ⟨f, hf, ef⟩ := ho
  obtain ⟨g, hg, eg⟩ := polyEmit hf
  apply (hc.frame.append hl).thenMap hg
  intro a
  rw [show delimit (c a) ++ frames ((xs a).map e) = pack _ _ from rfl, eg]
  suffices ∀ (l : List β) (i : ℕ), emit f (c a) (l.map e) i =
      (l.zipIdx i).flatMap fun z => out (a, z.2, z.1) from this _ _
  intro l
  induction l with
  | nil => simp [emit]
  | cons b l ih =>
    intro i
    unfold emit at *
    simp only [List.map_cons, List.zipIdx_cons, List.flatMap_cons, ih]
    rw [show f (pack (c a) (pack (unary i) (e b))) = _ from ef (a, i, b)]

open Cslib.Complexity Turing Function TM2Program in
private theorem polyLength :
    IsPolyTime (fun x : Bits => delimit (Computability.encodeNat x.length)) := by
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
private theorem Realizes.congr {x y z : α → Bits} (h : Realizes x y) (e : ∀ a, y a = z a) :
    Realizes x z := h.thenMap polyId e

private theorem Realizes.flatMapList {γ : Type} {x : α → Bits} (l : List γ) {F : γ → α → Bits}
    (h : ∀ g ∈ l, Realizes x (F g)) : Realizes x (fun a => l.flatMap fun g => F g a) := by
  induction l with
  | nil => exact (Realizes.const x []).congr fun _ => rfl
  | cons g l ih =>
    exact ((h g (by simp)).append (ih fun g hg => h g (List.mem_cons_of_mem _ hg))).congr
      fun _ => rfl

private theorem Realizes.num {x y : α → Bits} {L : α → ℕ} (h : Realizes x y)
    (hl : ∀ a, (y a).length = L a) : Realizes x (fun a => bitEncode (L a)) :=
  h.thenMap (polyLength.comp polyFirstFrame) fun a => by
    have := fst_pack (Computability.encodeNat (L a)) []
    simp only [pack, List.append_nil] at this
    simpa [hl] using this

private theorem Realizes.edge {x : α → Bits} {p t : α → ℕ}
    (hp : Realizes x (fun a => bitEncode (p a))) (ht : Realizes x (fun a => bitEncode (t a))) :
    Realizes x (fun a => delimit (bitEncode (p a, t a))) :=
  (hp.frame.append ht).frame

private theorem row_c (c : α → Bits) (e : β → Bits) : Realizes (row c e) (fun r => c r.1) :=
  ⟨firstFrame, polyFirstFrame, fun _ => fst_pack _ _⟩

private theorem row_i (c : α → Bits) (e : β → Bits) :
    Realizes (row c e) (fun r => unary r.2.1) :=
  ⟨_, polyAfterFrame.comp polyFirstFrame, fun _ => by simp [row]⟩

private theorem row_e (c : α → Bits) (e : β → Bits) : Realizes (row c e) (fun r => e r.2.2) :=
  ⟨_, polyAfterFrame.comp polyAfterFrame, fun _ => by simp [row]⟩

/-! Finite-state scans reading the unary graph encoding. -/

private def firstStep (q b : Bool) : Bool × Bits :=
  if q then (true, []) else if b then (false, [false]) else (true, [])

private def firstU : Bits → Bits := scan firstStep (fun _ => []) false

private theorem polyFirstU : IsPolyTime firstU := polyScan _ _ _

private theorem scan_first_true (r : Bits) : scan firstStep (fun _ => []) true r = [] := by
  induction r with
  | nil => rfl
  | cons b r ih => simpa [scan, firstStep] using ih

private theorem firstU_spec (u : ℕ) (r : Bits) :
    firstU (List.replicate u true ++ false :: r) = unary u := by
  induction u with
  | zero => simp [firstU, scan, firstStep, scan_first_true, unary]
  | succ u ih =>
    simp only [firstU, unary] at ih ⊢
    simp [List.replicate_succ, scan, firstStep, ih]

private def dropStep (q b : Bool) : Bool × Bits :=
  if q then (true, [b]) else if b then (false, []) else (true, [])

private def dropFirst : Bits → Bits := scan dropStep (fun _ => []) false

private theorem polyDropFirst : IsPolyTime dropFirst := polyScan _ _ _

private theorem scan_drop_true (r : Bits) : scan dropStep (fun _ => []) true r = r := by
  induction r with
  | nil => rfl
  | cons b r ih => simpa [scan, dropStep] using ih

private theorem dropFirst_spec (u : ℕ) (r : Bits) :
    dropFirst (List.replicate u true ++ false :: r) = r := by
  induction u with
  | zero => simp [dropFirst, scan, dropStep, scan_drop_true]
  | succ u ih =>
    simp only [dropFirst] at ih ⊢
    simp [List.replicate_succ, scan, dropStep, ih]

private def edgeStep (q b : Bool) : Bool × Bits :=
  if b then (q, [true, true])
  else if q then (false, [true, false, false]) else (true, [true, false])

private def edgeScan : Bits → Bits := scan edgeStep (fun _ => []) false

private theorem scan_edge_ones (q : Bool) (k : ℕ) (r : Bits) :
    scan edgeStep (fun _ => []) q (List.replicate k true ++ r) =
      List.replicate (2 * k) true ++ scan edgeStep (fun _ => []) q r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp [List.replicate_succ, scan, edgeStep, ih]

private theorem delimit_ones (k : ℕ) (l : Bits) :
    delimit (List.replicate k true ++ l) = List.replicate (2 * k) true ++ delimit l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp [List.replicate_succ, delimit, ih]

/-- The unary encoding of one edge inside `encodeE`. -/
private def enc (e : ℕ × ℕ) : Bits :=
  List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])

private theorem edgeScan_enc (e : ℕ × ℕ) (r : Bits) :
    scan edgeStep (fun _ => []) false (enc e ++ r) =
      delimit (enc e) ++ scan edgeStep (fun _ => []) false r := by
  simp [enc, scan_edge_ones, delimit_ones, scan, edgeStep, delimit]

private theorem edgeScan_spec (es : List (ℕ × ℕ)) :
    edgeScan (es.flatMap enc) = frames (es.map enc) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [edgeScan] at ih ⊢
    rw [List.flatMap_cons, edgeScan_enc, ih]
    rfl

private theorem enc_first (e : ℕ × ℕ) : firstU (enc e) = unary e.1 := firstU_spec _ _

private theorem enc_second (e : ℕ × ℕ) : firstU (dropFirst (enc e)) = unary e.2 := by
  rw [enc, dropFirst_spec]
  simpa using firstU_spec e.2 []

/-! The construction. -/

private abbrev Edge := ℕ × ℕ
private abbrev Input := ℕ × List Edge
private abbrev Color := Fin 3

private def good (a : Input) :=
  ∀ e ∈ a.2, e.1 < a.1 ∧ e.2 < a.1 ∧ e.1 ≠ e.2

private def pick (i : ℕ) (b : Color) := 1 + 3 * i + b.val
private def hub (n : ℕ) := 1 + 3 * n
private def gate (n i : ℕ) := 2 + 3 * n + i
private def test (n j : ℕ) (b : Color) := 2 + 4 * n + 3 * j + b.val
private def sizeG (a : Input) := 2 + 4 * a.1 + 3 * a.2.length

private def colors : List Color := [0, 1, 2]

private theorem all_colors (b : Color) : b ∈ colors := by fin_cases b <;> decide

private def group (n i : ℕ) : List Edge :=
  colors.flatMap fun b => [(pick i b, hub n), (pick i b, gate n i)]

private def arm (n j i : ℕ) (b : Color) : List Edge :=
  (colors.erase b).map fun d => (pick i d, test n j b)

private def constraint (n j : ℕ) (e : Edge) : List Edge :=
  colors.flatMap fun b => arm n j e.1 b ++ arm n j e.2 b

private def edges (a : Input) :=
  (0, hub a.1) :: ((List.range a.1).flatMap (group a.1) ++
    a.2.zipIdx.flatMap fun z => constraint a.1 z.2 z.1)

private def instanceG (a : Input) : ConnectedDominatingSetInstance :=
  (sizeG a, edges a, a.1 + 1)

private theorem mem_group {n i u v : ℕ} :
    (u, v) ∈ group n i ↔ ∃ b, u = pick i b ∧ (v = hub n ∨ v = gate n i) := by
  simp [group, all_colors, ← and_or_left]

private theorem mem_arm {n j i u v : ℕ} {b : Color} :
    (u, v) ∈ arm n j i b ↔ ∃ d, d ≠ b ∧ pick i d = u ∧ test n j b = v := by
  have h : colors.Nodup := by decide
  simp [arm, h.mem_erase_iff, all_colors]

private theorem mem_constraint {n j u v : ℕ} {e : Edge} :
    (u, v) ∈ constraint n j e ↔
      ∃ b d, d ≠ b ∧ (pick e.1 d = u ∨ pick e.2 d = u) ∧ test n j b = v := by
  simp only [constraint, List.mem_flatMap, all_colors, true_and, List.mem_append, mem_arm]
  constructor
  · rintro ⟨b, ⟨d, hd, hu, hv⟩ | ⟨d, hd, hu, hv⟩⟩
    · exact ⟨b, d, hd, Or.inl hu, hv⟩
    · exact ⟨b, d, hd, Or.inr hu, hv⟩
  · rintro ⟨b, d, hd, hu | hu, hv⟩
    · exact ⟨b, Or.inl ⟨d, hd, hu, hv⟩⟩
    · exact ⟨b, Or.inr ⟨d, hd, hu, hv⟩⟩

private theorem mem_edges {a : Input} {u v : ℕ} :
    (u, v) ∈ edges a ↔
      (u = 0 ∧ v = hub a.1) ∨
      (∃ i < a.1, ∃ b, u = pick i b ∧ (v = hub a.1 ∨ v = gate a.1 i)) ∨
      ∃ j : Fin a.2.length, ∃ b d, d ≠ b ∧
        (pick (a.2[j.1]).1 d = u ∨ pick (a.2[j.1]).2 d = u) ∧ test a.1 j b = v := by
  simp only [edges, List.mem_cons, Prod.mk.injEq, List.mem_append, List.mem_flatMap,
    List.mem_range, mem_group, mem_constraint]
  refine or_congr_right (or_congr_right ?_)
  constructor
  · rintro ⟨⟨e, j⟩, hj, h⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hj
    obtain ⟨hj, he⟩ := hj
    dsimp only at hj he h
    subst he
    exact ⟨⟨j, hj⟩, h⟩
  · rintro ⟨j, h⟩
    exact ⟨(a.2[j.1], j.val), List.mem_zipIdx_iff_getElem?.2 (by simp), h⟩

private theorem bounds {a : Input} (ha : good a) {u v : ℕ} (h : (u, v) ∈ edges a) :
    u < hub a.1 ∧ hub a.1 ≤ v ∧ v < sizeG a := by
  rcases mem_edges.mp h with ⟨rfl, rfl⟩ | ⟨i, hi, b, rfl, h⟩ | ⟨j, b, d, _, h, rfl⟩
  · unfold hub sizeG
    omega
  · have := b.isLt
    unfold pick hub gate sizeG at *
    omega
  · have := ha _ (List.getElem_mem j.isLt)
    have := j.isLt
    have := b.isLt
    have := d.isLt
    unfold pick test hub sizeG at *
    omega

private theorem unique_pick {i k : ℕ} {b d : Color} (h : pick i b = pick k d) :
    i = k ∧ b = d := by
  have := b.isLt
  have := d.isLt
  unfold pick at h
  exact ⟨by omega, Fin.ext (by omega)⟩

private theorem unique_test {n j k : ℕ} {b d : Color} (h : test n j b = test n k d) :
    j = k ∧ b = d := by
  have := b.isLt
  have := d.isLt
  unfold test at h
  exact ⟨by omega, Fin.ext (by omega)⟩

private theorem nodup_constraint {n j : ℕ} {e : Edge} (he : e.1 ≠ e.2) :
    (constraint n j e).Nodup := by
  have hn : colors.Nodup := by decide
  have har (i : ℕ) (b : Color) : (arm n j i b).Nodup :=
    (hn.erase b).map (fun _ _ h => (unique_pick (Prod.mk.inj h).1).2)
  rw [constraint, List.nodup_flatMap]
  constructor
  · intro b _
    refine List.nodup_append.mpr ⟨har _ _, har _ _, ?_⟩
    rintro ⟨u, v⟩ h₁ ⟨u', v'⟩ h₂ heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨_, _, h, _⟩ := mem_arm.mp h₁
    obtain ⟨_, _, h', _⟩ := mem_arm.mp h₂
    exact he (unique_pick (h.trans h'.symm)).1
  · apply hn.imp
    intro b d h
    apply List.disjoint_left.mpr
    rintro ⟨u, v⟩ h₁ h₂
    simp only [List.mem_append, mem_arm] at h₁ h₂
    rcases h₁ with ⟨_, _, _, hv⟩ | ⟨_, _, _, hv⟩ <;>
      rcases h₂ with ⟨_, _, _, hw⟩ | ⟨_, _, _, hw⟩ <;>
      exact h (unique_test (hv.trans hw.symm)).2

private theorem nodup_group (n i : ℕ) : (group n i).Nodup := by
  rw [group, List.nodup_flatMap]
  constructor
  · intro b _
    simp [hub, gate]
    omega
  · apply (show colors.Nodup by decide).imp
    intro b d h
    apply List.disjoint_left.mpr
    rintro ⟨u, v⟩ h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h₁ h₂
    exact h (unique_pick ((h₁.elim And.left And.left).symm.trans
      (h₂.elim And.left And.left))).2

private theorem nodup_edges {a : Input} (ha : good a) : (edges a).Nodup := by
  rw [edges, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨b, hb, _⟩ := mem_group.mp h
      unfold pick at hb
      omega
    · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨_, d, _, hu, _⟩ := mem_constraint.mp h
      unfold pick at hu
      omega
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => nodup_group _ i, ?_⟩
    apply List.nodup_range.imp
    intro i k h
    apply List.disjoint_left.mpr
    rintro ⟨u, v⟩ h₁ h₂
    obtain ⟨_, rfl, _⟩ := mem_group.mp h₁
    obtain ⟨_, he, _⟩ := mem_group.mp h₂
    exact h (unique_pick he).1
  · rw [List.nodup_flatMap]
    constructor
    · rintro ⟨e, j⟩ hj
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hj
      obtain ⟨hj, he⟩ := hj
      dsimp only at hj he ⊢
      subst he
      exact nodup_constraint (ha _ (List.getElem_mem hj)).2.2
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      apply List.disjoint_left.mpr
      rintro ⟨u, v⟩ h₁ h₂
      obtain ⟨_, _, _, _, hv⟩ := mem_constraint.mp h₁
      obtain ⟨_, _, _, _, hw⟩ := mem_constraint.mp h₂
      have := (unique_test (hv.trans hw.symm)).1
      simp at this
      omega
  · rintro ⟨u, v⟩ h₁ ⟨u', v'⟩ h₂ heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h₁
    obtain ⟨b, _, hv⟩ := mem_group.mp h
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h₂
    obtain ⟨_, _, _, _, hw⟩ := mem_constraint.mp h
    rw [List.mem_range] at hi
    have := b.isLt
    unfold hub gate test at *
    omega

private theorem adj {a : Input} {u v : Fin (instanceG a).1} :
    (Graph (instanceG a)).Adj u v ↔ u ≠ v ∧
      ((u.val, v.val) ∈ edges a ∨ (v.val, u.val) ∈ edges a) := by
  simp [Graph, edgeGraph, SimpleGraph.fromRel, instanceG]

private theorem well {a : Input} (ha : good a) : WellFormed (instanceG a) := by
  refine ⟨⟨nodup_edges ha, ?_⟩, ?_, Nat.succ_pos _, ?_⟩
  · rintro ⟨u, v⟩ h
    change u < sizeG a ∧ v < sizeG a ∧ u ≠ v ∧ (v, u) ∉ edges a
    have := bounds ha h
    exact ⟨by omega, by omega, by omega, fun h' => by have := bounds ha h'; omega⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val < hub a.1 then 0 else 1) ?_⟩
    intro u v h
    rcases (adj.mp h).2 with h | h
    · obtain ⟨hu, hv, _⟩ := bounds ha h
      simp [hu, Nat.not_lt.mpr hv]
    · obtain ⟨hv, hu, _⟩ := bounds ha h
      simp [hv, Nat.not_lt.mpr hu]
  · change a.1 + 1 ≤ sizeG a
    unfold sizeG
    omega

/-! Correctness of the construction. -/

private theorem walk_adj {W : Type} {G : SimpleGraph W} :
    ∀ {u v : W}, G.Walk u v → u ≠ v → ∃ w, G.Adj u w
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons h _, _ => ⟨_, h⟩

/-- The gadget a vertex belongs to: `i + 1` for the choices and the gate of vertex `i`, and `0`
for the root, the hub and the tests. -/
private def cls (n v : ℕ) : ℕ :=
  if v = 0 then 0 else if v < 1 + 3 * n then (v - 1) / 3 + 1 else if v < 2 + 3 * n then 0
  else if v < 2 + 4 * n then v - (1 + 3 * n) else 0

private theorem cls_pick {n i : ℕ} (hi : i < n) (b : Color) : cls n (pick i b) = i + 1 := by
  have := b.isLt
  unfold cls pick
  split_ifs <;> omega

private theorem cls_gate {n i : ℕ} (hi : i < n) : cls n (gate n i) = i + 1 := by
  unfold cls gate
  split_ifs <;> omega

private theorem cls_test (n j : ℕ) (b : Color) : cls n (test n j b) = 0 := by
  unfold cls test
  split_ifs <;> omega

private theorem cls_hub (n : ℕ) : cls n (hub n) = 0 := by
  unfold cls hub
  split_ifs <;> omega

private theorem nb_zero {a : Input} (ha : good a) {w v : Fin (instanceG a).1} (hv : v.val = 0)
    (h : (Graph (instanceG a)).Adj w v) : w.val = hub a.1 := by
  rcases (adj.mp h).2 with h | h
  · have := bounds ha h
    unfold hub at this
    omega
  · rw [hv] at h
    rcases mem_edges.mp h with ⟨_, h⟩ | ⟨i, _, b, h, _⟩ | ⟨j, b, d, _, h, _⟩
    · exact h
    · unfold pick at h
      omega
    · unfold pick at h
      omega

private theorem nb_gate {a : Input} (ha : good a) {w v : Fin (instanceG a).1} {i : ℕ}
    (hi : i < a.1) (hv : v.val = gate a.1 i) (h : (Graph (instanceG a)).Adj w v) :
    ∃ b, w.val = pick i b := by
  rcases (adj.mp h).2 with h | h
  · rw [hv] at h
    rcases mem_edges.mp h with ⟨_, h⟩ | ⟨k, _, b, hw, h' | h'⟩ | ⟨j, b, d, _, _, h⟩
    · unfold gate hub at h
      omega
    · unfold gate hub at h'
      omega
    · obtain rfl : k = i := by unfold gate at h'; omega
      exact ⟨b, hw⟩
    · have := b.isLt
      unfold gate test at h
      omega
  · have := bounds ha h
    rw [hv] at this
    unfold gate hub at this
    omega

private theorem nb_test {a : Input} (ha : good a) {w v : Fin (instanceG a).1}
    (j : ℕ) (hj : j < a.2.length) (b : Color) (hv : v.val = test a.1 j b)
    (h : (Graph (instanceG a)).Adj w v) :
    ∃ d, d ≠ b ∧ (w.val = pick (a.2[j]).1 d ∨ w.val = pick (a.2[j]).2 d) := by
  rcases (adj.mp h).2 with h | h
  · rw [hv] at h
    rcases mem_edges.mp h with ⟨_, h⟩ | ⟨k, hk, c, _, h' | h'⟩ | ⟨k, c, d, hd, hw, h⟩
    · have := b.isLt
      unfold test hub at h
      omega
    · have := b.isLt
      unfold test hub at h'
      omega
    · have := b.isLt
      unfold test gate at h'
      omega
    · obtain ⟨hjk, rfl⟩ := unique_test h
      obtain ⟨k, hk⟩ := k
      dsimp only at hjk hw
      subst hjk
      exact ⟨d, hd, hw.imp Eq.symm Eq.symm⟩
  · have hb := bounds ha h
    rw [hv] at hb
    have := b.isLt
    unfold test hub at hb
    omega

private theorem forward {a : Input} (ha : good a) (hc : (edgeGraph a.1 a.2).Colorable 3) :
    ConnectedDominatingSetFeasible (instanceG a) := by
  obtain ⟨C⟩ := hc
  have hsz : ∀ {i}, i < a.1 → ∀ b : Color, pick i b < sizeG a := fun hi b => by
    have := b.isLt
    unfold pick sizeG
    omega
  have hhub : hub a.1 < sizeG a := by unfold hub sizeG; omega
  let H : Fin (instanceG a).1 := ⟨hub a.1, hhub⟩
  let P : Fin a.1 → Fin (instanceG a).1 := fun i => ⟨pick i (C i), hsz i.isLt _⟩
  have hPH (i : Fin a.1) : (Graph (instanceG a)).Adj (P i) H := by
    refine adj.mpr ⟨fun h => ?_, Or.inl (mem_edges.mpr (Or.inr (Or.inl
      ⟨i, i.isLt, C i, rfl, Or.inl rfl⟩)))⟩
    have h' : pick i (C i) = hub a.1 := congrArg Fin.val h
    have := (C i).isLt
    have := i.isLt
    unfold pick hub at h'
    omega
  have hcol (j : Fin a.2.length) : C ⟨(a.2[j.1]).1, (ha _ (List.getElem_mem j.isLt)).1⟩ ≠
      C ⟨(a.2[j.1]).2, (ha _ (List.getElem_mem j.isLt)).2.1⟩ := by
    apply C.valid
    simp only [edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.mk.injEq]
    exact ⟨(ha _ (List.getElem_mem j.isLt)).2.2, Or.inl (List.getElem_mem j.isLt)⟩
  refine ⟨insert H (Finset.univ.image P), ?_, ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    have := (Finset.card_image_le (s := Finset.univ) (f := P))
    simp only [Finset.card_univ, Fintype.card_fin] at this
    change _ ≤ a.1 + 1
    omega
  · intro v
    have hv := v.isLt
    change v.val < sizeG a at hv
    by_cases h0 : v.val = 0
    · refine Or.inr ⟨H, Finset.mem_insert_self _ _, adj.mpr ⟨fun h => ?_, Or.inr ?_⟩⟩
      · have h' : hub a.1 = v.val := congrArg Fin.val h
        unfold hub at h'
        omega
      · rw [h0]
        exact mem_edges.mpr (Or.inl ⟨rfl, rfl⟩)
    by_cases h1 : v.val < hub a.1
    · refine Or.inr ⟨H, Finset.mem_insert_self _ _, adj.mpr ⟨fun h => ?_, Or.inr ?_⟩⟩
      · have h' : hub a.1 = v.val := congrArg Fin.val h
        omega
      · unfold hub at h1
        refine mem_edges.mpr (Or.inr (Or.inl ⟨(v.val - 1) / 3, by omega,
          ⟨(v.val - 1) % 3, by omega⟩, ?_, Or.inl rfl⟩))
        change v.val = 1 + 3 * ((v.val - 1) / 3) + (v.val - 1) % 3
        omega
    by_cases h2 : v.val = hub a.1
    · exact Or.inl (Finset.mem_insert.mpr (Or.inl (Fin.ext h2)))
    unfold hub at h1 h2
    by_cases h3 : v.val < 2 + 4 * a.1
    · let i : Fin a.1 := ⟨v.val - (2 + 3 * a.1), by omega⟩
      refine Or.inr ⟨P i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem P (Finset.mem_univ i)),
        adj.mpr ⟨fun h => ?_, Or.inl ?_⟩⟩
      · have h' : pick i (C i) = v.val := congrArg Fin.val h
        have := (C i).isLt
        have := i.isLt
        unfold pick at h'
        omega
      · refine mem_edges.mpr (Or.inr (Or.inl ⟨i, i.isLt, C i, rfl, Or.inr ?_⟩))
        change v.val = 2 + 3 * a.1 + (v.val - (2 + 3 * a.1))
        omega
    · let j : Fin a.2.length := ⟨(v.val - (2 + 4 * a.1)) / 3, by unfold sizeG at hv; omega⟩
      let b : Color := ⟨(v.val - (2 + 4 * a.1)) % 3, by omega⟩
      have hvt : v.val = test a.1 j b := by
        change v.val = 2 + 4 * a.1 + 3 * ((v.val - (2 + 4 * a.1)) / 3) + (v.val - (2 + 4 * a.1)) % 3
        omega
      have hg := ha _ (List.getElem_mem j.isLt)
      let u₁ : Fin a.1 := ⟨(a.2[j.1]).1, hg.1⟩
      let u₂ : Fin a.1 := ⟨(a.2[j.1]).2, hg.2.1⟩
      have key : ∃ u : Fin a.1, C u ≠ b ∧ (u.val = (a.2[j.1]).1 ∨ u.val = (a.2[j.1]).2) := by
        by_cases hb : C u₁ = b
        · exact ⟨u₂, fun h => hcol j (hb.trans h.symm), Or.inr rfl⟩
        · exact ⟨u₁, hb, Or.inl rfl⟩
      obtain ⟨u, hu', hu⟩ := key
      refine Or.inr ⟨P u, Finset.mem_insert_of_mem (Finset.mem_image_of_mem P (Finset.mem_univ u)),
        adj.mpr ⟨fun h => ?_, Or.inl ?_⟩⟩
      · have h' : pick u (C u) = v.val := congrArg Fin.val h
        have := (C u).isLt
        have := u.isLt
        unfold pick at h'
        omega
      · rw [hvt]
        exact mem_edges.mpr (Or.inr (Or.inr ⟨j, b, C u, hu', hu.imp
          (fun h => by rw [← h]) (fun h => by rw [← h]), rfl⟩))
  · have hH : H ∈ insert H (Finset.univ.image P) := Finset.mem_insert_self _ _
    have hr : ∀ s : ↥(↑(insert H (Finset.univ.image P)) : Set (Fin (instanceG a).1)),
        ((Graph (instanceG a)).induce _).Reachable s ⟨H, hH⟩ := by
      rintro ⟨s, hs⟩
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · rfl
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs'
        exact SimpleGraph.Adj.reachable (hPH i)
    have : Nonempty ↥(↑(insert H (Finset.univ.image P)) : Set (Fin (instanceG a).1)) :=
      ⟨⟨H, hH⟩⟩
    exact ⟨fun s t => (hr s).trans (hr t).symm⟩

private theorem backward {a : Input} (ha : good a)
    (h : ConnectedDominatingSetFeasible (instanceG a)) :
    (edgeGraph a.1 a.2).Colorable 3 := by
  obtain ⟨S, hcard, hdom, hconn⟩ := h
  change S.card ≤ a.1 + 1 at hcard
  have hsz : ∀ {i}, i < a.1 → gate a.1 i < sizeG a := fun hi => by
    unfold gate sizeG
    omega
  obtain ⟨s₀, hs₀, hs₀v⟩ : ∃ s ∈ S, s.val = 0 ∨ s.val = hub a.1 := by
    rcases hdom ⟨0, show 0 < sizeG a by unfold sizeG; omega⟩ with h | ⟨u, hu, h⟩
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr (nb_zero ha rfl h)⟩
  have hc₀ : cls a.1 s₀.val = 0 := by
    rcases hs₀v with h | h <;> rw [h]
    · unfold cls
      simp
    · exact cls_hub _
  have hit : ∀ i < a.1, ∃ s ∈ S, s.val = gate a.1 i ∨ ∃ b, s.val = pick i b := by
    intro i hi
    rcases hdom ⟨gate a.1 i, hsz hi⟩ with h | ⟨u, hu, h⟩
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr (nb_gate ha hi rfl h)⟩
  have hinj : Set.InjOn (fun s : Fin (instanceG a).1 => cls a.1 s.val) S := by
    apply Finset.card_image_iff.mp
    apply le_antisymm Finset.card_image_le
    refine hcard.trans ?_
    have : Finset.range (a.1 + 1) ⊆ S.image (fun s : Fin (instanceG a).1 => cls a.1 s.val) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_image]
      rcases k with _ | i
      · exact ⟨s₀, hs₀, hc₀⟩
      · obtain ⟨s, hs, h⟩ := hit i (by omega)
        refine ⟨s, hs, ?_⟩
        rcases h with h | ⟨b, h⟩ <;> simp only [h]
        · exact cls_gate (by omega)
        · exact cls_pick (by omega) b
    simpa using Finset.card_le_card this
  have hpick : ∀ i : Fin a.1, ∃ b : Color, ∃ s ∈ S, s.val = pick i b := by
    intro i
    obtain ⟨s, hs, h | h⟩ := hit i i.isLt
    · have hne : (⟨s, hs⟩ : ↥(↑S : Set (Fin (instanceG a).1))) ≠ ⟨s₀, hs₀⟩ := by
        intro he
        have h1 : cls a.1 s.val = cls a.1 s₀.val :=
          congrArg (fun t : ↥(↑S : Set (Fin (instanceG a).1)) => cls a.1 t.1.val) he
        rw [h, hc₀, cls_gate i.isLt] at h1
        omega
      obtain ⟨w⟩ := hconn.preconnected ⟨s, hs⟩ ⟨s₀, hs₀⟩
      obtain ⟨⟨w, hw⟩, hadj⟩ := walk_adj w hne
      obtain ⟨b, hb⟩ := nb_gate ha i.isLt h (hadj.symm : (Graph (instanceG a)).Adj w s)
      exact ⟨b, w, hw, hb⟩
    · obtain ⟨b, hb⟩ := h
      exact ⟨b, s, hs, hb⟩
  choose col hcol using hpick
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v huv heq
  simp only [edgeGraph, SimpleGraph.fromRel_adj, ne_eq] at huv
  obtain ⟨e, he, hev⟩ : ∃ e ∈ a.2, (e.1 = u.val ∧ e.2 = v.val) ∨ (e.1 = v.val ∧ e.2 = u.val) := by
    rcases huv.2 with h | h
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hjs : test a.1 j (col u) < sizeG a := by
    have := (col u).isLt
    unfold test sizeG
    omega
  rcases hdom ⟨_, hjs⟩ with ht | ⟨w, hw, h⟩
  · have := hinj ht hs₀ (by simp only [cls_test, hc₀])
    rcases hs₀v with h | h <;> rw [← this] at h <;> simp only [test, hub] at h <;> omega
  · obtain ⟨d, hd, hw'⟩ := nb_test ha j hj (col u) rfl h
    have hcw : ∀ k : Fin a.1, col k = col u → w.val = pick k d → False := by
      intro k hk hwk
      obtain ⟨sk, hsk, hskv⟩ := hcol k
      have := hinj hw hsk (by simp only [hwk, hskv, cls_pick k.isLt])
      rw [← this, hwk, hk] at hskv
      exact hd (unique_pick hskv).2
    rcases hev with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hw' with hw' | hw'
    · exact hcw u rfl (by rw [hw', h₁])
    · exact hcw v heq.symm (by rw [hw', h₂])
    · exact hcw v heq.symm (by rw [hw', h₁])
    · exact hcw u rfl (by rw [hw', h₂])

private theorem feasible_iff {a : Input} (ha : good a) :
    ConnectedDominatingSetFeasible (instanceG a) ↔ (edgeGraph a.1 a.2).Colorable 3 :=
  ⟨backward ha, forward ha⟩

/-! Polynomial time. -/

private theorem frames_cons (x : Bits) (l : List Bits) :
    frames (x :: l) = delimit x ++ frames l := rfl

private theorem frames_append (l₁ l₂ : List Bits) :
    frames (l₁ ++ l₂) = frames l₁ ++ frames l₂ := List.flatMap_append

private theorem frames_flatMap {γ : Type} (l : List γ) (g : γ → List Edge) :
    frames ((l.flatMap g).map bitEncode) = l.flatMap fun z => frames ((g z).map bitEncode) := by
  simp [frames, List.map_flatMap, List.flatMap_assoc]

private theorem frames_range (n : ℕ) :
    frames ((List.range n).map fun _ => ([] : Bits)) = unary n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, frames_append, ih]
    simp [frames, unary, List.replicate_succ', delimit]

private theorem flatMap_zipIdx_range {δ : Type} (g : ℕ → List δ) (n : ℕ) :
    ((List.range n).zipIdx.flatMap fun z => g z.2) = (List.range n).flatMap g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, List.zipIdx_append, ih]

private theorem length_flatMap_one {γ : Type} (l : List γ) :
    (l.flatMap fun _ => [false]).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp [ih]

private abbrev src (a : Input) : Bits := encodeE a.1 a.2

private theorem src_eq (a : Input) :
    src a = List.replicate a.1 true ++ false :: a.2.flatMap enc := rfl

private theorem realizes_n : Realizes src (fun a => unary a.1) :=
  ⟨firstU, polyFirstU, fun a => by rw [src_eq, firstU_spec]⟩

private theorem realizes_es : Realizes src (fun a => frames (a.2.map enc)) :=
  ⟨_, polyDropFirst.comp (polyScan edgeStep (fun _ => []) false), fun a => by
    rw [Function.comp_apply, src_eq, dropFirst_spec]
    exact edgeScan_spec a.2⟩

private theorem realizes_range :
    Realizes src (fun a => frames ((List.range a.1).map fun _ => ([] : Bits))) :=
  realizes_n.congr fun a => (frames_range a.1).symm

private theorem rep3 {x y : α → Bits} (h : Realizes x y) :
    Realizes x (fun a => y a ++ y a ++ y a) :=
  (h.append h).append h

private theorem outG :
    Realizes (row (fun a : Input => unary a.1) (fun _ : ℕ => ([] : Bits)))
      (fun r => frames ((group r.1.1 r.2.1).map bitEncode)) := by
  have hn := row_c (fun a : Input => unary a.1) (fun _ : ℕ => ([] : Bits))
  have hi := row_i (fun a : Input => unary a.1) (fun _ : ℕ => ([] : Bits))
  have hhub := ((rep3 hn).append (Realizes.const _ [false])).num
    (L := fun r => hub r.1.1) fun r => by
      simp only [List.length_append, unary, List.length_replicate, List.length_cons,
        List.length_nil, hub]
      omega
  have hgate := (((rep3 hn).append hi).append (Realizes.const _ [false, false])).num
    (L := fun r => gate r.1.1 r.2.1) fun r => by
      simp only [List.length_append, unary, List.length_replicate, List.length_cons,
        List.length_nil, gate]
      omega
  have hp (b : Color) := ((rep3 hi).append (Realizes.const _ (unary (1 + b.val)))).num
    (L := fun r => pick r.2.1 b) fun r => by
      simp only [List.length_append, unary, List.length_replicate, pick]
      omega
  refine (Realizes.flatMapList colors fun b _ =>
    ((hp b).edge hhub).append ((hp b).edge hgate)).congr ?_
  intro r
  simp [group, frames, List.map_flatMap, List.flatMap_assoc]

private theorem outC :
    Realizes (row (fun a : Input => unary a.1) enc)
      (fun r => frames ((constraint r.1.1 r.2.1 r.2.2).map bitEncode)) := by
  have hn := row_c (fun a : Input => unary a.1) enc
  have hj := row_i (fun a : Input => unary a.1) enc
  have he := row_e (fun a : Input => unary a.1) enc
  have h₁ : Realizes (row (fun a : Input => unary a.1) enc) (fun r => unary r.2.2.1) :=
    he.thenMap polyFirstU fun r => enc_first r.2.2
  have h₂ : Realizes (row (fun a : Input => unary a.1) enc) (fun r => unary r.2.2.2) :=
    he.thenMap (polyDropFirst.comp polyFirstU) fun r => enc_second r.2.2
  have ht (b : Color) := ((((rep3 hn).append hn).append (rep3 hj)).append
    (Realizes.const _ (unary (2 + b.val)))).num
    (L := fun r => test r.1.1 r.2.1 b) fun r => by
      simp only [List.length_append, unary, List.length_replicate, test]
      omega
  have hp (b : Color) {u : Input × ℕ × Edge → ℕ}
      (hu : Realizes (row (fun a : Input => unary a.1) enc) (fun r => unary (u r))) :=
    ((rep3 hu).append (Realizes.const _ (unary (1 + b.val)))).num
      (L := fun r => pick (u r) b) fun r => by
        simp only [List.length_append, unary, List.length_replicate, pick]
        omega
  refine (Realizes.flatMapList colors fun b _ =>
    (Realizes.flatMapList (colors.erase b) fun d _ => (hp d h₁).edge (ht b)).append
    (Realizes.flatMapList (colors.erase b) fun d _ => (hp d h₂).edge (ht b))).congr ?_
  intro r
  simp [constraint, arm, frames, List.map_flatMap, List.flatMap_assoc, List.flatMap_map]

private theorem bitEncode_list (l : List Edge) : bitEncode l = frames (l.map bitEncode) := by
  change ((l.map bitEncode).map delimit).flatten = _
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.map_cons, List.flatten_cons, ih]
    rfl

private theorem realizes_instance : Realizes src (fun a => bitEncode (instanceG a)) := by
  have hcnt := rows realizes_n realizes_es
    (Realizes.const (row (fun a : Input => unary a.1) enc) [false])
  have hsize := (((rep3 realizes_n).append realizes_n).append ((rep3 hcnt).append
    (Realizes.const _ [false, false]))).num (L := sizeG) fun a => by
      simp only [List.length_append, unary, List.length_replicate, length_flatMap_one,
        List.length_zipIdx, List.length_cons, List.length_nil, sizeG]
      omega
  have hhub := ((rep3 realizes_n).append (Realizes.const _ [false])).num
    (L := fun a : Input => hub a.1) fun a => by
      simp only [List.length_append, unary, List.length_replicate, List.length_cons,
        List.length_nil, hub]
      omega
  have hzero := (Realizes.const src ([] : Bits)).num (L := fun _ => 0) fun _ => rfl
  have hK := (realizes_n.append (Realizes.const _ [false])).num (L := fun a : Input => a.1 + 1)
    fun a => by simp [unary]
  have hG := rows realizes_n realizes_range outG
  have hC := rows realizes_n realizes_es outC
  refine (hsize.frame.append (((hzero.edge hhub).append (hG.append hC)).frame.append hK)).congr ?_
  intro a
  change _ = delimit (bitEncode (sizeG a)) ++
    (delimit (bitEncode (edges a)) ++ bitEncode (a.1 + 1))
  rw [bitEncode_list, edges, List.map_cons, List.map_append, frames_cons, frames_append,
    frames_flatMap, frames_flatMap, ← flatMap_zipIdx_range]

end Helpers

/-- **SAT reduces to CONNECTED DOMINATING SET on bipartite graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Müller and Brandstädt (1987); Pfaff, Laskar and Hedetniemi
(1983). -/
public theorem satDec_polyManyOneRed_connectedDominatingSetBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec connectedDominatingSetBipartiteDec := by
  obtain ⟨f, hf, ef⟩ := realizes_instance
  refine ⟨f ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, hx, hg⟩ := GraphColoring.Hardness.reduceCol_range x
  have ha : good (n, es) := hg
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx]
  have hfx : f (Cslib.Complexity.Karp.encodeE n es) =
      BitstringEncoding.bitEncode (instanceG (n, es)) := ef (n, es)
  rw [hfx]
  apply Bool.eq_iff_iff.mpr
  rw [Cslib.Complexity.Karp.col3Dec_encodeE_eq_true]
  simp only [connectedDominatingSetBipartiteDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  rw [feasible_iff ha]
  exact ⟨fun h => ⟨well ha, h.2⟩,
    fun h => ⟨fun e he => ⟨(hg e he).1, (hg e he).2.1⟩, h.2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetBipartite
