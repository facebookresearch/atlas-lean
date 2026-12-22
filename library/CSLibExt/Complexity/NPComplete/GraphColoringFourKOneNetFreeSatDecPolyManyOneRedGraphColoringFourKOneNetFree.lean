/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphColoringFourKOneNetFreeDefs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to coloring (4K₁, net)-free graphs

This module proves `satDec_polyManyOneRed_graphColoringFourKOneNetFree`.

The reduction first maps SAT to 3-COLOR, then writes the 3-coloring question as a CNF table
(one row per vertex-color pair) and builds a graph on three cliques: two cliques of `k` vertices
whose rows are cycles of possible matches, and one vertex per clause. The graph is `k`-colorable
exactly when the table is satisfiable. Its vertices are covered by three cliques, so it has no
independent set of four vertices, and the way the non-edges sit between the cliques rules out an
induced net.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringFourKOneNetFree

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

section Helpers

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp

private abbrev W := List Bool

private theorem pid : IsPolyTime (fun x : W => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def dropStep (s : W) : W :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem drop_run (a b : W) (k : ℕ) (hk : a.length ≤ k) :
    afterFrame (dropStep^[k] (delimit a ++ b)) = b.drop a.length := by
  induction k generalizing a b with
  | zero => simp_all
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases a with
    | nil => simpa [dropStep] using ih [] b (by simp)
    | cons c a =>
      simp only [dropStep, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
        Bool.false_eq_true, ite_false, List.tail_cons, List.length_cons]
      rw [ih a b.tail (by simpa using hk), ← List.drop_one, List.drop_drop, Nat.add_comm]

private theorem pdrop {a b : W → W} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have hs : IsPolyTime dropStep := polyIte (polyFirstFrame.comp polyIsEmpty) pid
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := hs.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    unfold dropStep
    split
    · omega
    · simp only [List.length_append, length_delimit, List.length_tail]
      omega)
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 2 with x
  exact (drop_run (a x) (b x) _ (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

private def unary (n : ℕ) : W := List.replicate n false

@[simp] private theorem unary_len (n : ℕ) : (unary n).length = n := List.length_replicate

private def state (a x y z : W) := delimit a ++ (delimit x ++ (delimit y ++ z))

private def step (f : W → W) (s : W) : W :=
  let a := firstFrame s
  let x := firstFrame (afterFrame s)
  let y := firstFrame (afterFrame (afterFrame s))
  let z := afterFrame (afterFrame (afterFrame s))
  let b := f (delimit a.tail ++ x)
  if a.isEmpty then s else
    if decide ((b ++ b).length ≤ z.length) then
      state a.tail x (b ++ y) (z.drop (b ++ b).length)
    else s

private theorem pstep {f : W → W} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have a := polyFirstFrame.comp polyTail
  have x := polyAfterFrame.comp polyFirstFrame
  have y := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have z := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have b := (polyPack a x).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) pid
    (polyIte ((polyPair z (polyAppend b b)).comp polyLengthLe)
      (polyPack a (polyPack x (polyPack (polyAppend b y) (pdrop (polyAppend b b) z)))) pid)

private theorem step_len (f : W → W) (s : W) : (step f s).length ≤ s.length + 3 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  unfold step
  dsimp only
  split
  · omega
  split
  · rename_i h
    simp only [decide_eq_true_eq, List.length_append] at h
    simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private def out (s : W) := firstFrame (afterFrame (afterFrame s))

private theorem run_loop (f : W → W) (x : W) (m : ℕ) (n k : ℕ) (y z : W)
    (hk : n ≤ k) (hz : 2 * n * m ≤ z.length)
    (hf : ∀ i < n, (f (delimit (unary i) ++ x)).length ≤ m) :
    out ((step f)^[k] (state (unary n) x y z)) =
      ((List.range n).flatMap fun i => f (delimit (unary i) ++ x)) ++ y := by
  induction k generalizing n y z with
  | zero =>
    have : n = 0 := by omega
    simp [this, out, state]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases n with
    | zero =>
      have h : step f (state (unary 0) x y z) = state (unary 0) x y z := by
        simp [step, state, unary]
      rw [h, ih 0 y z (by omega) (by simp) hf]
    | succ n =>
      let b := f (delimit (unary n) ++ x)
      have hb : b.length ≤ m := hf n (by omega)
      rw [Nat.mul_succ, Nat.add_mul] at hz
      have h : (b ++ b).length ≤ z.length := by rw [List.length_append]; omega
      have he : step f (state (unary (n + 1)) x y z) =
          state (unary n) x (b ++ y) (z.drop (b ++ b).length) := by
        rw [show unary (n + 1) = false :: unary n from List.replicate_succ]
        simp [step, state, b] at h ⊢
        simp [h]
      rw [he, ih n _ _ (by omega) (by rw [List.length_drop, List.length_append]; omega)
        (fun i hi => hf i (by omega)), List.range_succ, List.flatMap_append]
      simp [b]

private theorem pLoop {f : W → W} (hf : IsPolyTime f) :
    IsPolyTime (fun s : W => (List.range (firstFrame s).length).flatMap fun i =>
      f (delimit (unary i) ++ afterFrame s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let p := Polynomial.C 2 * Polynomial.X * (q.comp (Polynomial.X + 1))
  have hu : IsPolyTime (fun x : W => unary x.length) := by
    simpa [unary] using polySize Polynomial.X
  have init := polyPack (polyFirstFrame.comp hu) (polyPack polyAfterFrame
    (polyPack (polyConst []) (polySize p)))
  have hi := (pstep hf).iterate 9 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := step_len f s
    omega)
  convert (init.comp hi).comp ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
    using 2 with s
  have hs := length_frames s
  apply (run_loop f (afterFrame s) (q.eval (s.length + 1)) (firstFrame s).length _
    [] (List.replicate (p.eval s.length) false) ?_ ?_ ?_ |>.trans (List.append_nil _)).symm
  · simp only [length_bitEncode_bits, List.length_append, length_delimit,
      Function.comp_apply, unary_len]
    omega
  · simp only [List.length_replicate, p, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro i hi
    apply (hq _).trans
    apply MetaMathlibExt.TM2Composition.eval_mono
    rw [List.length_append, length_delimit, unary_len]
    omega

private def PN (f : W → ℕ) := IsPolyTime (fun x => unary (f x))

variable {a b : List Bool → ℕ}

private theorem pc (c : ℕ) : PN (fun _ => c) := polyConst _

private theorem plen {x : W → W} (hx : IsPolyTime x) : PN (fun s => (x s).length) := by
  have h : IsPolyTime (fun w : W => unary w.length) := by
    simpa [unary] using polySize Polynomial.X
  exact hx.comp h

private theorem PN.add (ha : PN a) (hb : PN b) : PN (fun x => a x + b x) := by
  unfold PN unary at *
  simpa only [List.replicate_add] using polyAppend ha hb

private theorem PN.sub (ha : PN a) (hb : PN b) : PN (fun x => a x - b x) := by
  unfold PN unary at *
  simpa using pdrop hb ha

private theorem PN.le (ha : PN a) (hb : PN b) :
    IsPolyTime (fun x => decide (a x ≤ b x)) := by
  unfold PN at *
  simpa [Function.comp_def] using (polyPair hb ha).comp polyLengthLe

private theorem PN.lt (ha : PN a) (hb : PN b) :
    IsPolyTime (fun x => decide (a x < b x)) := (ha.add (pc 1)).le hb

private theorem PN.eq (ha : PN a) (hb : PN b) :
    IsPolyTime (fun x => decide (a x = b x)) := by
  convert IsPolyTime.combine (· && ·) (ha.le hb) (hb.le ha) using 2 with x
  simp [le_antisymm_iff]

private theorem prange {f : W → ℕ → W} (ha : PN a)
    (hf : ∀ (x : W → W) (i : W → ℕ), IsPolyTime x → PN i →
      IsPolyTime (fun s => f (x s) (i s))) :
    IsPolyTime (fun s => (List.range (a s)).flatMap (f s)) := by
  have h := pLoop (hf afterFrame (fun s => (firstFrame s).length) polyAfterFrame
    (plen polyFirstFrame))
  unfold PN at ha
  simpa [Function.comp_def] using (polyPack ha pid).comp h

private theorem PN.comp {x : W → W} (ha : PN a) (hx : IsPolyTime x) :
    PN (fun s => a (x s)) := by
  unfold PN at *
  exact hx.comp ha

private theorem PN.mul (ha : PN a) (hb : PN b) : PN (fun x => a x * b x) := by
  have h := prange (f := fun x _ => unary (b x)) ha (fun _ _ hx _ => hb.comp hx)
  convert plen h using 2 with x
  simp [List.length_flatMap]

private def count (n d : ℕ) := ((List.range n).flatMap fun i =>
  if decide ((i + 1) * d ≤ n) then [false] else []).length

private theorem count_eq (n d : ℕ) (hd : d ≠ 0) : count n d = n / d := by
  have h (k : ℕ) : ((List.range k).flatMap fun i =>
      if decide ((i + 1) * d ≤ n) then [false] else []).length = min k (n / d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, decide_eq_true_eq,
        ← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)]
      split <;> simp only [List.length_cons, List.length_nil] <;> omega
  exact (h n).trans (min_eq_right (Nat.div_le_self _ _))

private theorem PN.div (ha : PN a) (hb : PN b) : PN (fun x => a x / b x) := by
  have h : PN (fun x => count (a x) (b x)) := by
    unfold count
    apply plen
    apply prange ha
    intro x i hx hi
    exact polyIte (((hi.add (pc 1)).mul (hb.comp hx)).le (ha.comp hx))
      (polyConst _) (polyConst _)
  unfold PN at h ⊢
  convert polyIte (hb.eq (pc 0)) (polyConst (unary 0)) h using 2 with x
  by_cases e : b x = 0
  · simp [e]
  · simp [e, count_eq _ _ e]

private theorem PN.mod (ha : PN a) (hb : PN b) : PN (fun x => a x % b x) := by
  convert ha.sub (hb.mul (ha.div hb)) using 1
  funext x
  have := Nat.mod_add_div (a x) (b x)
  omega

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Turing Function MetaMathlibExt.TM2Program Computability

private theorem pbinLength : IsPolyTime (fun x : W => encodeNat x.length) := by
  let c := UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private theorem PN.bin (ha : PN a) : IsPolyTime (fun x => encodeNat (a x)) := by
  unfold PN at ha
  simpa [Function.comp_def] using ha.comp pbinLength

/-! ### The three cliques

A row represents a Boolean variable. In the first two cliques each row is a cycle of
possible matches, with one even position per clause and an odd spacer after it.
The third clique has one vertex per clause.
-/

private structure Table where
  rows : ℕ
  cols : ℕ
  lit : ℕ → ℕ → Bool → Bool

private def Table.w (d : Table) := 2 * d.cols + 2
private def Table.k (d : Table) := d.rows * d.w
private def Table.n (d : Table) := 2 * d.k + d.cols

private def Table.ab (d : Table) (i j : ℕ) :=
  decide (i / d.w = j / d.w) &&
    (decide (j % d.w = i % d.w) || decide (j % d.w = (i % d.w + 1) % d.w))

private def Table.ac (d : Table) (i j : ℕ) := decide (i % d.w = 2 * j)

private def Table.bc (d : Table) (i j : ℕ) :=
  (decide (i % d.w = 2 * j) && d.lit (i / d.w) j false) ||
  (decide (i % d.w = 2 * j + 1) && d.lit (i / d.w) j true)

private def Table.skip (d : Table) (u v : ℕ) :=
  if decide (u < d.k) then
    if decide (v < d.k) then false
    else if decide (v < 2 * d.k) then d.ab u (v - d.k) else d.ac u (v - 2 * d.k)
  else if decide (u < 2 * d.k) then
    if decide (v < 2 * d.k) then false else d.bc (u - d.k) (v - 2 * d.k)
  else false

private def edges (d : Table) :=
  (((List.range d.n).product (List.range d.n)).filter fun e =>
    decide (e.1 < e.2) && !d.skip e.1 e.2)

private def target (d : Table) : GraphColoringInstance := (d.n, edges d, d.k)

private theorem mem_edges (d : Table) (u v : ℕ) :
    (u, v) ∈ edges d ↔ u < d.n ∧ v < d.n ∧ u < v ∧ d.skip u v = false := by
  simp [edges, and_assoc]

private theorem good_edges (d : Table) : GraphColoring.WellFormed (target d) := by
  refine ⟨List.Nodup.filter _ (List.Nodup.product List.nodup_range List.nodup_range), ?_⟩
  rintro ⟨u,v⟩ h
  obtain ⟨hu,hv,hlt,_⟩ := (mem_edges d u v).mp h
  exact ⟨hu, hv, hlt.ne, fun h' => hlt.not_ge ((mem_edges d v u).mp h').2.2.1.le⟩

private def part (d : Table) (u : ℕ) : ℕ :=
  if u < d.k then 0 else if u < 2 * d.k then 1 else 2

private theorem separate (d : Table) {u v : Fin (target d).1} (hne : u ≠ v)
    (h : ¬(Graph (target d)).Adj u v) :
    part d u ≠ part d v ∧
    (part d u = 0 → part d v = 2 → u.val % d.w = 2 * (v.val - 2 * d.k)) := by
  have hl (a b : Fin (target d).1) (lt : a.val < b.val)
      (hn : ¬(Graph (target d)).Adj a b) : d.skip a b = true := by
    by_contra! he
    exact hn ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun e => lt.ne (congrArg Fin.val e), .inl ((mem_edges d _ _).mpr
        ⟨a.isLt, b.isLt, lt, by simpa using he⟩)⟩)
  have hs : (u.val < v.val ∧ d.skip u v = true) ∨ (v.val < u.val ∧ d.skip v u = true) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with lt | lt
    · exact .inl ⟨lt, hl _ _ lt h⟩
    · exact .inr ⟨lt, hl _ _ lt (fun e => h e.symm)⟩
  simp only [Table.skip, Table.ac, decide_eq_true_eq] at hs
  unfold part
  split_ifs <;> grind

private theorem well (d : Table) (hp : 0 < d.rows) : WellFormed (target d) := by
  refine ⟨good_edges d, ⟨Nat.mul_pos hp (by unfold Table.w; omega),
    show d.k ≤ 2 * d.k + d.cols by omega⟩, ?_, ?_⟩
  · rintro ⟨f⟩
    have hi : Injective (fun i => part d (f i)) := by
      intro i j h
      by_contra hn
      exact (separate d (f.injective.ne hn)
        (fun e => (show ¬(⊥ : SimpleGraph (Fin 4)).Adj i j by simp)
          (f.map_rel_iff.mp e))).1 h
    have hr (i : Fin 4) : part d (f i) < 3 := by unfold part; split_ifs <;> decide
    have h := Fintype.card_le_of_injective (fun i => (⟨_, hr i⟩ : Fin 3))
      (fun _ _ h => hi (congrArg Fin.val h))
    simp at h
  · rintro ⟨f⟩
    let p := fun i => part d (f i)
    have bound (i) : p i ≤ 2 := by unfold p part; split_ifs <;> decide
    have sep (i j : Fin 6) (hne : i ≠ j)
        (hn : ¬GraphColoringTwoKTwoNetFree.net.Adj i j) :
        p i ≠ p j ∧ (p i = 0 → p j = 2 →
          (f i).val % d.w = 2 * ((f j).val - 2 * d.k)) :=
      separate d (f.injective.ne hne) (fun e => hn (f.map_rel_iff.mp e))
    have unique (i j l : Fin 6) (hj : p j = 2) (hl : p l = 2)
        (e : (f i).val % d.w = 2 * ((f j).val - 2 * d.k))
        (e' : (f i).val % d.w = 2 * ((f l).val - 2 * d.k)) : j = l := by
      apply f.injective
      apply Fin.ext
      unfold p part at hj hl
      split_ifs at hj hl <;> omega
    have forbid (i j l t : Fin 6) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
        (hit : i ≠ t) (hjt : j ≠ t) (hlt : l ≠ t)
        (h₁ : ¬GraphColoringTwoKTwoNetFree.net.Adj i j)
        (h₂ : ¬GraphColoringTwoKTwoNetFree.net.Adj i l)
        (h₃ : ¬GraphColoringTwoKTwoNetFree.net.Adj i t)
        (h₄ : ¬GraphColoringTwoKTwoNetFree.net.Adj j t) :
        p i = 0 → p l ≠ 2 := by
      intro hi hl
      have ht := (sep i t hit h₃).1
      have ht' := (sep j t hjt h₄).1
      have hj := (sep i j hij h₁).1
      have := bound t
      have htl : p t = 2 := by
        have := bound j
        have hjl' : p j ≠ p l := by
          by_contra he
          exact hjl (unique i j l (he.trans hl) hl ((sep i j hij h₁).2 hi (he.trans hl))
            ((sep i l hil h₂).2 hi hl))
        omega
      exact hlt (unique i l t hl htl ((sep i l hil h₂).2 hi hl) ((sep i t hit h₃).2 hi htl))
    have h34 := (sep 3 4 (by decide) (by simp [GraphColoringTwoKTwoNetFree.net,
      edgeGraph, SimpleGraph.fromRel_adj])).1
    have h35 := (sep 3 5 (by decide) (by simp [GraphColoringTwoKTwoNetFree.net,
      edgeGraph, SimpleGraph.fromRel_adj])).1
    have h45 := (sep 4 5 (by decide) (by simp [GraphColoringTwoKTwoNetFree.net,
      edgeGraph, SimpleGraph.fromRel_adj])).1
    have h345 : p 3 = 0 → p 5 ≠ 2 := by
      apply forbid 3 4 5 2 <;> simp [GraphColoringTwoKTwoNetFree.net, edgeGraph,
        SimpleGraph.fromRel_adj]
    have h354 : p 3 = 0 → p 4 ≠ 2 := by
      apply forbid 3 5 4 1 <;> simp [GraphColoringTwoKTwoNetFree.net, edgeGraph,
        SimpleGraph.fromRel_adj]
    have h435 : p 4 = 0 → p 5 ≠ 2 := by
      apply forbid 4 3 5 2 <;> simp [GraphColoringTwoKTwoNetFree.net, edgeGraph,
        SimpleGraph.fromRel_adj]
    have h453 : p 4 = 0 → p 3 ≠ 2 := by
      apply forbid 4 5 3 0 <;> simp [GraphColoringTwoKTwoNetFree.net, edgeGraph,
        SimpleGraph.fromRel_adj]
    have h534 : p 5 = 0 → p 4 ≠ 2 := by
      apply forbid 5 3 4 1 <;> simp [GraphColoringTwoKTwoNetFree.net, edgeGraph,
        SimpleGraph.fromRel_adj]
    have h543 : p 5 = 0 → p 3 ≠ 2 := by
      apply forbid 5 4 3 0 <;> simp [GraphColoringTwoKTwoNetFree.net, edgeGraph,
        SimpleGraph.fromRel_adj]
    have := bound 3
    have := bound 4
    have := bound 5
    omega

private def Table.sat (d : Table) :=
  ∃ v : ℕ → Bool, ∀ j < d.cols, ∃ r < d.rows, d.lit r j (v r) = true

private def Proper (d : Table) (c : ℕ → ℕ) :=
  (∀ u < d.n, c u < d.k) ∧ ∀ u v, u < v → v < d.n → c u = c v → d.skip u v = true

private theorem proper_iff (d : Table) :
    GraphColoring.GraphColoringFeasible (target d) ↔ ∃ c, Proper d c := by
  constructor
  · rintro ⟨C⟩
    refine ⟨fun u => if h : u < d.n then (C ⟨u,h⟩).val else 0, ?_, ?_⟩
    · intro u hu
      simp only [dite_eq_left hu]
      exact (C ⟨u,hu⟩).isLt
    · intro u v h hv he
      have hu := h.trans hv
      simp only [dite_eq_left hu, dite_eq_left hv] at he
      by_contra! hn
      exact C.valid ((SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun e => h.ne (congrArg Fin.val e), .inl ((mem_edges d u v).mpr
          ⟨hu,hv,h,by simpa using hn⟩)⟩) (Fin.ext he)
  · rintro ⟨c,hc,h⟩
    refine ⟨SimpleGraph.Coloring.mk (fun i => ⟨c i, hc i i.isLt⟩) ?_⟩
    intro i j hij he
    have eq : c i = c j := congrArg Fin.val he
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp hij).2 with e | e
    · obtain ⟨_,hv,lt,hn⟩ := (mem_edges d _ _).mp e
      exact Bool.false_ne_true (hn.symm.trans (h _ _ lt hv eq))
    · obtain ⟨_,hv,lt,hn⟩ := (mem_edges d _ _).mp e
      exact Bool.false_ne_true (hn.symm.trans (h _ _ lt hv eq.symm))

private theorem posw (d : Table) : 0 < d.w := by unfold Table.w; omega

private theorem idx (d : Table) {r t : ℕ} (hr : r < d.rows) (ht : t < d.w) :
    t + d.w * r < d.k := by
  unfold Table.k
  calc
    _ < d.w + d.w * r := by omega
    _ = d.w * (r + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ d.w * d.rows := Nat.mul_le_mul_left _ hr
    _ = _ := Nat.mul_comm _ _

private theorem row_lt (d : Table) {i : ℕ} (hi : i < d.k) : i / d.w < d.rows :=
  (Nat.div_lt_iff_lt_mul (posw d)).mpr hi

private theorem split_idx (d : Table) (r t : ℕ) (ht : t < d.w) :
    (t + d.w * r) / d.w = r ∧ (t + d.w * r) % d.w = t := by
  simp [Nat.add_mul_div_left _ _ (posw d), Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]

private def rot (d : Table) (b : Bool) (t : ℕ) :=
  if b then (t + 1) % d.w else t

private def paint (d : Table) (v : ℕ → Bool) (i : ℕ) :=
  rot d (v (i / d.w)) (i % d.w) + d.w * (i / d.w)

private theorem paint_spec (d : Table) (v : ℕ → Bool) (i : ℕ) :
    paint d v i / d.w = i / d.w ∧
    paint d v i % d.w = rot d (v (i / d.w)) (i % d.w) := by
  apply split_idx
  unfold rot
  split <;> exact Nat.mod_lt _ (posw d)

private theorem paint_inj (d : Table) (v : ℕ → Bool) : Injective (paint d v) := by
  intro i j e
  have hr := (paint_spec d v i).1.symm.trans
    ((congrArg (· / d.w) e).trans (paint_spec d v j).1)
  have ht := (paint_spec d v i).2.symm.trans
    ((congrArg (· % d.w) e).trans (paint_spec d v j).2)
  rw [hr] at ht
  have hm : i % d.w = j % d.w := by
    unfold rot at ht
    split at ht
    · have hi := Nat.mod_lt i (posw d)
      have hj := Nat.mod_lt j (posw d)
      have hmod (x : ℕ) (hx : x < d.w) :
          (x + 1) % d.w = if x + 1 = d.w then 0 else x + 1 := by
        split
        · rename_i he
          rw [he, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hmod _ hi, hmod _ hj] at ht
      split_ifs at ht <;> omega
    · exact ht
  rw [← Nat.mod_add_div i d.w, ← Nat.mod_add_div j d.w, hr, hm]

private theorem complete (d : Table) (hs : d.sat) : ∃ c, Proper d c := by
  obtain ⟨v,hv⟩ := hs
  choose! r hr hl using hv
  let a := fun j => 2 * j + d.w * r j
  have ha (j) (hj : j < d.cols) : a j < d.k := idx d (hr j hj) (by unfold Table.w; omega)
  have ea (j) (hj : j < d.cols) : a j / d.w = r j ∧ a j % d.w = 2 * j :=
    split_idx d _ _ (by unfold Table.w; omega)
  have hp (i) (hi : i < d.k) : paint d v i < d.k := by
    apply idx d (row_lt d hi)
    unfold rot
    split <;> exact Nat.mod_lt _ (posw d)
  let c := fun u => if u < d.k then paint d v u else
    if u < 2 * d.k then u - d.k else paint d v (a (u - 2 * d.k))
  refine ⟨c, ?_, ?_⟩
  · intro u hu
    unfold Table.n at hu
    unfold c
    split_ifs
    · exact hp u (by omega)
    · omega
    · exact hp _ (ha _ (by omega))
  · intro u w h hw he
    unfold Table.n at hw
    simp only [c, Table.skip, decide_eq_true_eq] at he ⊢
    split_ifs at he ⊢ <;> try omega
    · exact False.elim (h.ne (paint_inj d v he))
    · rw [← he]
      obtain ⟨h₁,h₂⟩ := paint_spec d v u
      simp [Table.ab, h₁, h₂, rot]
      cases v (u / d.w) <;> simp
    · have e := paint_inj d v he
      exact decide_eq_true (e ▸ (ea _ (by omega)).2)
    · rw [he]
      let j := w - 2 * d.k
      have hj : j < d.cols := by unfold j; omega
      change d.bc (paint d v (a j)) j = true
      obtain ⟨h₁,h₂⟩ := paint_spec d v (a j)
      obtain ⟨e₁,e₂⟩ := ea j hj
      have hvj := hl j hj
      have ht : 2 * j + 1 < d.w := by unfold Table.w; omega
      cases hb : v (r j) <;>
        simpa [Table.bc, h₁, h₂, e₁, e₂, rot, hb, Nat.mod_eq_of_lt ht] using hvj
    · have e := congrArg (· % d.w) (paint_inj d v he)
      rw [(ea _ (by omega)).2, (ea _ (by omega)).2] at e
      omega

private theorem covers {k : ℕ} (c : ℕ → ℕ) (a : ℕ)
    (hb : ∀ i < k, c (a + i) < k)
    (hi : ∀ i < k, ∀ j < k, c (a + i) = c (a + j) → i = j) :
    ∀ y < k, ∃ i < k, c (a + i) = y := by
  let f := fun i : Fin k => (⟨_, hb i i.isLt⟩ : Fin k)
  have hf : Injective f := fun i j e =>
    Fin.ext (hi i i.isLt j j.isLt (congrArg Fin.val e))
  intro y hy
  obtain ⟨i,he⟩ := Finite.surjective_of_injective hf ⟨y,hy⟩
  exact ⟨i,i.isLt,congrArg Fin.val he⟩

private theorem cycle_choice (w : ℕ) (hw : 1 < w) (P : ℕ → Prop)
    (h : ∀ t < w, ¬P t → ¬P ((t + 1) % w)) (t : ℕ) (ht : t < w) :
    P t ↔ P 0 := by
  have step (a b : ℕ) (hab : a ≤ b) (hb : b < w) (ha : ¬P a) : ¬P b := by
    induction b with
    | zero => rwa [show a = 0 by omega] at ha
    | succ b ih =>
      by_cases e : a = b + 1
      · rwa [e] at ha
      · simpa only [Nat.mod_eq_of_lt hb] using h b (by omega) (ih (by omega) (by omega))
  constructor
  · exact fun hp => by_contra fun hn => step 0 t (by omega) ht hn hp
  · intro hp
    by_contra hn
    have hlast := step t (w - 1) (by omega) (by omega) hn
    have he := h (w - 1) (by omega) hlast
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self] at he
    exact he hp

private theorem sound (d : Table) (c : ℕ → ℕ) (hc : Proper d c) : d.sat := by
  have ia (i j : ℕ) (hi : i < d.k) (hj : j < d.k) (e : c i = c j) : i = j := by
    have h (u v : ℕ) (hv : v < d.k) (hlt : u < v) (he : c u = c v) : False := by
      have := hc.2 u v hlt (by unfold Table.n; omega) he
      simp [Table.skip, hv, hlt.trans hv] at this
    exact le_antisymm (le_of_not_gt fun l => h j i hi l e.symm)
      (le_of_not_gt fun l => h i j hj l e)
  have ib (i j : ℕ) (hi : i < d.k) (hj : j < d.k)
      (e : c (d.k + i) = c (d.k + j)) : i = j := by
    have h (u v : ℕ) (hv : v < d.k) (hlt : u < v)
        (he : c (d.k + u) = c (d.k + v)) : False := by
      have := hc.2 _ _ (Nat.add_lt_add_left hlt d.k) (by unfold Table.n; omega) he
      simp [Table.skip, show d.k + u < 2 * d.k by omega,
        show d.k + v < 2 * d.k by omega] at this
    exact le_antisymm (le_of_not_gt fun l => h j i hi l e.symm)
      (le_of_not_gt fun l => h i j hj l e)
  have bcover := covers (k := d.k) c d.k
    (fun i hi => hc.1 _ (by unfold Table.n; omega)) (fun i hi j hj => ib i j hi hj)
  have move (i : ℕ) (hi : i < d.k) (hn : c i ≠ c (d.k + i)) :
      c i = c (d.k + ((i % d.w + 1) % d.w + d.w * (i / d.w))) := by
    obtain ⟨b,hb,he⟩ := bcover (c i) (hc.1 i (by unfold Table.n; omega))
    have hs := hc.2 i (d.k + b) (by omega) (by unfold Table.n; omega) he.symm
    have hs : i / d.w = b / d.w ∧ (b % d.w = i % d.w ∨ b % d.w = (i + 1) % d.w) := by
      simpa [Table.skip, hi, show d.k + b < 2 * d.k by omega, Table.ab] using hs
    obtain ⟨hr,ht⟩ := hs
    have eb := Nat.mod_add_div b d.w
    rw [← hr] at eb
    rcases ht with ht | ht
    · rw [ht, Nat.mod_add_div] at eb
      exact (hn (by rw [← eb] at he; exact he.symm)).elim
    · rw [ht] at eb
      rw [Nat.mod_add_mod]
      exact eb.symm ▸ he.symm
  classical
  let same := fun i => c i = c (d.k + i)
  let v := fun r => decide (¬same (d.w * r))
  have consistent (i : ℕ) (hi : i < d.k) : same i ↔ same (d.w * (i / d.w)) := by
    let r := i / d.w
    have hr := row_lt d hi
    have h (t : ℕ) (ht : t < d.w) (hn : ¬same (t + d.w * r)) :
        ¬same ((t + 1) % d.w + d.w * r) := by
      intro he
      have hm := move _ (idx d hr ht) hn
      rw [(split_idx d r t ht).1, (split_idx d r t ht).2] at hm
      have eq := ia _ _ (idx d hr ht) (idx d hr (Nat.mod_lt _ (posw d))) (hm.trans he.symm)
      have e := Nat.add_right_cancel eq
      by_cases ht' : t + 1 < d.w
      · rw [Nat.mod_eq_of_lt ht'] at e
        omega
      · rw [show t + 1 = d.w by omega, Nat.mod_self] at e
        unfold Table.w at *
        omega
    simpa only [r, Nat.mod_add_div, Nat.zero_add] using cycle_choice d.w
      (by unfold Table.w; omega) (fun t => same (t + d.w * r)) h _ (Nat.mod_lt i (posw d))
  refine ⟨v, fun j hj => ?_⟩
  let z := 2 * d.k + j
  have hz : z < d.n := by unfold z Table.n; omega
  have acov := covers (k := d.k) c 0 (fun i hi => hc.1 _ (by unfold Table.n; omega))
    (fun i hi j hj => by simpa using ia i j hi hj)
  obtain ⟨i,hi,he⟩ := acov (c z) (hc.1 _ hz)
  rw [Nat.zero_add] at he
  have hs := hc.2 i z (by unfold z; omega) hz he
  have hs : i % d.w = 2 * j := by
    simpa [Table.skip, hi, z, Table.ac, show ¬2 * d.k + j < d.k by omega] using hs
  refine ⟨i / d.w, row_lt d hi, ?_⟩
  have bc (b : ℕ) (hb : b < d.k) (e : c i = c (d.k + b)) : d.bc b j = true := by
    have := hc.2 (d.k + b) z (by unfold z; omega) hz (e.symm.trans he)
    simpa [Table.skip, z, show d.k + b < 2 * d.k by omega] using this
  by_cases h : same i
  · have := bc i hi h
    simpa [v, (consistent i hi).mp h, Table.bc, hs] using this
  · have hm := move i hi h
    have ht : 2 * j + 1 < d.w := by unfold Table.w; omega
    rw [hs, Nat.mod_eq_of_lt ht] at hm
    have := bc _ (idx d (row_lt d hi) ht) hm
    obtain ⟨er,et⟩ := split_idx d (i / d.w) _ ht
    simpa [Table.bc, er, et, v, mt (consistent i hi).mpr h] using this

/-! ### Reading unary graphs and emitting the target -/

private def fields : W → W :=
  scan (fun (_ : Unit) b => ((), if b then [true, false] else [false])) (fun _ => []) ()

private def endpoint (x : W) (i : ℕ) := (frameAt (encodeNat i) (afterFrame x)).length

private def nv (x : W) := (firstFrame x).length + 1

private def neCount (x : W) := (marks [false] (afterFrame x)).length / 2

-- One positive clause per vertex, then three negative clauses per edge.
private def tab (x : W) : Table where
  rows := 3 * nv x
  cols := nv x + 3 * neCount x
  lit r j b :=
    if decide (j < nv x) then b && decide (r / 3 = j)
    else
      let i := 2 * ((j - nv x) / 3)
      !b && decide (r % 3 = (j - nv x) % 3) &&
        (decide (r / 3 = endpoint x i) || decide (r / 3 = endpoint x (i + 1)))

private theorem pnv : PN nv := (plen polyFirstFrame).add (pc 1)

private theorem pne : PN neCount :=
  (plen (polyAfterFrame.comp (polyBlocks [] (fun _ => []) (fun _ => [false])))).div (pc 2)

private theorem pcols : PN (fun s => (tab s).cols) := pnv.add ((pc 3).mul pne)

private theorem pw : PN (fun s => (tab s).w) := ((pc 2).mul pcols).add (pc 2)

private theorem pk : PN (fun s => (tab s).k) := ((pc 3).mul pnv).mul pw

private theorem pn : PN (fun s => (tab s).n) := ((pc 2).mul pk).add pcols

private theorem pbool (b : Bool) : IsPolyTime (fun _ : W => b) :=
  polyHead (polyConst [b])

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem plit {x : W → W} (hx : IsPolyTime x) (ha : PN a) (hb : PN b) (l : Bool) :
    IsPolyTime (fun s => (tab (x s)).lit (a s) (b s) l) := by
  have v := pnv.comp hx
  have i := (pc 2).mul ((hb.sub v).div (pc 3))
  have e := hx.comp polyAfterFrame
  have r := ha.div (pc 3)
  exact polyIteB (hb.lt v) (combine Bool.and (pbool l) (r.eq hb))
    (combine Bool.and (combine Bool.and (pbool (!l))
      ((ha.mod (pc 3)).eq ((hb.sub v).mod (pc 3))))
      (combine Bool.or (r.eq (plen (polyFrameAt i.bin e)))
        (r.eq (plen (polyFrameAt (i.add (pc 1)).bin e)))))

private theorem pskip {x : W → W} (hx : IsPolyTime x) (ha : PN a) (hb : PN b) :
    IsPolyTime (fun s => (tab (x s)).skip (a s) (b s)) := by
  have k := pk.comp hx
  have w := pw.comp hx
  have t := (pc 2).mul k
  have j := hb.sub t
  have q := (pc 2).mul j
  have u := ha.sub k
  have v := hb.sub k
  have ab := combine Bool.and ((ha.div w).eq (v.div w))
    (combine Bool.or ((v.mod w).eq (ha.mod w))
      ((v.mod w).eq (((ha.mod w).add (pc 1)).mod w)))
  have bc := combine Bool.or
    (combine Bool.and ((u.mod w).eq q) (plit hx (u.div w) j false))
    (combine Bool.and ((u.mod w).eq (q.add (pc 1))) (plit hx (u.div w) j true))
  exact polyIteB (ha.lt k) (polyIteB (hb.lt k) (pbool false)
    (polyIteB (hb.lt t) ab ((ha.mod w).eq q)))
    (polyIteB (ha.lt t) (polyIteB (hb.lt t) (pbool false) bc) (pbool false))

private def emit (d : Table) (u v : ℕ) :=
  if decide (u < v) && !d.skip u v then delimit (delimit (encodeNat u) ++ encodeNat v)
  else []

private theorem encodeEdges (d : Table) :
    bitEncode (edges d) = (List.range d.n).flatMap fun u =>
      (List.range d.n).flatMap (emit d u) := by
  let p := fun e : ℕ × ℕ => decide (e.1 < e.2) && !d.skip e.1 e.2
  have h (l : List (ℕ × ℕ)) : bitEncode (l.filter p) =
      l.flatMap (fun e => emit d e.1 e.2) := by
    change (((l.filter p).map bitEncode).map delimit).flatten = _
    induction l with
    | nil => rfl
    | cons e l ih =>
      cases he : p e <;> simp only [List.filter_cons, he, Bool.false_eq_true, ite_false,
        ite_true, List.map_cons, List.flatten_cons, List.flatMap_cons, ih]
      · change _ = (if p e then _ else []) ++ _
        rw [he]
        rfl
      · change _ = (if p e then _ else []) ++ _
        rw [he]
        rfl
  unfold edges
  rw [h]
  change ((List.range d.n).flatMap fun u => (List.range d.n).map (Prod.mk u)).flatMap _ = _
  simp [List.flatMap_assoc, List.flatMap_map]

private theorem pedges : IsPolyTime (fun s => bitEncode (edges (tab s))) := by
  simp_rw [encodeEdges]
  apply prange pn
  intro x u hx hu
  apply prange (pn.comp hx)
  intro y v hy hv
  have h := hu.comp hy
  exact polyIte (combine Bool.and (h.lt hv) (polyNotB (pskip (hy.comp hx) h hv)))
    ((polyPack h.bin hv.bin).comp polyDelimit) (polyConst [])

private theorem ptarget : IsPolyTime (fun x => bitEncode (target (tab x))) :=
  polyPack pn.bin (polyPack pedges pk.bin)

/-! ### Reading the 3-COLOR instance -/

private def fbit (b : Bool) : W := if b then [true, false] else [false]

private theorem fields_eq (l : W) : fields l = l.flatMap fbit := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [fields, scan, List.flatMap_cons] at ih ⊢
    rw [ih]
    rfl

private theorem fields_unary (n : ℕ) :
    (List.replicate n true ++ [false]).flatMap fbit = delimit (unary n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, List.flatMap_cons, ih, unary]
    rfl

private def frs (es : List (ℕ × ℕ)) : List W := es.flatMap fun e => [unary e.1, unary e.2]

private theorem frs_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    frs (e :: es) = unary e.1 :: unary e.2 :: frs es := by
  simp [frs]

private theorem frs_length (es : List (ℕ × ℕ)) : (frs es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [frs_cons, List.length_cons, List.length_cons, ih, List.length_cons]
    omega

private theorem frs_get (es : List (ℕ × ℕ)) (t : ℕ) (ht : t < es.length) :
    (frs es).getD (2 * t) [] = unary es[t].1 ∧ (frs es).getD (2 * t + 1) [] = unary es[t].2 := by
  induction es generalizing t with
  | nil => simp at ht
  | cons e es ih =>
    cases t with
    | zero => simp [frs_cons]
    | succ t =>
      have h := ih t (by simpa using ht)
      rw [frs_cons, show 2 * (t + 1) = 2 * t + 1 + 1 by omega]
      simpa using h

private theorem fields_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    fields (encodeE n es) = delimit (unary n) ++ ((frs es).map delimit).flatten := by
  have h : encodeE n es = (List.replicate n true ++ [false]) ++ es.flatMap fun e =>
      (List.replicate e.1 true ++ [false]) ++ (List.replicate e.2 true ++ [false]) := by
    simp [encodeE]
  rw [fields_eq, h, List.flatMap_append, fields_unary]
  congr 1
  clear h
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_append, fields_unary, fields_unary,
      ih, frs_cons]
    simp

private theorem nv_eq (n : ℕ) (es : List (ℕ × ℕ)) : nv (fields (encodeE n es)) = n + 1 := by
  simp [nv, fields_encodeE]

private theorem ne_eq' (n : ℕ) (es : List (ℕ × ℕ)) :
    neCount (fields (encodeE n es)) = es.length := by
  have h (k : ℕ) : (List.replicate k [false]).flatten.length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ]
  simp only [neCount, fields_encodeE, afterFrame_delimit, marks_frames, h, frs_length]
  omega

private theorem endpoint_eq (n : ℕ) (es : List (ℕ × ℕ)) (t : ℕ) (ht : t < es.length) :
    endpoint (fields (encodeE n es)) (2 * t) = es[t].1 ∧
      endpoint (fields (encodeE n es)) (2 * t + 1) = es[t].2 := by
  have h (i : ℕ) : endpoint (fields (encodeE n es)) i = ((frs es).getD i []).length := by
    simp [endpoint, fields_encodeE, frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
  rw [h, h, (frs_get es t ht).1, (frs_get es t ht).2, unary_len, unary_len]
  exact ⟨rfl, rfl⟩

private theorem lit_vert (n : ℕ) (es : List (ℕ × ℕ)) {r j : ℕ} {b : Bool} (hj : j < n + 1) :
    (tab (fields (encodeE n es))).lit r j b = true ↔ b = true ∧ r / 3 = j := by
  have hj' : j ≤ n := by omega
  simp [tab, nv_eq, hj']

private theorem lit_edge (n : ℕ) (es : List (ℕ × ℕ)) {r j t k : ℕ} {b : Bool}
    (hj : n + 1 ≤ j) (ht : (j - (n + 1)) / 3 = t) (hk : (j - (n + 1)) % 3 = k)
    (hl : t < es.length) :
    (tab (fields (encodeE n es))).lit r j b = true ↔
      b = false ∧ r % 3 = k ∧ (r / 3 = es[t].1 ∨ r / 3 = es[t].2) := by
  have hn : ¬j ≤ n := by omega
  simp [tab, nv_eq, hn, ht, hk, (endpoint_eq n es t hl).1, (endpoint_eq n es t hl).2, and_assoc]

private theorem tab_sat (n : ℕ) (es : List (ℕ × ℕ)) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (tab (fields (encodeE n es))).sat ↔ ∃ c, ColProper c es := by
  have hcols : (tab (fields (encodeE n es))).cols = n + 1 + 3 * es.length := by
    simp [tab, nv_eq, ne_eq']
  have hrows : (tab (fields (encodeE n es))).rows = 3 * (n + 1) := by
    simp [tab, nv_eq]
  constructor
  · rintro ⟨v, hv⟩
    have hvert (u : ℕ) (hu : u < n + 1) : ∃ r, v r = true ∧ r / 3 = u := by
      obtain ⟨r, -, hr⟩ := hv u (by omega)
      exact ⟨r, (lit_vert n es hu).1 hr⟩
    choose! R hR using hvert
    refine ⟨fun u => ⟨R u % 3, Nat.mod_lt _ (by norm_num)⟩, fun e he hc => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
    have hc' : R es[t].1 % 3 = R es[t].2 % 3 := congrArg Fin.val hc
    have h1 := hR es[t].1 (by have := (hb _ he).1; omega)
    have h2 := hR es[t].2 (by have := (hb _ he).2; omega)
    obtain ⟨r, -, hr⟩ := hv (n + 1 + 3 * t + R es[t].1 % 3) (by omega)
    obtain ⟨hvr, hk, ha | ha⟩ :=
      (lit_edge n es (t := t) (k := R es[t].1 % 3) (by omega) (by omega) (by omega) ht).1 hr
    · have e : r = R es[t].1 := by omega
      rw [e, h1.1] at hvr
      exact Bool.noConfusion hvr
    · have e : r = R es[t].2 := by omega
      rw [e, h2.1] at hvr
      exact Bool.noConfusion hvr
  · rintro ⟨c, hc⟩
    refine ⟨fun r => decide ((c (r / 3)).val = r % 3), fun j hj => ?_⟩
    rw [hcols] at hj
    rw [hrows]
    by_cases hjn : j < n + 1
    · have hlt := (c j).isLt
      refine ⟨3 * j + (c j).val, by omega, (lit_vert n es hjn).2 ⟨?_, by omega⟩⟩
      have h1 : (3 * j + (c j).val) / 3 = j := by omega
      have h2 : (3 * j + (c j).val) % 3 = (c j).val := by omega
      simp [h1, h2]
    · have ht : (j - (n + 1)) / 3 < es.length := by omega
      have hk : (j - (n + 1)) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hne := hc _ (List.getElem_mem ht)
      obtain ⟨a, ha, hka, han⟩ : ∃ a, (a = es[(j - (n + 1)) / 3].1 ∨
          a = es[(j - (n + 1)) / 3].2) ∧ (c a).val ≠ (j - (n + 1)) % 3 ∧ a < n := by
        have hb' := hb _ (List.getElem_mem ht)
        by_cases h : (c es[(j - (n + 1)) / 3].1).val = (j - (n + 1)) % 3
        · exact ⟨_, .inr rfl, fun h' => hne (Fin.ext (h.trans h'.symm)), hb'.2⟩
        · exact ⟨_, .inl rfl, h, hb'.1⟩
      refine ⟨3 * a + (j - (n + 1)) % 3, by omega,
        (lit_edge n es (by omega) rfl rfl ht).2 ⟨?_, by omega, ?_⟩⟩
      · have h1 : (3 * a + (j - (n + 1)) % 3) / 3 = a := by omega
        have h2 : (3 * a + (j - (n + 1)) % 3) % 3 = (j - (n + 1)) % 3 := by omega
        simp [h1, h2, hka]
      · have h1 : (3 * a + (j - (n + 1)) % 3) / 3 = a := by omega
        rw [h1]
        exact ha

private theorem key (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      graphColoringFourKOneNetFreeDec (bitEncode (target (tab (fields (encodeE n es))))) := by
  have hb' (e) (he : e ∈ es) : e.1 < n ∧ e.2 < n := ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [graphColoringFourKOneNetFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [proper_iff, colorable_iff_exists_colProper hb, ← tab_sat n es hb']
  constructor
  · rintro ⟨-, hs⟩
    exact ⟨well _ (Nat.mul_pos (by norm_num) (Nat.succ_pos _)), complete _ hs⟩
  · rintro ⟨-, c, hc⟩
    exact ⟨hb', sound _ c hc⟩

private theorem reduceCol_shape (x : W) :
    ∃ n es, (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧ reduceCol x = encodeE n es := by
  unfold reduceCol
  split
  · exact ⟨_, _, fun e he => (colGood_colSt _).em_lt e (List.mem_reverse.mp he), rfl⟩
  · exact ⟨4, _, by decide, rfl⟩

private theorem pfields : IsPolyTime fields := polyScan _ _ _

private theorem reduction :
    PolyManyOneRed Cslib.CookLevin.satDec graphColoringFourKOneNetFreeDec := by
  refine ⟨fun x => bitEncode (target (tab (fields (reduceCol x)))),
    (isPolyTime_reduceCol.comp pfields).comp ptarget, fun x => ?_⟩
  obtain ⟨n, es, hb, he⟩ := reduceCol_shape x
  change _ = graphColoringFourKOneNetFreeDec (bitEncode (target (tab (fields (reduceCol x)))))
  rw [satDec_eq_col3Dec_reduceCol, he]
  exact key n es hb

end Helpers

/-- **SAT reduces to GRAPH K-COLORABILITY ON (4K₁, NET)-FREE GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Schindl (2005); Golovach,
Johnson, Paulusma, and Song (2017), Theorem 17. -/
public theorem satDec_polyManyOneRed_graphColoringFourKOneNetFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphColoringFourKOneNetFreeDec
    := reduction

end MetaMathlibExt.Complexity.NPComplete.GraphColoringFourKOneNetFree
