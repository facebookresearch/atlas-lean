/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsDefs

import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to PARTITION INTO PERFECT MATCHINGS

`satDec_polyManyOneRed_partitionIntoPerfectMatchings`: a polynomial-time many-one reduction from
SAT to PARTITION INTO PERFECT MATCHINGS.

SAT is first reduced to 3-COLOR by `Cslib.Complexity.Karp.reduceCol`. A graph on `n` vertices is
then sent to the graph on `2n` vertices that keeps the edge `(u, v)` for every pair `u < v` of
adjacent vertices and attaches to every vertex `v` a private leaf `n + v`, with `K = 3`. A leaf
has a single neighbour, so it lies in the block of its parent and is that parent's partner;
hence two adjacent original vertices lie in different blocks. Conversely, the blocks of a proper
3-coloring, each vertex taken together with its leaf, induce perfect matchings. The target
instance is emitted with bounded loops over unary counters.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT16] PARTITION INTO PERFECT MATCHINGS.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings

section Helpers

open ComplexityTheory BitstringEncoding Computability Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Bits := List Bool

/-! ### The leaf gadget -/

private def leaves (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun v => (v, n + v)

private abbrev attach (i : PartitionIntoPerfectMatchingsInstance) :
    PartitionIntoPerfectMatchingsInstance :=
  (i.1 + i.1, i.2.1 ++ leaves i.1, i.2.2)

private theorem mem_leaves (n u v : ℕ) :
    (u, v) ∈ leaves n ↔ u < n ∧ v = n + u := by
  simp [leaves, List.mem_map, Prod.mk.injEq, eq_comm]

private theorem attach_old_old (i : PartitionIntoPerfectMatchingsInstance)
    (u v : Fin i.1) :
    (Graph (attach i)).Adj (u.castAdd i.1) (v.castAdd i.1) ↔ (Graph i).Adj u v := by
  have hne : u.castAdd i.1 ≠ v.castAdd i.1 ↔ u ≠ v := by
    constructor
    · intro h he
      subst v
      exact h rfl
    · intro h he
      apply h
      exact Fin.ext (congrArg (fun w : Fin (i.1 + i.1) => w.val) he)
  simp only [Graph, attach, edgeGraph, SimpleGraph.fromRel_adj, hne,
    Fin.val_castAdd, List.mem_append, mem_leaves]
  have hu := u.isLt
  have hv := v.isLt
  constructor
  · rintro ⟨hne, (h | h) | (h | h)⟩
    · exact ⟨hne, Or.inl h⟩
    · omega
    · exact ⟨hne, Or.inr h⟩
    · omega
  · rintro ⟨hne, h⟩
    exact ⟨hne, h.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))⟩

private theorem attach_old_leaf (i : PartitionIntoPerfectMatchingsInstance)
    (hb : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) (u v : Fin i.1) :
    (Graph (attach i)).Adj (u.castAdd i.1) (v.natAdd i.1) ↔ u = v := by
  simp only [Graph, attach, edgeGraph, SimpleGraph.fromRel_adj, Fin.val_castAdd,
    Fin.val_natAdd, List.mem_append, mem_leaves]
  have hu := u.isLt
  have hv := v.isLt
  have hne : u.castAdd i.1 ≠ v.natAdd i.1 := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  constructor
  · rintro ⟨_, (h | h) | (h | h)⟩
    · have := hb _ h
      omega
    · apply Fin.ext
      omega
    · have := hb _ h
      omega
    · omega
  · rintro rfl
    exact ⟨hne, Or.inl (Or.inr ⟨hu, rfl⟩)⟩

private theorem attach_leaf_old (i : PartitionIntoPerfectMatchingsInstance)
    (hb : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) (u v : Fin i.1) :
    (Graph (attach i)).Adj (u.natAdd i.1) (v.castAdd i.1) ↔ u = v := by
  rw [SimpleGraph.adj_comm, attach_old_leaf i hb, eq_comm]

private theorem attach_leaf_leaf (i : PartitionIntoPerfectMatchingsInstance)
    (hb : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) (u v : Fin i.1) :
    ¬ (Graph (attach i)).Adj (u.natAdd i.1) (v.natAdd i.1) := by
  simp only [Graph, attach, edgeGraph, SimpleGraph.fromRel_adj, Fin.val_natAdd,
    List.mem_append, mem_leaves]
  rintro ⟨_, (h | h) | (h | h)⟩
  · have := hb _ h
    omega
  · omega
  · have := hb _ h
    omega
  · omega

private theorem attach_feasible (i : PartitionIntoPerfectMatchingsInstance)
    (hb : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) :
    PartitionIntoPerfectMatchingsFeasible (attach i) ↔ (Graph i).Colorable i.2.2 := by
  constructor
  · rintro ⟨k, hk, c, hc⟩
    have same (u : Fin i.1) : c (u.natAdd i.1) = c (u.castAdd i.1) := by
      obtain ⟨w, hw, _⟩ := hc (c (u.natAdd i.1)) (v := u.natAdd i.1) rfl
      have ha := hw.adj_sub
      have hm := hw.snd_mem
      simp only [SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hm
      induction w using Fin.addCases with
      | left w =>
        have h := (attach_leaf_old i hb u w).1 ha
        subst w
        exact hm.symm
      | right w => exact False.elim (attach_leaf_leaf i hb u w ha)
    have proper : ∀ u v : Fin i.1, (Graph i).Adj u v →
        c (u.castAdd i.1) ≠ c (v.castAdd i.1) := by
      intro u v huv heq
      obtain ⟨w, _, huniq⟩ := hc (c (u.castAdd i.1)) (v := u.castAdd i.1) rfl
      have hleaf : ((⊤ : (Graph (attach i)).Subgraph).induce
          {x | c x = c (u.castAdd i.1)}).Adj (u.castAdd i.1) (u.natAdd i.1) := by
        simp only [SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj]
        exact ⟨rfl, same u, (attach_old_leaf i hb u u).2 rfl⟩
      have hold : ((⊤ : (Graph (attach i)).Subgraph).induce
          {x | c x = c (u.castAdd i.1)}).Adj (u.castAdd i.1) (v.castAdd i.1) := by
        simp only [SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj]
        exact ⟨rfl, heq.symm, (attach_old_old i u v).2 huv⟩
      have he : v.castAdd i.1 = u.natAdd i.1 := (huniq _ hold).trans (huniq _ hleaf).symm
      have := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have hv := v.isLt
      omega
    exact (show (Graph i).Colorable k from
      ⟨.mk (fun u => c (u.castAdd i.1)) (fun h => proper _ _ h)⟩).mono hk
  · rintro ⟨c⟩
    let d : Fin (i.1 + i.1) → Fin i.2.2 := Fin.addCases c c
    refine ⟨i.2.2, le_rfl, d, fun j v hv => ?_⟩
    simp only [SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hv
    induction v using Fin.addCases with
    | left v =>
      simp only [d, Fin.addCases_left] at hv
      refine ⟨v.natAdd i.1, ?_, fun w hw => ?_⟩
      · change d (v.castAdd i.1) = j ∧ d (v.natAdd i.1) = j ∧
          (Graph (attach i)).Adj (v.castAdd i.1) (v.natAdd i.1)
        simpa only [d, Fin.addCases_left, Fin.addCases_right] using
          And.intro hv (And.intro hv ((attach_old_leaf i hb v v).2 rfl))
      · have ha := hw.adj_sub
        have hm := hw.snd_mem
        simp only [SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hm
        induction w using Fin.addCases with
        | left w =>
          have hne := c.valid ((attach_old_old i v w).1 ha)
          exact False.elim (hne (by simpa [d] using hv.trans hm.symm))
        | right w =>
          have h := (attach_old_leaf i hb v w).1 ha
          subst w
          rfl
    | right v =>
      simp only [d, Fin.addCases_right] at hv
      refine ⟨v.castAdd i.1, ?_, fun w hw => ?_⟩
      · change d (v.natAdd i.1) = j ∧ d (v.castAdd i.1) = j ∧
          (Graph (attach i)).Adj (v.natAdd i.1) (v.castAdd i.1)
        simpa only [d, Fin.addCases_left, Fin.addCases_right] using
          And.intro hv (And.intro hv ((attach_leaf_old i hb v v).2 rfl))
      · have ha := hw.adj_sub
        induction w using Fin.addCases with
        | left w =>
          have h := (attach_leaf_old i hb v w).1 ha
          subst w
          rfl
        | right w => exact False.elim (attach_leaf_leaf i hb v w ha)

/-! ### The target instance -/

private def adj (es : List (ℕ × ℕ)) (u v : ℕ) : Bool := decide ((u, v) ∈ es ∨ (v, u) ∈ es)

private def edges (n : ℕ) (es : List (ℕ × ℕ)) :=
  (List.range n).flatMap fun v =>
    ((List.range v).filter fun u => adj es u v).map fun u => (u, v)

private theorem mem_edges (n u v : ℕ) (es : List (ℕ × ℕ)) :
    (u, v) ∈ edges n es ↔ v < n ∧ u < v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es) := by
  simp [edges, adj, and_assoc]

private theorem nodup_edges (n : ℕ) (es : List (ℕ × ℕ)) : (edges n es).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_, List.nodup_range.imp ?_⟩
  · intro i _
    exact (List.nodup_range.filter _).map (fun a b h => (Prod.mk.inj h).1)
  · intro i j hij
    apply List.disjoint_left.mpr
    rintro ⟨u, v⟩ hi hj
    obtain ⟨_, _, hi⟩ := List.mem_map.mp hi
    obtain ⟨_, _, hj⟩ := List.mem_map.mp hj
    exact hij (congrArg Prod.snd (hi.trans hj.symm))

private abbrev base (n : ℕ) (es : List (ℕ × ℕ)) : PartitionIntoPerfectMatchingsInstance :=
  (n, edges n es, 3)

private abbrev target (n : ℕ) (es : List (ℕ × ℕ)) : PartitionIntoPerfectMatchingsInstance :=
  attach (base n es)

private theorem graph_base (n : ℕ) (es : List (ℕ × ℕ)) :
    Graph (base n es) = edgeGraph n es := by
  change edgeGraph n (edges n es) = edgeGraph n es
  ext u v
  simp only [edgeGraph, SimpleGraph.fromRel_adj, mem_edges]
  constructor
  · rintro ⟨hne, ⟨-, -, h⟩ | ⟨-, -, h⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, h.symm⟩
  · rintro ⟨hne, h⟩
    have h' : (u : ℕ) ≠ v := fun e => hne (Fin.ext e)
    rcases lt_or_gt_of_ne h' with hl | hl
    · exact ⟨hne, Or.inl ⟨v.isLt, hl, h⟩⟩
    · exact ⟨hne, Or.inr ⟨u.isLt, hl, h.symm⟩⟩

private theorem wellFormed_target (n : ℕ) (es : List (ℕ × ℕ)) (hn : 2 ≤ n) :
    WellFormed (target n es) := by
  change ((edges n es ++ leaves n).Nodup ∧
    ∀ e ∈ edges n es ++ leaves n, e.1 < n + n ∧ e.2 < n + n ∧
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ edges n es ++ leaves n) ∧ 0 < 3 ∧ 3 ≤ n + n
  have hl : (leaves n).Nodup := by
    apply (List.nodup_range (n := n)).map
    intro u v h
    exact (Prod.mk.inj h).1
  have hd : ∀ a ∈ edges n es, ∀ b ∈ leaves n, a ≠ b := by
    rintro ⟨u, v⟩ ha b hb heq
    subst heq
    obtain ⟨hv, huv, -⟩ := (mem_edges n u v es).1 ha
    obtain ⟨-, h⟩ := (mem_leaves n u v).1 hb
    omega
  refine ⟨⟨List.nodup_append.2 ⟨nodup_edges n es, hl, hd⟩, ?_⟩, by omega, by omega⟩
  rintro ⟨u, v⟩ h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨hv, huv, -⟩ := (mem_edges n u v es).1 h
    refine ⟨by omega, by omega, by omega, fun h' => ?_⟩
    rcases List.mem_append.1 h' with h' | h'
    · obtain ⟨-, h₁, -⟩ := (mem_edges n v u es).1 h'
      omega
    · obtain ⟨h₀, h₁⟩ := (mem_leaves n v u).1 h'
      omega
  · obtain ⟨hu, hv⟩ := (mem_leaves n u v).1 h
    refine ⟨by omega, by omega, by omega, fun h' => ?_⟩
    rcases List.mem_append.1 h' with h' | h'
    · obtain ⟨h₁, h₂, -⟩ := (mem_edges n v u es).1 h'
      omega
    · obtain ⟨h₀, h₁⟩ := (mem_leaves n v u).1 h'
      omega

private theorem dec_target (n : ℕ) (es : List (ℕ × ℕ)) (hn : 2 ≤ n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    partitionIntoPerfectMatchingsDec (bitEncode (target n es)) = col3Dec (encodeE n es) := by
  classical
  have hbe : ∀ e ∈ (base n es).2.1, e.1 < (base n es).1 ∧ e.2 < (base n es).1 := by
    rintro ⟨u, v⟩ he
    obtain ⟨hv, huv, -⟩ := (mem_edges n u v es).1 he
    exact ⟨by change u < n; omega, hv⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hb]
  simp only [partitionIntoPerfectMatchingsDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [attach_feasible _ hbe, graph_base]
  exact and_iff_right (wellFormed_target n es hn)

/-! ### Polynomial-time loops -/

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyIter {f : Bits → Bits} (hf : IsPolyTime f) (c : ℕ)
    (h : ∀ x, (f x).length ≤ x.length + c) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) :=
  IsPolyTime.iterate hf (3 * c) fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := h x
    omega

-- Delete one bit of the reserve for each bit emitted.
private def trim (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trim_run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
    afterFrame (trim^[k] (delimit a ++ b)) = b.drop a.length := by
  induction a generalizing b k with
  | nil =>
    rw [iterate_fixed (show trim (delimit [] ++ b) = delimit [] ++ b by simp [trim])]
    simp
  | cons x a ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [iterate_succ_apply, show trim (delimit (x :: a) ++ b) = delimit a ++ b.tail by
        simp [trim], ih _ _ (by simpa using hk)]
      simp

private theorem polyDrop {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have ht : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := polyIter ht 1 fun s => by
    have := length_frames s
    unfold trim
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail]
    omega
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 2 with x
  exact (trim_run _ _ _ (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

private def unary (i : ℕ) : Bits := List.replicate i false

private def collect (f : Bits → Bits) (n : ℕ) (x : Bits) : Bits :=
  (List.range n).flatMap fun i => f (delimit (unary i) ++ x)

-- The state stores a unary countdown, the unchanged context, a reserve and the output.
private def state (c x p a : Bits) : Bits := delimit c ++ (delimit x ++ (delimit p ++ a))

private def step (f : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let x := firstFrame (afterFrame s)
  let p := firstFrame (afterFrame (afterFrame s))
  let a := afterFrame (afterFrame (afterFrame s))
  let y := f (delimit c.tail ++ x)
  if c.isEmpty then s else
    if decide (y.length ≤ p.length) then state c.tail x (p.drop y.length) (y ++ a) else s

private theorem polyStep {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hc := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hy := (polyPack hc hx).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyIte ((polyPair hp hy).comp polyLengthLe)
      (polyPack hc (polyPack hx (polyPack (polyDrop hy hp) (polyAppend hy ha)))) polyId)

private theorem length_step (f : Bits → Bits) (s : Bits) :
    (step f s).length ≤ s.length + 3 := by
  have := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  simp only [step, decide_eq_true_eq]
  split
  · omega
  split
  · simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem step_run (f : Bits → Bits) (x : Bits) (m : ℕ) (n k : ℕ) (p a : Bits)
    (hf : ∀ i < n, (f (delimit (unary i) ++ x)).length ≤ m)
    (hp : n * m ≤ p.length) (hk : n ≤ k) :
    output ((step f)^[k] (state (unary n) x p a)) = collect f n x ++ a := by
  induction n generalizing k p a with
  | zero =>
    rw [iterate_fixed (show step f (state (unary 0) x p a) = state (unary 0) x p a by
      simp [step, state, unary])]
    simp [output, state, collect]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      let y := f (delimit (unary n) ++ x)
      have hy : y.length ≤ m := hf n (by omega)
      rw [Nat.succ_mul] at hp
      have h : y.length ≤ p.length := by omega
      have hs : step f (state (unary (n + 1)) x p a) =
          state (unary n) x (p.drop y.length) (y ++ a) := by
        rw [show unary (n + 1) = false :: unary n from List.replicate_succ]
        simp [step, state, ← show y = f (delimit (unary n) ++ x) from rfl, h]
      rw [iterate_succ_apply, hs, ih _ _ _ (fun i hi => hf i (by omega))
        (by rw [List.length_drop]; omega) (by omega)]
      simp [collect, List.range_succ, y]

private theorem polyCollect {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => collect f (firstFrame s).length (afterFrame s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let r := Polynomial.X * q.comp (Polynomial.X + 1)
  have hu : IsPolyTime (fun x : Bits => unary x.length) := by
    simpa [unary] using polySize Polynomial.X
  have hinit := polyPack (polyFirstFrame.comp hu)
    (polyPack polyAfterFrame (polyPack (polySize r) (polyConst [])))
  have hi := polyIter (polyStep hf) 3 (length_step f)
  convert (hinit.comp hi).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    using 2 with s
  symm
  have hs := length_frames s
  refine (step_run f (afterFrame s) (q.eval (s.length + 1)) (firstFrame s).length
    _ (unary (r.eval s.length)) [] ?_ ?_ ?_).trans (List.append_nil _)
  · intro i hi
    apply (hq _).trans
    apply TM2Composition.eval_mono
    simp only [List.length_append, length_delimit, unary, List.length_replicate]
    omega
  · simp only [unary, List.length_replicate, r, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp only [length_bitEncode_bits, List.length_append, length_delimit, unary,
      List.length_replicate, comp_apply]
    omega

private theorem polyNumber : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

/-! ### Reading the unary graph format -/

-- Reframe the unary graph as a count followed by a list of pairs of unary words.
private def readBit : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [true, false])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

private def readGraph := scan readBit (fun _ => [])

private def rawPair (e : ℕ × ℕ) : Bits := delimit (unary e.1) ++ unary e.2

private def rawEdges (es : List (ℕ × ℕ)) : Bits := ((es.map rawPair).map delimit).flatten

private theorem readSecond (v : ℕ) (r : Bits) :
    readGraph (some true) (List.replicate v true ++ false :: r) =
      delimit (unary v) ++ readGraph (some false) r := by
  induction v with
  | zero => rfl
  | succ v ih =>
    unfold readGraph unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem readPair (u v : ℕ) (r : Bits) :
    readGraph (some false) (List.replicate u true ++ false ::
      (List.replicate v true ++ false :: r)) =
      delimit (rawPair (u, v)) ++ readGraph (some false) r := by
  induction u with
  | zero => exact congrArg (fun l => true :: false :: l) (readSecond v r)
  | succ u ih =>
    unfold readGraph rawPair unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem read_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readGraph none (encodeE n es) = delimit (unary n) ++ rawEdges es := by
  induction n with
  | zero =>
    suffices h : readGraph (some false) (es.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
        rawEdges es from congrArg (false :: ·) h
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [readPair, ih]
      rfl
  | succ n ih =>
    unfold encodeE readGraph unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

/-! ### Emitting the target instance -/

private def equalSize (x y : Bits) : Bool :=
  decide (x.length ≤ y.length) && decide (y.length ≤ x.length)

private theorem polyEqualSize {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => equalSize (a s) (b s)) :=
  IsPolyTime.combine Bool.and ((polyPair hb ha).comp polyLengthLe)
    ((polyPair ha hb).comp polyLengthLe)

private def sameEdge (c b : Bits) : Bool :=
  (equalSize (firstFrame c) (firstFrame b) && equalSize (afterFrame c) (afterFrame b)) ||
  (equalSize (firstFrame c) (afterFrame b) && equalSize (afterFrame c) (firstFrame b))

private theorem polySameEdge :
    IsPolyTime (fun s => sameEdge (firstFrame s) (afterFrame s)) := by
  have hu := polyFirstFrame.comp polyFirstFrame
  have hv := polyFirstFrame.comp polyAfterFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and (polyEqualSize hu ha) (polyEqualSize hv hb))
    (IsPolyTime.combine Bool.and (polyEqualSize hu hb) (polyEqualSize hv ha))

private theorem hasEdge (u v : ℕ) (es : List (ℕ × ℕ)) :
    anyF sameEdge (rawPair (u, v)) (rawEdges es) = adj es u v := by
  rw [Bool.eq_iff_iff, adj, decide_eq_true_iff]
  simp only [anyF, rawEdges, undelimitBlocks_flatten_delimit, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨b, ⟨⟨i, j⟩, he, rfl⟩, h⟩
    simp only [sameEdge, rawPair, firstFrame_delimit, afterFrame_delimit, equalSize, unary,
      List.length_replicate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · left
      rwa [show u = i by omega, show v = j by omega]
    · right
      rwa [show v = i by omega, show u = j by omega]
  · rintro (h | h)
    · exact ⟨_, ⟨_, h, rfl⟩, by simp [sameEdge, equalSize]⟩
    · exact ⟨_, ⟨_, h, rfl⟩, by simp [sameEdge, rawPair, equalSize]⟩

-- For each upper endpoint v, consider exactly the lower endpoints u < v.
private def emit (s : Bits) : Bits :=
  let u := firstFrame s
  let v := firstFrame (afterFrame s)
  let es := afterFrame (afterFrame s)
  if anyF sameEdge (delimit u ++ v) es then
    delimit (delimit (bitEncode u.length) ++ bitEncode v.length)
  else []

private def row (s : Bits) := collect emit (firstFrame s).length s

private theorem emit_eq (u v : ℕ) (es : List (ℕ × ℕ)) :
    emit (delimit (unary u) ++ (delimit (unary v) ++ rawEdges es)) =
      if adj es u v then delimit (bitEncode (u, v)) else [] := by
  have h := hasEdge u v es
  unfold rawPair at h
  simp only [emit, firstFrame_delimit, afterFrame_delimit, h,
    show ∀ i, (unary i).length = i from fun i => List.length_replicate]
  rfl

private theorem row_eq (v : ℕ) (es : List (ℕ × ℕ)) :
    row (delimit (unary v) ++ rawEdges es) =
      bitEncode (((List.range v).filter fun u => adj es u v).map fun u => (u, v)) := by
  rw [row, firstFrame_delimit, show (unary v).length = v from List.length_replicate, collect]
  generalize List.range v = us
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.flatMap_cons, emit_eq, ih, List.filter_cons]
    split <;> rfl

private theorem encode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change (((xs ++ ys).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl


private theorem length_unary (i : ℕ) : (unary i).length = i := List.length_replicate

private theorem collect_encode {α : Type} [BitstringEncoding α] (f : Bits → Bits) (g : ℕ → α)
    (m : ℕ) (ctx : Bits) (hf : ∀ i, f (delimit (unary i) ++ ctx) = delimit (bitEncode (g i))) :
    collect f m ctx = bitEncode ((List.range m).map g) := by
  unfold collect
  generalize List.range m = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, hf, ih, List.map_cons]
    rfl

-- The input is `v`, `n` (both unary) and the raw edges; the output is the leaf edge `(v, n + v)`.
private def pend (t : Bits) : Bits :=
  delimit (delimit (bitEncode (firstFrame t).length) ++
    bitEncode (firstFrame (afterFrame t) ++ firstFrame t).length)

private theorem pend_eq (v n : ℕ) (es : List (ℕ × ℕ)) :
    pend (delimit (unary v) ++ (delimit (unary n) ++ rawEdges es)) =
      delimit (bitEncode (v, n + v)) := by
  simp only [pend, firstFrame_delimit, afterFrame_delimit, List.length_append, length_unary]
  rfl

private def convertGraph (s : Bits) : Bits :=
  delimit (bitEncode (firstFrame s ++ firstFrame s).length) ++
    (delimit (collect row (firstFrame s).length (afterFrame s) ++
      collect pend (firstFrame s).length s) ++ bitEncode (3 : ℕ))

private theorem polyConvert : IsPolyTime convertGraph := by
  have hu := polyFirstFrame
  have hv := polyAfterFrame.comp polyFirstFrame
  have he : IsPolyTime emit :=
    polyIte (polyAnyF polySameEdge (polyPack hu hv) (polyAfterFrame.comp polyAfterFrame))
      ((polyPack (hu.comp polyNumber) (hv.comp polyNumber)).comp polyDelimit) (polyConst [])
  have hr : IsPolyTime row := by
    unfold row
    simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hu polyId).comp (polyCollect he)
  have hp : IsPolyTime pend :=
    (polyPack (hu.comp polyNumber) ((polyAppend hv hu).comp polyNumber)).comp polyDelimit
  have hpc : IsPolyTime fun s => collect pend (firstFrame s).length s := by
    simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hu polyId).comp (polyCollect hp)
  exact polyPack ((polyAppend hu hu).comp polyNumber)
    (polyPack (polyAppend (polyCollect hr) hpc) (polyConst _))

private theorem convert_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    convertGraph (delimit (unary n) ++ rawEdges es) = bitEncode (target n es) := by
  have h : collect row n (rawEdges es) = bitEncode (edges n es) := by
    unfold collect edges
    generalize List.range n = vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons, row_eq, ih, List.flatMap_cons]
      exact (encode_append _ _).symm
  have hp : collect pend n (delimit (unary n) ++ rawEdges es) = bitEncode (leaves n) :=
    collect_encode _ _ _ _ fun v => pend_eq v n es
  rw [convertGraph, firstFrame_delimit, afterFrame_delimit, List.length_append, length_unary, h,
    hp, ← encode_append]
  rfl

/-! ### The reduction -/

private def reduce (x : Bits) : Bits := convertGraph (readGraph none (reduceCol x))

private theorem polyReduce : IsPolyTime reduce :=
  isPolyTime_reduceCol.comp ((polyScan readBit (fun _ => []) none).comp polyConvert)

private theorem reduce_encodeE (x : Bits) (n : ℕ) (es : List (ℕ × ℕ))
    (h : reduceCol x = encodeE n es) : reduce x = bitEncode (target n es) := by
  rw [reduce, h, read_encodeE, convert_eq]

private theorem reduce_correct (x : Bits) :
    Cslib.CookLevin.satDec x = partitionIntoPerfectMatchingsDec (reduce x) := by
  rw [satDec_eq_col3Dec_reduceCol]
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    have hx : reduceCol x = encodeE (colSt φ).next (colSt φ).em.reverse := by
      simp only [reduceCol, hd, toCol]
    have h3 := (colGood_colSt φ).three_le
    rw [reduce_encodeE x _ _ hx, hx]
    refine (dec_target _ _ (by omega) fun e he => ?_).symm
    have h := (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)
    exact ⟨h.1, h.2.1⟩
  | none =>
    have hx : reduceCol x = encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by
      simp only [reduceCol, hd, noCol]
    rw [reduce_encodeE x _ _ hx, hx]
    exact (dec_target _ _ (by omega) (by decide)).symm

end Helpers

/-- **SAT reduces to PARTITION INTO PERFECT MATCHINGS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT16]; Schaefer (1978). -/
public theorem satDec_polyManyOneRed_partitionIntoPerfectMatchings :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoPerfectMatchingsDec
    := ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings
