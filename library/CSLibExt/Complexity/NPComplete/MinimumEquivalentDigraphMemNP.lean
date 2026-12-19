/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import Cslib.Foundations.Data.List.IsChainFromTo
public import MathlibExt.Computability.TuringMachine.Composition

/-!
# MINIMUM EQUIVALENT DIGRAPH belongs to NP

A certificate for an instance `(n, E, K)` is a list `F` of kept arcs and, for each arc `(a, b)` of
`E` in order, a list `W` of vertices: a walk along `F` from `a` to `b`. The walk starts at `a`,
and in `W` followed by `b` each vertex either repeats or is joined to the next one by an arc of
`F`. The check `check i c` asks that the arcs of `E` are distinct and have distinct endpoints
below `n`, that every kept arc is an arc of `E`, that at most `K` arcs are kept, and that every arc
has its walk. Vertices are only compared, never enumerated, so the certificate stays short when
`n` is large.

* `check_sound`: the arcs of `E` that a passing certificate keeps form a sublist of `E` with at
  most `K` arcs and the same reachability: each arc of `E` is replaced by its walk, and a walk
  from a vertex below `n` along arcs with endpoints below `n` shortens to a path without repeated
  vertices (`List.IsChainFromTo.exists_nodup`), which has at most `n` vertices.
* `check_complete`: a well-formed feasible instance passes the certificate of a feasible sublist
  and, for each arc, a path along it without repeated vertices, which has at most `|E| + 1`
  vertices; such a certificate has at most `64 (|x| + 1)³` bits on an encoding `x`
  (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq`
  relates it to `check`. Kept arcs are matched against the arcs of the instance, and the steps
  of the walks against the kept arcs, by their decoded values (`pairEqRaw`). The distinctness of
  the arcs is tested on their canonical codes, which a finite-state scan writes (`scan_arc`),
  with the frame multiplicity check of `Cslib.Complexity.PolynomialEncoding.FrameCount`
  (`countCheck_canonArcs`).
* `minimumEquivalentDigraph_mem_NP`: MINIMUM EQUIVALENT DIGRAPH belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Reachability along chains -/

/-- The arcs of `E`, read as a relation on vertices. -/
abbrev Arc (E : List (ℕ × ℕ)) (a b : ℕ) : Prop := DAdj E a b = true

/-- Adjacency along the given list of arcs is membership of the ordered pair. -/
theorem arc_iff {E : List (ℕ × ℕ)} {a b : ℕ} : Arc E a b ↔ (a, b) ∈ E := by
  simp [Arc, DAdj]

/-- Bounded reachability from `u` to `v` is a chain from `u` to `v` along the arcs with at most
`n + 1` vertices. -/
private theorem reachable_iff {n : ℕ} {E : List (ℕ × ℕ)} {u v : ℕ} :
    Reachable n E u v ↔
      ∃ path : List ℕ, path.length ≤ n + 1 ∧ path.IsChainFromTo (Arc E) u v := by
  constructor
  · rintro ⟨path, hlen, hne, hu, hv, hstep⟩
    have hpos : 0 < path.length := List.length_pos_iff.mpr hne
    refine ⟨path, hlen, ⟨?_, hne, ?_, ?_⟩⟩
    · rw [List.isChain_iff_getElem]
      intro j hj
      have := hstep j hj
      simpa [List.getD_eq_getElem?_getD, hj, Nat.lt_of_succ_lt hj] using this
    · rw [List.head_eq_getElem]
      simpa [List.getD_eq_getElem?_getD, hpos] using hu
    · rw [List.getLast_eq_getElem]
      simpa [List.getD_eq_getElem?_getD, hpos] using hv
  · rintro ⟨path, hlen, hc⟩
    have hpos : 0 < path.length := List.length_pos_iff.mpr hc.ne_nil
    refine ⟨path, hlen, hc.ne_nil, ?_, ?_, ?_⟩
    · have := hc.getElem_zero
      simpa [List.getD_eq_getElem?_getD, hpos] using this
    · have := hc.getElem_length_sub_one
      simpa [List.getD_eq_getElem?_getD, hpos] using this
    · intro j hj
      have := List.isChain_iff_getElem.mp hc.isChain j hj
      simpa [List.getD_eq_getElem?_getD, hj, Nat.lt_of_succ_lt hj] using this

/-- Every vertex of a chain from `u` along the arcs of `F` is `u` or the head of an arc. -/
private theorem mem_chain {F : List (ℕ × ℕ)} {c : List ℕ} {u v : ℕ}
    (hc : c.IsChainFromTo (Arc F) u v) : ∀ x ∈ c, x = u ∨ x ∈ F.map Prod.snd := by
  refine hc.isChain.induction (fun x => x = u ∨ x ∈ F.map Prod.snd) c ?_ ?_
  · intro x y hxy _
    exact Or.inr (List.mem_map.mpr ⟨(x, y), arc_iff.mp hxy, rfl⟩)
  · intro _
    exact Or.inl hc.head_eq

/-- A chain along the arcs of `F` without repeated vertices has at most `|F| + 1` vertices. -/
private theorem length_le_of_nodup {F : List (ℕ × ℕ)} {c : List ℕ} {u v : ℕ}
    (hc : c.IsChainFromTo (Arc F) u v) (hnd : c.Nodup) : c.length ≤ F.length + 1 := by
  have hsub : c ⊆ u :: F.map Prod.snd := fun x hx => by
    rcases mem_chain hc x hx with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ h
  simpa using (hnd.subperm hsub).length_le

/-- The vertices of a chain from `u < n` along arcs with endpoints below `n` are below `n`. -/
theorem lt_of_mem_chain {n : ℕ} {F : List (ℕ × ℕ)} (hF : ∀ e ∈ F, e.1 < n ∧ e.2 < n)
    {c : List ℕ} {u v : ℕ} (hc : c.IsChainFromTo (Arc F) u v) (hu : u < n) :
    ∀ x ∈ c, x < n := by
  intro x hx
  rcases mem_chain hc x hx with rfl | h
  · exact hu
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact (hF e he).2

/-- **Shortening.** Along arcs with endpoints below `n`, a vertex reachable from `u < n` is
reachable within `n` steps. -/
private theorem reachable_of_reflTransGen {n : ℕ} {F : List (ℕ × ℕ)}
    (hF : ∀ e ∈ F, e.1 < n ∧ e.2 < n) {u v : ℕ} (hu : u < n)
    (h : Relation.ReflTransGen (Arc F) u v) : Reachable n F u v := by
  obtain ⟨l, hne, hl, hhead, hlast⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen h
  obtain ⟨c, hc, hnd⟩ :=
    (⟨hl, hne, hhead, hlast⟩ : l.IsChainFromTo (Arc F) u v).exists_nodup
  refine reachable_iff.mpr ⟨c, ?_, hc⟩
  have hsub : c.toFinset ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.mpr (lt_of_mem_chain hF hc hu x (List.mem_toFinset.mp hx))
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at this
  omega

/-! ### Walks along the kept arcs -/

/-- A step of a walk along `F`: stay, or follow an arc of `F`. -/
def stepOk (F : List (ℕ × ℕ)) (x y : ℕ) : Bool := decide (x = y) || DAdj F x y

/-- `W` is a walk along `F` from the tail of the arc `e` to its head: `W` starts at the tail,
each vertex of `W` steps to the next one, and the last one steps to the head. -/
def walkOk (F : List (ℕ × ℕ)) (e : ℕ × ℕ) (W : List ℕ) : Bool :=
  decide (W.headD 0 = e.1) && (decide (W.length = (W.tail ++ [e.2]).length) &&
    (W.zip (W.tail ++ [e.2])).all fun p => stepOk F p.1 p.2)

/-- A nonempty list of vertices whose steps, with `b` after its last vertex, all pass joins its
first vertex to `b` along the arcs of `F`. -/
private theorem reflTransGen_of_steps {F : List (ℕ × ℕ)} :
    ∀ (W : List ℕ) (b : ℕ), W ≠ [] →
      ((W.zip (W.tail ++ [b])).all fun p => stepOk F p.1 p.2) = true →
        Relation.ReflTransGen (Arc F) (W.headD 0) b
  | [], _, h, _ => absurd rfl h
  | [w], b, _, h => by
    simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.all_cons, List.all_nil, Bool.and_true, stepOk, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact .refl
    · exact .single h
  | w :: w' :: W, b, _, h => by
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true] at h
    have ih := reflTransGen_of_steps (w' :: W) b (List.cons_ne_nil _ _) (by simpa using h.2)
    simp only [List.headD_cons] at ih ⊢
    simp only [stepOk, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h.1 with rfl | h₁
    · exact ih
    · exact .head h₁ ih

/-- A passing walk joins the tail of its arc to the head. -/
theorem walkOk_reflTransGen {F : List (ℕ × ℕ)} {e : ℕ × ℕ} {W : List ℕ}
    (h : walkOk F e W = true) : Relation.ReflTransGen (Arc F) e.1 e.2 := by
  simp only [walkOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hhead, hlen, hall⟩ := h
  have hne : W ≠ [] := by
    rintro rfl
    simp at hlen
  rw [← hhead]
  exact reflTransGen_of_steps W e.2 hne hall

/-- The steps of a chain along the arcs of `F` to `b`, followed by `b`, pass. -/
private theorem steps_of_chain {F : List (ℕ × ℕ)} {b : ℕ} :
    ∀ {c : List ℕ} {a : ℕ}, c.IsChainFromTo (Arc F) a b →
      ((c.zip (c.tail ++ [b])).all fun p => stepOk F p.1 p.2) = true
  | [], _, hc => absurd rfl hc.ne_nil
  | [x], a, hc => by
    have hx : x = b := hc.getLast_eq
    simp [stepOk, hx]
  | x :: y :: c, a, hc => by
    have h₁ : Arc F x y := (List.isChain_cons_cons.mp hc.isChain).1
    have ih := steps_of_chain hc.of_cons_cons
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true]
    refine ⟨?_, by simpa using ih⟩
    simp only [stepOk, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr h₁

/-- A chain along the arcs of `F` from the tail of an arc `e` to its head passes as the walk of
`e` along `F`. -/
theorem walkOk_of_chain {F : List (ℕ × ℕ)} {e : ℕ × ℕ} {c : List ℕ}
    (hc : c.IsChainFromTo (Arc F) e.1 e.2) : walkOk F e c = true := by
  have hne := hc.ne_nil
  obtain ⟨x, c', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx : x = e.1 := hc.head_eq
  simp only [walkOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by simp [hx], by simp, steps_of_chain hc⟩

/-! ### The check on decoded instances -/

/-- The certificate: a list of pairs of natural numbers (the kept arcs) and a list of lists of
natural numbers, which `check` reads as one walk along the kept arcs for each arc of the
instance, in order. -/
private abbrev Certificate := List (ℕ × ℕ) × List (List ℕ)

/-- An arc with distinct endpoints below `n`. -/
def arcOk (n : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : MinimumEquivalentDigraphInstance) (c : Certificate) : Bool :=
  i.2.1.all (arcOk i.1) && decide i.2.1.Nodup && c.1.all (fun f => DAdj i.2.1 f.1 f.2) &&
    !decide (i.2.2 < c.1.length) &&
      (decide (i.2.1.length = c.2.length) && (i.2.1.zip c.2).all fun p => walkOk c.1 p.1 p.2)

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : MinimumEquivalentDigraphInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MinimumEquivalentDigraphFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨F', Ws⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨⟨harcs, hnd⟩, hsub⟩, hK⟩, hlen, hwalks⟩ := h
  have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he => by
    simpa [arcOk, and_assoc] using harcs e he
  have hF'E : ∀ f ∈ F', f ∈ E := fun f hf => arc_iff.mp (hsub f hf)
  -- The kept arcs, in the order of `E`.
  set F := E.filter fun e => F'.contains e with hFdef
  have hmemF : ∀ e, e ∈ F ↔ e ∈ F' := by
    intro e
    simp only [hFdef, List.mem_filter, List.contains_iff_mem]
    exact ⟨fun h => h.2, fun h => ⟨hF'E e h, h⟩⟩
  have harcF : Arc F = Arc F' := by
    funext x y
    exact propext (by rw [arc_iff, arc_iff, hmemF])
  have hFn : ∀ e ∈ F, e.1 < n ∧ e.2 < n := fun e he =>
    ⟨(hE e (List.mem_filter.mp he).1).1, (hE e (List.mem_filter.mp he).1).2.1⟩
  refine ⟨⟨hnd, hE⟩, F, List.filter_sublist, ?_, ?_⟩
  · have hFlen : F.length ≤ F'.length :=
      ((hnd.filter _).subperm fun e he => (hmemF e).mp he).length_le
    dsimp only
    omega
  · intro u hu v hv
    dsimp only at hu hv ⊢
    constructor
    · intro hr
      obtain ⟨path, -, hc⟩ := reachable_iff.mp hr
      refine reachable_of_reflTransGen hFn hu ?_
      have hstep : ∀ x y, Arc E x y → Relation.ReflTransGen (Arc F) x y := by
        intro x y hxy
        obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp (arc_iff.mp hxy)
        have hkW : k < Ws.length := hlen ▸ hk
        have hk' : k < (E.zip Ws).length := by simp [List.length_zip, hk, hkW]
        have hz : (E[k], Ws[k]) ∈ E.zip Ws := by
          rw [← List.getElem_zip (h := hk')]
          exact List.getElem_mem hk'
        have := walkOk_reflTransGen (hwalks _ hz)
        rw [hek, ← harcF] at this
        exact this
      exact Relation.ReflTransGen.lift' id (fun x y h => hstep x y h) u v hc.reflTransGen
    · intro hr
      obtain ⟨path, hlen', hc⟩ := reachable_iff.mp hr
      refine reachable_iff.mpr ⟨path, hlen', ⟨hc.isChain.imp fun a b hab => ?_, hc.ne_nil,
        hc.head_eq, hc.getLast_eq⟩⟩
      exact arc_iff.mpr (List.mem_filter.mp (arc_iff.mp hab)).1

/-- **Completeness.** A well-formed feasible instance `(n, E, K)` passes some certificate whose
kept arcs form a sublist of `E` and whose walks, one for each arc of `E`, each list at most
`|E| + 1` vertices, all below `n`. -/
private theorem check_complete {i : MinimumEquivalentDigraphInstance} (hw : WellFormed i)
    (hf : MinimumEquivalentDigraphFeasible i) :
    ∃ c : Certificate, check i c = true ∧ c.1.Sublist i.2.1 ∧ c.2.length = i.2.1.length ∧
      ∀ W ∈ c.2, W.length ≤ i.2.1.length + 1 ∧ ∀ w ∈ W, w < i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hnd, hE⟩ := hw
  obtain ⟨F, hFE, hFK, hreach⟩ := hf
  dsimp only at hnd hE hFE hFK hreach ⊢
  have hF : ∀ e ∈ F, e.1 < n ∧ e.2 < n := fun e he =>
    ⟨(hE e (hFE.subset he)).1, (hE e (hFE.subset he)).2.1⟩
  -- Each arc has a walk along `F` without repeated vertices.
  have hwalk : ∀ e ∈ E, ∃ W : List ℕ, W.IsChainFromTo (Arc F) e.1 e.2 ∧ W.Nodup := by
    intro e he
    have h₁ := (hE e he).1
    have hr : Reachable n E e.1 e.2 := reachable_iff.mpr ⟨[e.1, e.2], by simp; omega,
      List.isChainFromTo_pair_iff.mpr ⟨arc_iff.mpr (by simpa using he), rfl, rfl⟩⟩
    obtain ⟨path, -, hc⟩ := reachable_iff.mp ((hreach e.1 h₁ e.2 (hE e he).2.1).mp hr)
    exact hc.exists_nodup
  choose! g hg using hwalk
  have hzip : E.zip (E.map g) = E.map fun e => (e, g e) := by
    simpa using (List.zip_map' (f := id) (g := g) (l := E))
  refine ⟨(F, E.map g), ?_, hFE, List.length_map _, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, List.length_map, hzip, List.mem_map]
    refine ⟨⟨⟨⟨fun e he => ?_, hnd⟩, fun f hf => arc_iff.mpr (hFE.subset hf)⟩, hFK⟩, trivial,
      ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hE e he
      simp [arcOk, h₁, h₂, h₃]
    · rintro p ⟨e, he, rfl⟩
      exact walkOk_of_chain (hg e he).1
  · intro W hW
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hW
    obtain ⟨hc, hnd'⟩ := hg e he
    exact ⟨(length_le_of_nodup hc hnd').trans (by have := hFE.length_le; omega),
      lt_of_mem_chain hF hc (hE e he).1⟩

/-! ### The check on raw bit strings -/

/-- The raw arcs `k` and `e`, read on `delimit k ++ e`, have the same endpoints as decoded
naturals. -/
def pairEqRaw (k e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame k))

/-- An arc `a`, read on `delimit N ++ a`, has distinct endpoints below `N`. -/
def arcOkRaw (N a : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) < decodeNat N) &&
    decide (decodeNat (afterFrame a) < decodeNat N) &&
      !decide (decodeNat (firstFrame a) = decodeNat (afterFrame a))

/-- A kept arc `f`, read on `delimit E ++ f`, is an arc of `E`. -/
private def memRaw (E f : List Bool) : Bool := anyF pairEqRaw f E

/-- A step from `p` to `q`, read on `delimit F ++ delimit p ++ q`, stays or follows a kept arc. -/
def stepOkRaw (F p q : List Bool) : Bool :=
  decide (decodeNat p = decodeNat q) || anyF pairEqRaw (delimit p ++ q) F

/-- The walk check, read on `delimit F ++ delimit a ++ W`: `W` is a nonempty concatenation of
frames, its first payload and the payload of the first frame of `a` (the tail) have the same
value, and `stepOkRaw F` passes from each payload of `W` to the next one and from the last one
to the bits after the first frame of `a` (the head). -/
def walkOkRaw (F a W : List Bool) : Bool :=
  decide (decodeNat (firstFrame W) = decodeNat (firstFrame a)) &&
    all2 stepOkRaw F W (afterFrame W ++ delimit (afterFrame a))

-- The distinctness test: a finite-state scan, mapped over the frames of the arc list, writes the
-- canonical code of each arc, and `FrameCount.countCheck` rejects a code that occurs more than
-- once.

/-- The bits that end the first frame of a canonical arc code: a further payload bit `true` when
the last payload bit was `false`, then the closing bit `false`. -/
private def closeBits : Option Bool → List Bool
  | some false => [true, true, false]
  | _ => [false]

/-- The bits that end a canonical arc code: `true` when the last bit was `false`. -/
private def endBits : Option Bool → List Bool
  | some false => [true]
  | _ => []

/-- One transition of the scan that writes the canonical code of an arc `δ(p) ++ q`. In the scan
from the state `(false, false, none)`, the state records whether the first frame has ended,
whether a payload bit of the first frame is due, and the last payload bit read since the current
part (`p` or `q`) began, if any; every bit of `q` is a payload bit. -/
private def arcStep :
    Bool × Bool × Option Bool → Bool → (Bool × Bool × Option Bool) × List Bool
  | (true, _, _), b => ((true, false, some b), [b])
  | (false, true, _), b => ((false, false, some b), [true, b])
  | (false, false, l), true => ((false, true, l), [])
  | (false, false, l), false => ((true, false, none), closeBits l)

/-- The bits that the scan of an arc code writes at the end of its input. -/
private def arcFinish : Bool × Bool × Option Bool → List Bool
  | (true, _, l) => endBits l
  | _ => []

private theorem scan_arc_second (q : List Bool) (d : Bool) (l : Option Bool) :
    Cslib.Complexity.PolynomialEncoding.StreamScan.scan arcStep arcFinish (true, d, l) q =
      q ++ endBits (q.getLast?.or l) := by
  induction q generalizing d l with
  | nil => rfl
  | cons b q ih =>
    simp only [Cslib.Complexity.PolynomialEncoding.StreamScan.scan, arcStep, ih,
      List.cons_append, List.nil_append, List.getLast?_cons, Option.some_or, Option.or_some]

private theorem scan_arc_first (p r : List Bool) (l : Option Bool) :
    Cslib.Complexity.PolynomialEncoding.StreamScan.scan arcStep arcFinish (false, false, l)
        (delimit p ++ r) =
      p.flatMap (fun b => [true, b]) ++ (closeBits (p.getLast?.or l) ++
        Cslib.Complexity.PolynomialEncoding.StreamScan.scan arcStep arcFinish
          (true, false, none) r) := by
  induction p generalizing l with
  | nil => rfl
  | cons b p ih =>
    simp only [delimit, List.cons_append, Cslib.Complexity.PolynomialEncoding.StreamScan.scan,
      arcStep, List.nil_append, ih, List.flatMap_cons, List.getLast?_cons, Option.some_or,
      Option.or_some]

/-- On a framed pair of payloads, the scan writes the canonical code of the decoded pair. -/
private theorem scan_arc (p q : List Bool) :
    Cslib.Complexity.PolynomialEncoding.StreamScan.scan arcStep arcFinish (false, false, none)
        (delimit p ++ q) =
      delimit (Cslib.Complexity.FramedCNF.normalizeNat p) ++
        Cslib.Complexity.FramedCNF.normalizeNat q := by
  rw [scan_arc_first, scan_arc_second]
  unfold Cslib.Complexity.FramedCNF.normalizeNat
  have hd (c : List Bool) : delimit c = c.flatMap (fun b => [true, b]) ++ [false] := by
    simpa [delimit] using Cslib.Complexity.PolynomialEncoding.FrameMap.delimit_append c []
  simp only [Option.or_none]
  cases hp : p.getLast? with
  | none => cases hq : q.getLast? with
    | none => simp [hd, closeBits, endBits]
    | some c => cases c <;> simp [hd, closeBits, endBits]
  | some b => cases b <;> cases hq : q.getLast? with
    | none => simp [hd, closeBits, endBits, List.flatMap_append]
    | some c => cases c <;> simp [hd, closeBits, endBits, List.flatMap_append]

private theorem scan_arc_decode {r : List Bool} {e : ℕ × ℕ} (h : bitDecode r = some e) :
    Cslib.Complexity.PolynomialEncoding.StreamScan.scan arcStep arcFinish (false, false, none) r =
      bitEncode e := by
  obtain ⟨a, b⟩ := e
  obtain ⟨p, q, rfl, hp, hq⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  have ha : decodeNat p = a := Option.some.inj hp
  have hb : decodeNat q = b := Option.some.inj hq
  rw [scan_arc, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, ha, hb]
  rfl

/-- The canonical codes of the arcs of a raw arc list, one frame each. -/
private def canonArcs : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap arcStep arcFinish (false, false, none)

/-- A bit string that decodes to a list is the concatenation of the frames of raw payloads, one
per element, each decoding to its element. -/
theorem list_frames {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

/-- On a raw arc list that decodes as `E`, the multiplicity check accepts exactly when the arcs
of `E` are distinct. -/
private theorem countCheck_canonArcs {x : List Bool} {E : List (ℕ × ℕ)}
    (h : bitDecode x = some E) :
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (canonArcs x)
      [true, true] = decide E.Nodup := by
  obtain ⟨ps, rfl, hf⟩ := list_frames h
  have hc : canonArcs (ps.map delimit).flatten = ((E.map bitEncode).map delimit).flatten := by
    rw [canonArcs, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames]
    clear h
    induction hf with
    | nil => rfl
    | cons hpa _ ih => simp [scan_arc_decode hpa, ih]
  have hinj : Function.Injective (bitEncode (α := ℕ × ℕ)) := fun a b hab => by
    have := bitDecode_bitEncode (α := ℕ × ℕ) a
    rw [hab, bitDecode_bitEncode] at this
    exact (Option.some.inj this).symm
  rw [hc, Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck,
    undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  constructor
  · intro hall a
    by_cases ha : a ∈ E
    · have := hall a ha
      simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
        not_le] at this
      omega
    · simp [List.count_eq_zero_of_not_mem ha]
  · intro hle a _
    have := hle a
    simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
    omega

/-- A polynomial-time test on bit strings for distinct pairs: on every string that decodes
as a list of pairs of naturals it accepts exactly when that list has no duplicates. -/
theorem exists_polyNodupPairs :
    ∃ test : List Bool → Bool, IsPolyTime test ∧ ∀ x (E : List (ℕ × ℕ)),
      bitDecode x = some E → (test x = true ↔ E.Nodup) := by
  refine ⟨fun x => Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false
    (canonArcs x) [true, true], ?_, fun x E h => ?_⟩
  · exact (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
      (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap arcStep arcFinish
        (false, false, none))
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)
  · simp only [countCheck_canonArcs h, decide_eq_true_iff]

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF arcOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false
      (canonArcs (firstFrame (afterFrame x))) [true, true] &&
    allF memRaw (firstFrame (afterFrame x)) (firstFrame w) &&
    !frameLt (afterFrame (afterFrame x)) (firstFrame w) &&
    all2 walkOkRaw (firstFrame w) (firstFrame (afterFrame x)) (afterFrame w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumEquivalentDigraphInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem pairEqRaw_eq (k : List Bool) {e : List Bool} {a : ℕ × ℕ}
    (he : bitDecode e = some a) :
    pairEqRaw k e = (decide (a.1 = decodeNat (firstFrame k)) &&
      decide (a.2 = decodeNat (afterFrame k))) := by
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  simp only [pairEqRaw, Option.some.inj he₁, Option.some.inj he₂]

private theorem any_pairEq {E : List (ℕ × ℕ)} (x y : ℕ) :
    (E.any fun a => decide (a.1 = x) && decide (a.2 = y)) = DAdj E x y := by
  rw [Bool.eq_iff_iff, List.any_eq_true, DAdj, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← h.1, ← h.2]
    exact hab
  · intro h
    exact ⟨(x, y), h, by simp⟩

/-- The endpoint test on a decoded arc agrees with the test on its bits. -/
theorem arcOkRaw_eq (N : List Bool) {a : List Bool} {e : ℕ × ℕ}
    (ha : bitDecode a = some e) : arcOkRaw N a = arcOk (decodeNat N) e := by
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  simp only [arcOkRaw, arcOk, Option.some.inj ha₁, Option.some.inj ha₂]

private theorem memRaw_eq {Ew f : List Bool} {E : List (ℕ × ℕ)} {a : ℕ × ℕ}
    (hE : bitDecode Ew = some E) (hf : bitDecode f = some a) :
    memRaw Ew f = DAdj E a.1 a.2 := by
  obtain ⟨hf₁, hf₂⟩ := decode_pair_fields hf
  rw [memRaw, anyF_decode hE (fun e b he => pairEqRaw_eq f he), Option.some.inj hf₁,
    Option.some.inj hf₂, any_pairEq]

private theorem stepOkRaw_eq {Fw : List Bool} {F : List (ℕ × ℕ)} (hF : bitDecode Fw = some F)
    (p q : List Bool) : stepOkRaw Fw p q = stepOk F (decodeNat p) (decodeNat q) := by
  rw [stepOkRaw, stepOk, anyF_decode hF (fun e b he => pairEqRaw_eq _ he)]
  simp only [firstFrame_delimit, afterFrame_delimit, any_pairEq]

/-- Dropping the first frame of a bit string that decodes to a list of naturals, and appending
the frame `delimit s`, gives a bit string that decodes to the tail of that list followed by
`decodeNat s`. -/
theorem decode_tail_append {W : List Bool} {Ws : List ℕ}
    (h : bitDecode (α := List ℕ) W = some Ws) (s : List Bool) :
    bitDecode (α := List ℕ) (afterFrame W ++ delimit s) = some (Ws.tail ++ [decodeNat s]) := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h ⊢
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h
  have hW := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
  subst hW
  have he : afterFrame (ps.map delimit).flatten ++ delimit s =
      ((ps.tail ++ [s]).map delimit).flatten := by
    cases ps with
    | nil => simp
    | cons p ps => simp
  rw [he, undelimitBlocks_flatten_delimit]
  simp [List.map_tail]

private theorem firstFrame_decode {W : List Bool} {Ws : List ℕ}
    (h : bitDecode (α := List ℕ) W = some Ws) : decodeNat (firstFrame W) = Ws.headD 0 := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h
  have hW := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
  subst hW
  cases ps with
  | nil => rfl
  | cons p ps => simp

/-- The walk test on decoded arcs, endpoints and walk agrees with the test on their bits. -/
theorem walkOkRaw_eq {Fw a W : List Bool} {F : List (ℕ × ℕ)} {e : ℕ × ℕ}
    {Ws : List ℕ} (hF : bitDecode Fw = some F) (ha : bitDecode a = some e)
    (hW : bitDecode W = some Ws) : walkOkRaw Fw a W = walkOk F e Ws := by
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  rw [walkOkRaw, walkOk, firstFrame_decode hW, Option.some.inj ha₁,
    all2_decode hW (decode_tail_append hW (afterFrame a))
      (fun p q x y hp hq => by
        rw [stepOkRaw_eq hF, Option.some.inj hp, Option.some.inj hq]),
    Option.some.inj ha₂]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MinimumEquivalentDigraphInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨F, Ws⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hF, hWs⟩ := decode_pair_fields hw
  rw [checkRaw, check, allF_decode hE (fun a e ha => arcOkRaw_eq _ ha),
    countCheck_canonArcs hE, allF_decode hF (fun f a hf => memRaw_eq hE hf),
    frameLt_decode hF, all2_decode hE hWs (fun a W e Wl ha hW => walkOkRaw_eq hF ha hW),
    Option.some.inj hN, Option.some.inj hK]

private theorem verify_of_decode {x w : List Bool} {i : MinimumEquivalentDigraphInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MinimumEquivalentDigraphInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyPairEqRaw : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))

/-- Testing an encoded arc for distinct endpoints below an encoded bound takes polynomial time. -/
theorem polyArcOkRaw : IsPolyTime fun s => arcOkRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and (combine Bool.and (polyNatLt (hA.comp hF) hF) (polyNatLt (hA.comp hA) hF))
    (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA)))

/-- Checking a walk against a list of arcs and an endpoint pair takes polynomial time. -/
theorem polyWalkOkRaw : IsPolyTime fun s => walkOkRaw (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hStep : IsPolyTime fun s => stepOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatEq (hA.comp hF) (hA.comp hA))
      (polyAnyF polyPairEqRaw (polyPack (hA.comp hF) (hA.comp hA)) hF)
  exact combine Bool.and (polyNatEq ((hA.comp hA).comp hF) ((hA.comp hF).comp hF))
      (polyAll2 hStep hF (hA.comp hA)
        (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend ((hA.comp hA).comp hA)
          (((hA.comp hF).comp hA).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hMem : IsPolyTime fun s => memRaw (firstFrame s) (afterFrame s) :=
    polyAnyF polyPairEqRaw hA hF
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hFw := hW.comp hF
  have hWs := hW.comp hA
  have hCount : IsPolyTime fun s => Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck
      false (canonArcs (firstFrame (afterFrame (X s)))) [true, true] :=
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
      (hE.comp (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _))
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF polyArcOkRaw hN hE) hCount) (polyAllF hMem hE hFw)) (polyNotB (polyFrameLt hK hFw)))
    (polyAll2 polyWalkOkRaw hFw hE hWs)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MinimumEquivalentDigraphInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- A list of entries encoded in at most `B` bits each uses at most `2 * B + 1` bits per
entry with delimiters. -/
public theorem length_encode_list_le {α : Type} [BitstringEncoding α] (as : List α) (B : ℕ)
    (h : ∀ a ∈ as, (bitEncode a).length ≤ B) :
    (bitEncode as).length ≤ as.length * (2 * B + 1) := by
  induction as with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

/-- The binary size of a decoded natural exceeds the payload length by at most one,
even for a noncanonical payload. -/
public theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- **The certificate is short.** Let `x` be a bit string that decodes to an instance
`(n, E, K)` whose arcs have both endpoints below `n`. A certificate whose kept arcs form a
sublist of `E` and whose walks, one for each arc of `E`, each list at most `|E| + 1` vertices,
all below `n`, has an encoding of at most `64 (|x| + 1)³` bits. -/
private theorem length_certificate_le {x : List Bool} {i : MinimumEquivalentDigraphInstance}
    (hx : bitDecode x = some i) (hE : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) {c : Certificate}
    (hF : c.1.Sublist i.2.1) (hWs : c.2.length = i.2.1.length)
    (hW : ∀ W ∈ c.2, W.length ≤ i.2.1.length + 1 ∧ ∀ w ∈ W, w < i.1) :
    (bitEncode c).length ≤ 64 * (x.length + 1) ^ 3 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨F, Ws⟩ := c
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ep, Kp, rfl, hEp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  have en : decodeNat Np = n := Option.some.inj hNp
  dsimp only at hE hF hWs hW ⊢
  have hL : E.length ≤ Ep.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hEp
  have hS : n.size ≤ Np.length + 1 := en ▸ size_decodeNat_le Np
  -- Each kept arc and each walk has a short code.
  have hFa : ∀ f ∈ F, (bitEncode f).length ≤ 3 * n.size + 1 := by
    intro f hf
    have h₁ := Nat.size_le_size (hE f (hF.subset hf)).1.le
    have h₂ := Nat.size_le_size (hE f (hF.subset hf)).2.le
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hWa : ∀ W ∈ Ws, (bitEncode W).length ≤ (E.length + 1) * (2 * n.size + 1) := by
    intro W hW'
    obtain ⟨hlen, hlt⟩ := hW W hW'
    exact (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le W n.size
      fun w hw => Nat.size_le_size (hlt w hw).le).trans (Nat.mul_le_mul_right _ hlen)
  have h₁ := length_encode_list_le F _ hFa
  have h₂ := length_encode_list_le Ws _ hWa
  have hFl := hF.length_le
  have he : bitEncode (F, Ws) = delimit (bitEncode F) ++ bitEncode Ws := rfl
  rw [he, List.length_append, length_delimit]
  simp only [List.length_append, length_delimit]
  set X := 2 * Np.length + 1 + (2 * Ep.length + 1 + Kp.length)
  have hLX : E.length ≤ X := by omega
  have hSX : n.size ≤ X := by omega
  have h₃ : F.length * (2 * (3 * n.size + 1) + 1) ≤ X * (6 * X + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₄ : Ws.length * (2 * ((E.length + 1) * (2 * n.size + 1)) + 1) ≤
      X * (2 * ((X + 1) * (2 * X + 1)) + 1) :=
    Nat.mul_le_mul (by omega) (by
      have := Nat.mul_le_mul (Nat.add_le_add_right hLX 1) (Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 hSX) 1)
      omega)
  nlinarith

/-- **MINIMUM EQUIVALENT DIGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumEquivalentDigraph_mem_NP :
    minimumEquivalentDigraphDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumEquivalentDigraphInstance) x with
  | none =>
    simp [minimumEquivalentDigraphDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [minimumEquivalentDigraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hF, hWs, hW⟩ := check_complete hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using length_certificate_le hx (fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩)
          hF hWs hW
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph
