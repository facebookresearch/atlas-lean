/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespanDefs

import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to `FMPT|prec; p_ij = 1|C_max`

`satDec_polyManyOneRed_multiprocessorTaskFlowShopPrecedenceMakespan`: a polynomial-time
many-one reduction from SAT to the flow shop with multiprocessor tasks, unit processing times,
precedence constraints and a makespan bound.

The classical unit-time flow shop `F|p_ij = 1; prec|C_max` with `m` machines is the MPT flow
shop with the `m` singleton machine sets `μ_j = {M_j}`: two operations then conflict exactly when
they belong to one stage. The reduction builds a unit-time flow shop and lists it with these
singleton stages.

SAT is first reduced to 3-COLOR by `Cslib.Complexity.Karp.reduceCol`. A graph `H` on `n`
vertices gives the color graph on the `N = 3n` vertices `c n + u` (`c < 3`, `u < n`). Two of them
are adjacent when they stand for different vertices of `H` and do not give one color to both
ends of an edge of `H`. The color graph has an `n`-clique exactly when `H` is 3-colorable.

The flow shop has `M = N² + N + 2` machines and the makespan bound `K = 4M - 1`. A unit-time
schedule can be taken to wait nowhere. It is then a choice of distinct start times `s_j < 3M`
with `s_i + M ≤ s_j` whenever `i` precedes `j`, so the start times form three layers of `M` times.

The jobs are four hubs, one job for each vertex, one for each ordered pair of vertices, and
fillers. Hub `0` and the `M - n - 1` first-layer fillers must start in the first layer, which
leaves room there for at most `n` vertex jobs. The job of an adjacent pair follows its two vertex
jobs. The job of any other pair follows a hub and must run in the last layer, as must the fillers
there, so the last layer has room for all but `n (n - 1)` of the edge pair jobs. The other edge
pair jobs run in the middle layer, so both of their vertex jobs run in the first layer. For
`n ≥ 2` counting forces the vertices of an `n`-clique into the first layer; for `n ≤ 1` a clique
exists without counting. Conversely, an `n`-clique gives an explicit schedule. The instance is
emitted with bounded loops over unary counters.

This adapts the clique reduction of Lenstra and Rinnooy Kan for unit-time scheduling on parallel
machines with precedence constraints.

Source:
J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence constraints",
Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22; P. Brucker, *Scheduling
Algorithms*, 4th ed., Springer (2004), Chapter 11; P. Brucker and S. Knust, *Complexity results
for scheduling problems*, class "Shop problems with multiprocessor tasks".
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespan

section Helpers

open ComplexityTheory BitstringEncoding Computability Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed UnitJobs IsSchedule
  UnitFlowShopPrecedenceMakespanInstance UnitFlowShopPrecedenceMakespanFeasible
  unitFlowShopPrecedenceMakespanDec)

private abbrev Bits := List Bool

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
    anyF sameEdge (rawPair (u, v)) (rawEdges es) = true ↔
      (u, v) ∈ es ∨ (v, u) ∈ es := by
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


private theorem unary_length (i : ℕ) : (unary i).length = i := List.length_replicate

private theorem encode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change (((xs ++ ys).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl

private theorem encode_flatMap {α β : Type} [BitstringEncoding β] (L : List α)
    (g : α → List β) : bitEncode (L.flatMap g) = L.flatMap fun a => bitEncode (g a) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, List.flatMap_cons, encode_append, ih]

private theorem polyFlatMap {α : Type} (L : List α) (f : α → Bits → Bits)
    (hf : ∀ a, IsPolyTime (f a)) : IsPolyTime (fun s => L.flatMap fun a => f a s) := by
  induction L with
  | nil => exact polyConst []
  | cons a L ih => simpa only [List.flatMap_cons] using polyAppend (hf a) ih

/-! ### No-wait schedules -/

private theorem start_le {m n : ℕ} {A : List (ℕ × ℕ)} {σ : Fin m → Fin n → ℕ}
    (h : IsSchedule m n A σ) (j : Fin n) (hm : 0 < m) :
    ∀ t (ht : t < m), σ ⟨0, hm⟩ j + t ≤ σ ⟨t, ht⟩ j := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 : σ ⟨t, by omega⟩ j + 1 ≤ σ ⟨t + 1, ht⟩ j := h.2.1 ⟨t, by omega⟩ ht j
    omega

-- A schedule can wait nowhere: job `j` runs on machine `k` at time `s j + k`.
private theorem feasible_iff_noWait (m : ℕ) (P : List (List ℕ)) (A : List (ℕ × ℕ)) (K : ℕ)
    (hm : 0 < m) :
    UnitFlowShopPrecedenceMakespanFeasible (m, P, A, K) ↔
      ∃ s : Fin P.length → ℕ, Function.Injective s ∧
        (∀ a b, Prec A a b → s a + m ≤ s b) ∧ ∀ j, s j + m ≤ K := by
  constructor
  · rintro ⟨σ, hσ, hK⟩
    refine ⟨σ ⟨0, hm⟩, hσ.1 _, fun a b hab => ?_, fun j => ?_⟩
    · have h1 := hσ.2.2 a b hab ⟨m - 1, by omega⟩ ⟨0, hm⟩
      have h2 := start_le hσ a hm (m - 1) (by omega)
      omega
    · have h1 := hK ⟨m - 1, by omega⟩ j
      have h2 := start_le hσ j hm (m - 1) (by omega)
      dsimp only at h1
      omega
  · rintro ⟨s, hs, hP, hK⟩
    refine ⟨fun t j => s j + t, ⟨fun t a b hab => hs (Nat.add_right_cancel hab),
      fun t _ j => le_refl _, fun a b hab t t' => ?_⟩, fun t j => ?_⟩
    · have := hP a b hab
      have := t.isLt
      dsimp only
      omega
    · have := hK j
      have := t.isLt
      dsimp only
      omega

/-! ### The instance built from a graph

Jobs `0, 1, 2, 3` are hubs; job `4 + (x N + y)` stands for the ordered pair `(x, y)`; job
`4 + N² + x` for the vertex `x`; then come `c₁` fillers of the first layer and `c₃` fillers of
the last layer. -/

private def Arc (N c1 c3 : ℕ) (adj : ℕ → ℕ → Bool) (i j : ℕ) : Prop :=
  (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 3) ∨
  (∃ q < N * N, j = 4 + q ∧
    ((adj (q / N) (q % N) = true ∧ (i = 4 + N * N + q / N ∨ i = 4 + N * N + q % N)) ∨
      (adj (q / N) (q % N) = false ∧ i = 2))) ∨
  (∃ d < c1, i = 4 + N * N + N + d ∧ j = 1) ∨
  (∃ d < c3, i = 2 ∧ j = 4 + N * N + N + c1 + d)

private def pairArcs (N : ℕ) (adj : ℕ → ℕ → Bool) (x y : ℕ) : List (ℕ × ℕ) :=
  if adj x y then [(4 + N * N + x, 4 + (x * N + y)), (4 + N * N + y, 4 + (x * N + y))]
  else [(2, 4 + (x * N + y))]

private def arcList (N c1 c3 : ℕ) (adj : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 3), (2, 3)] ++
    ((List.range N).flatMap fun x => (List.range N).flatMap fun y => pairArcs N adj x y) ++
      ((List.range c1).map fun d => (4 + N * N + N + d, 1)) ++
        (List.range c3).map fun d => (2, 4 + N * N + N + c1 + d)

private theorem div_mod_lt {N q : ℕ} (hq : q < N * N) : q / N < N ∧ q % N < N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  exact ⟨Nat.div_lt_of_lt_mul hq, Nat.mod_lt _ hN⟩

private theorem code_lt {N x y : ℕ} (hx : x < N) (hy : y < N) : x * N + y < N * N := by
  have : (x + 1) * N ≤ N * N := Nat.mul_le_mul_right N hx
  rw [Nat.succ_mul] at this
  omega

private theorem code_div {N x y : ℕ} (hy : y < N) : (x * N + y) / N = x := by
  have hN : 0 < N := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hy, Nat.zero_add]

private theorem code_mod {N x y : ℕ} (hy : y < N) : (x * N + y) % N = y := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

private theorem mem_arcList {N c1 c3 : ℕ} {adj : ℕ → ℕ → Bool} {i j : ℕ} :
    (i, j) ∈ arcList N c1 c3 adj ↔ Arc N c1 c3 adj i j := by
  simp only [arcList, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
    List.mem_range, Prod.mk.injEq, List.not_mem_nil, or_false, Arc]
  constructor
  · rintro ((((h | h | h | h) | ⟨x, hx, y, hy, hp⟩) | ⟨d, hd, rfl, rfl⟩) | ⟨d, hd, rfl, rfl⟩)
    · exact Or.inl ⟨h.1, Or.inl h.2⟩
    · exact Or.inl ⟨h.1, Or.inr h.2⟩
    · exact Or.inr (Or.inl ⟨Or.inl h.1, h.2⟩)
    · exact Or.inr (Or.inl ⟨Or.inr h.1, h.2⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨x * N + y, code_lt hx hy, ?_⟩))
      rw [code_div hy, code_mod hy]
      unfold pairArcs at hp
      cases ha : adj x y <;> simp only [ha, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false] at hp
      · exact ⟨hp.2, Or.inr ⟨rfl, hp.1⟩⟩
      · rcases hp with hp | hp
        · exact ⟨hp.2, Or.inl ⟨rfl, Or.inl hp.1⟩⟩
        · exact ⟨hp.2, Or.inl ⟨rfl, Or.inr hp.1⟩⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, hd, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd, rfl, rfl⟩)))
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨q, hq, rfl, hc⟩ | ⟨d, hd, rfl, rfl⟩ |
      ⟨d, hd, rfl, rfl⟩)
    · simp
    · simp
    · simp
    · simp
    · refine Or.inl (Or.inl (Or.inr ⟨q / N, (div_mod_lt hq).1, q % N, (div_mod_lt hq).2, ?_⟩))
      have hq' : q / N * N + q % N = q := Nat.div_add_mod' q N
      unfold pairArcs
      rw [hq']
      rcases hc with ⟨ha, hi⟩ | ⟨ha, hi⟩
      · rw [ha]
        rcases hi with rfl | rfl <;> simp
      · rw [ha, hi]
        simp
    · exact Or.inl (Or.inr ⟨d, hd, rfl, rfl⟩)
    · exact Or.inr ⟨d, hd, rfl, rfl⟩

private theorem arc_lt {N c1 c3 : ℕ} {adj : ℕ → ℕ → Bool} {i j : ℕ}
    (h : Arc N c1 c3 adj i j) :
    i < 4 + N * N + N + c1 + c3 ∧ j < 4 + N * N + N + c1 + c3 := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨q, hq, rfl, hc⟩ | ⟨d, hd, rfl, rfl⟩ |
    ⟨d, hd, rfl, rfl⟩
  · constructor <;> omega
  · constructor <;> omega
  · constructor <;> omega
  · constructor <;> omega
  · have := div_mod_lt hq
    rcases hc with ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ <;> constructor <;> omega
  · constructor <;> omega
  · constructor <;> omega

private def pot (N c1 : ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j ≤ 2 then 1 else if j < 4 + N * N then 2
  else if j < 4 + N * N + N + c1 then 0 else 2

section Pot

variable (N c1 : ℕ)

private theorem pot_hub : pot N c1 0 = 0 ∧ pot N c1 1 = 1 ∧ pot N c1 2 = 1 ∧ pot N c1 3 = 2 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [pot, ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [pot, ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [pot, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem pot_pair {q : ℕ} (hq : q < N * N) : pot N c1 (4 + q) = 2 := by
  rw [pot, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem pot_low {x : ℕ} (hx : x < N + c1) : pot N c1 (4 + N * N + x) = 0 := by
  rw [pot, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]

private theorem pot_d3 (d : ℕ) : pot N c1 (4 + N * N + N + c1 + d) = 2 := by
  rw [pot, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

end Pot

private theorem arc_pot {N c1 c3 : ℕ} {adj : ℕ → ℕ → Bool} {i j : ℕ}
    (h : Arc N c1 c3 adj i j) : pot N c1 i < pot N c1 j := by
  obtain ⟨p0, p1, p2, p3⟩ := pot_hub N c1
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨q, hq, rfl, hc⟩ | ⟨d, hd, rfl, rfl⟩ |
    ⟨d, hd, rfl, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · have := div_mod_lt hq
    rw [pot_pair N c1 hq]
    rcases hc with ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩
    · rw [pot_low N c1 (by omega)]
      omega
    · rw [pot_low N c1 (by omega)]
      omega
    · omega
  · rw [show 4 + N * N + N + d = 4 + N * N + (N + d) by omega, pot_low N c1 (by omega)]
    omega
  · rw [pot_d3]
    omega

private theorem wellFormed_inst {N c1 c3 M J K : ℕ} {adj : ℕ → ℕ → Bool}
    (hM : 0 < M) (hJ : J = 4 + N * N + N + c1 + c3) :
    UnitFlowShopPrecedenceMakespan.WellFormed
      (M, List.replicate J (List.replicate M 1), arcList N c1 c3 adj, K) := by
  refine ⟨hM, fun job hj => ?_, ?_, ?_⟩
  · rw [List.eq_of_mem_replicate hj]
    exact ⟨List.length_replicate, fun p hp => List.eq_of_mem_replicate hp⟩
  · rintro ⟨i, j⟩ h
    simp only [List.length_replicate, hJ]
    exact arc_lt (mem_arcList.1 h)
  · intro j hj
    have key : ∀ a b : Fin (List.replicate J (List.replicate M 1)).length,
        Relation.TransGen (Prec (arcList N c1 c3 adj)) a b → pot N c1 a < pot N c1 b := by
      intro a b hab
      induction hab with
      | single h => exact arc_pot (mem_arcList.1 h)
      | tail _ h ih => exact ih.trans (arc_pot (mem_arcList.1 h))
    exact lt_irrefl _ (key j j hj)

/-! ### Ranks in a finite set -/

private def rank (T : Finset ℕ) (q : ℕ) : ℕ := (T.filter (· < q)).card

private theorem rank_lt {T : Finset ℕ} {q : ℕ} (hq : q ∈ T) : rank T q < T.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨q, hq, lt_irrefl q⟩)

private theorem rank_strict {T : Finset ℕ} {q q' : ℕ} (hq : q ∈ T) (hlt : q < q') :
    rank T q < rank T q' := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (fun x hx => ?_)).2 ⟨q, ?_, ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans hlt⟩
  · simp [hq, hlt]
  · simp

private theorem rank_inj {T : Finset ℕ} {q q' : ℕ} (hq : q ∈ T) (hq' : q' ∈ T)
    (h : rank T q = rank T q') : q = q' := by
  rcases lt_trichotomy q q' with hlt | heq | hlt
  · exact absurd h (rank_strict hq hlt).ne
  · exact heq
  · exact absurd h (rank_strict hq' hlt).ne'

/-! ### Soundness: a schedule gives a clique -/

private theorem card_insert_union {a : ℕ} {X Y : Finset ℕ} (ha : a ∉ X ∪ Y)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y) : (insert a (X ∪ Y)).card = X.card + Y.card + 1 := by
  rw [Finset.card_insert_of_notMem ha, Finset.card_union_of_disjoint
    (Finset.disjoint_left.2 fun x hx hy => hXY x hx x hy rfl)]

private theorem card_shift (X : Finset ℕ) (a : ℕ) : (X.image (a + ·)).card = X.card :=
  Finset.card_image_of_injective _ (add_right_injective a)

private theorem sound {N k l M c1 c3 K : ℕ} {adj : ℕ → ℕ → Bool} {f : ℕ → ℕ}
    (hirr : ∀ x, adj x x = false) (hk : k ≤ N) (hl : l + k = k * k)
    (hc1 : c1 + k + 1 = M) (hc3 : c3 + N * N + 1 = M + l) (hK : K + 1 = 4 * M)
    (hinj : ∀ i < 4 + N * N + N + c1 + c3, ∀ j < 4 + N * N + N + c1 + c3, f i = f j → i = j)
    (harc : ∀ i j, Arc N c1 c3 adj i j → f i + M ≤ f j)
    (hbd : ∀ j < 4 + N * N + N + c1 + c3, f j + M ≤ K) :
    ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ S.card = k ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y = true := by
  classical
  by_cases hk1 : k ≤ 1
  · refine ⟨Finset.range k, fun x hx => ?_, Finset.card_range k, fun x hx y hy hxy => ?_⟩
    · simp only [Finset.mem_range] at hx ⊢
      omega
    · simp only [Finset.mem_range] at hx hy
      omega
  have f3 := hbd 3 (by omega)
  have f13 := harc 1 3 (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))
  have f01 := harc 0 1 (Or.inl ⟨rfl, Or.inl rfl⟩)
  have f02 := harc 0 2 (Or.inl ⟨rfl, Or.inr rfl⟩)
  -- The first layer holds the hub `0`, the `c₁` fillers and the vertices of `S₀`.
  set S0 := (Finset.range N).filter (fun x => f (4 + N * N + x) < M) with hS0
  have hS0k : S0.card ≤ k := by
    have hle := Finset.card_le_card_of_injOn f (t := Finset.range M)
      (s := insert 0 ((Finset.range c1).image (4 + N * N + N + ·) ∪
        S0.image (4 + N * N + ·))) ?_ ?_
    · rw [card_insert_union, card_shift, card_shift, Finset.card_range,
        Finset.card_range] at hle
      · omega
      · simp
      · intro x hx y hy
        simp only [Finset.mem_image, Finset.mem_range, hS0, Finset.mem_filter] at hx hy
        omega
    · intro j hj
      simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image, Finset.coe_range,
        Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_Iio, Finset.mem_coe,
        hS0, Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.coe_range, Set.mem_Iio]
      rcases hj with rfl | ⟨d, hd, rfl⟩ | ⟨x, ⟨-, hx⟩, rfl⟩
      · omega
      · have := harc _ 1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, hd, rfl, rfl⟩))))
        omega
      · exact hx
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image, Finset.coe_range,
        Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_Iio, Finset.mem_coe,
        hS0, Finset.mem_filter, Finset.mem_range] at ha hb
      have ha' : a < 4 + N * N + N + c1 + c3 := by
        rcases ha with rfl | ⟨d, hd, rfl⟩ | ⟨x, ⟨hx, -⟩, rfl⟩ <;> omega
      have hb' : b < 4 + N * N + N + c1 + c3 := by
        rcases hb with rfl | ⟨d, hd, rfl⟩ | ⟨x, ⟨hx, -⟩, rfl⟩ <;> omega
      exact hinj a ha' b hb' hab
  -- The last layer holds the hub `3`, the `c₃` fillers, the pairs that are not edges and the
  -- edge pairs scheduled late.
  set E := (Finset.range (N * N)).filter (fun q => adj (q / N) (q % N) = true) with hE
  set nonE := (Finset.range (N * N)).filter (fun q => ¬ adj (q / N) (q % N) = true) with hnonE
  set E2 := E.filter (fun q => 2 * M ≤ f (4 + q)) with hE2
  set E1 := E.filter (fun q => ¬ 2 * M ≤ f (4 + q)) with hE1
  have hEsplit : E.card + nonE.card = N * N := by
    rw [hE, hnonE, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hE12 : E2.card + E1.card = E.card := Finset.card_filter_add_card_filter_not _
  have hlast : c3 + (nonE.card + E2.card) + 1 ≤ M := by
    have hle := Finset.card_le_card_of_injOn f (t := Finset.Ico (2 * M) (3 * M))
      (s := insert 3 ((Finset.range c3).image (4 + N * N + N + c1 + ·) ∪
        (nonE ∪ E2).image (4 + ·))) ?_ ?_
    · rw [card_insert_union, card_shift, card_shift, Finset.card_range,
        Finset.card_union_of_disjoint, Nat.card_Ico] at hle
      · omega
      · refine Finset.disjoint_left.2 fun q h1 h2 => ?_
        simp only [hnonE, hE2, hE, Finset.mem_filter] at h1 h2
        exact h1.2 h2.1.2
      · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists,
          not_and]
        constructor <;> intro x _ <;> omega
      · intro x hx y hy
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_union, hnonE, hE2, hE,
          Finset.mem_filter] at hx hy
        omega
    · intro j hj
      simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image, Finset.coe_range,
        Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_Iio, Finset.mem_coe] at hj
      simp only [Finset.coe_Ico, Set.mem_Ico]
      rcases hj with rfl | ⟨d, hd, rfl⟩ | ⟨q, hq, rfl⟩
      · have := harc 2 3 (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))
        omega
      · have := harc 2 _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd, rfl, rfl⟩))))
        have := hbd (4 + N * N + N + c1 + d) (by omega)
        omega
      · rcases hq with hq | hq
        · simp only [hnonE, Finset.mem_filter, Finset.mem_range] at hq
          have := harc 2 (4 + q) (Or.inr (Or.inr (Or.inl ⟨q, hq.1, rfl,
            Or.inr ⟨by simpa using hq.2, rfl⟩⟩)))
          have := hbd (4 + q) (by omega)
          omega
        · simp only [hE2, hE, Finset.mem_filter, Finset.mem_range] at hq
          have := hbd (4 + q) (by omega)
          omega
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image, Finset.coe_range,
        Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_Iio, Finset.mem_coe,
        hnonE, hE2, hE, Finset.mem_filter, Finset.mem_range] at ha hb
      have ha' : a < 4 + N * N + N + c1 + c3 := by
        rcases ha with rfl | ⟨d, hd, rfl⟩ | ⟨q, (⟨hq, -⟩ | ⟨⟨hq, -⟩, -⟩), rfl⟩ <;> omega
      have hb' : b < 4 + N * N + N + c1 + c3 := by
        rcases hb with rfl | ⟨d, hd, rfl⟩ | ⟨q, (⟨hq, -⟩ | ⟨⟨hq, -⟩, -⟩), rfl⟩ <;> omega
      exact hinj a ha' b hb' hab
  -- Early edge pairs have both endpoints in the first layer.
  set F := S0.offDiag.filter (fun p => adj p.1 p.2 = true) with hF
  have hE1F : E1.card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun q => (q / N, q % N)) (fun q hq => ?_)
      (fun q hq q' hq' h => ?_)
    · replace hq := Finset.mem_coe.1 hq
      simp only [hE1, hE, Finset.mem_filter, Finset.mem_range] at hq
      obtain ⟨⟨hq, ha⟩, hlt⟩ := hq
      have hdm := div_mod_lt hq
      have hx := harc _ (4 + q) (Or.inr (Or.inr (Or.inl ⟨q, hq, rfl, Or.inl ⟨ha, Or.inl rfl⟩⟩)))
      have hy := harc _ (4 + q) (Or.inr (Or.inr (Or.inl ⟨q, hq, rfl, Or.inl ⟨ha, Or.inr rfl⟩⟩)))
      rw [Finset.mem_coe]
      simp only [hF, hS0, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨⟨hdm.1, by omega⟩, ⟨hdm.2, by omega⟩, fun he => ?_⟩, ha⟩
      rw [he, hirr] at ha
      exact Bool.false_ne_true ha
    · simp only [Prod.mk.injEq] at h
      rw [← Nat.div_add_mod' q N, ← Nat.div_add_mod' q' N, h.1, h.2]
  have hFle : F.card ≤ S0.offDiag.card := Finset.card_filter_le _ _
  have hoff := Finset.offDiag_card S0
  have hsq : S0.card ≤ S0.card * S0.card := Nat.le_mul_self _
  -- Counting forces `|S₀| = k` and every pair of `S₀` to be adjacent.
  have hsk : S0.card = k := by
    by_contra hne
    have hs : S0.card + 1 ≤ k := by omega
    have h1 : S0.card * S0.card ≤ (k - 1) * (k - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (k - 1) * (k - 1) + 2 * k = k * k + 1 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    generalize S0.card * S0.card = P at *
    generalize (k - 1) * (k - 1) = Q at *
    omega
  have hFeq : F.card = S0.offDiag.card := by
    rw [hsk] at hoff hsq
    generalize k * k = P at *
    omega
  refine ⟨S0, Finset.filter_subset _ _, hsk, fun x hx y hy hxy => ?_⟩
  have := Finset.card_filter_eq_iff.1 hFeq (x, y) (Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩)
  exact this

/-! ### Completeness: a clique gives a schedule -/

private abbrev InCE (N : ℕ) (S : Finset ℕ) (q : ℕ) : Prop :=
  q / N ∈ S ∧ q % N ∈ S ∧ q / N ≠ q % N

private def nonCE (N : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (N * N)).filter fun q => ¬ InCE N S q

private def startAt (N k M c1 c3 : ℕ) (S : Finset ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 0
  else if j = 1 then 2 * M - 1
  else if j = 2 then M
  else if j = 3 then 3 * M - 1
  else if j < 4 + N * N then
    (if InCE N S (j - 4) then M + 1 + N + (j - 4) else 2 * M + c3 + rank (nonCE N S) (j - 4))
  else if j < 4 + N * N + N then
    (if j - (4 + N * N) ∈ S then 1 + rank S (j - (4 + N * N)) else M + 1 + (j - (4 + N * N)))
  else if j < 4 + N * N + N + c1 then k + 1 + (j - (4 + N * N + N))
  else 2 * M + (j - (4 + N * N + N + c1))

section StartAt

variable (N k M c1 c3 : ℕ) (S : Finset ℕ)

private theorem startAt_pair {q : ℕ} (hq : q < N * N) :
    startAt N k M c1 c3 S (4 + q) =
      if InCE N S q then M + 1 + N + q else 2 * M + c3 + rank (nonCE N S) q := by
  simp only [startAt, Nat.add_sub_cancel_left]
  split_ifs <;> omega

private theorem startAt_vertex {x : ℕ} (hx : x < N) :
    startAt N k M c1 c3 S (4 + N * N + x) = if x ∈ S then 1 + rank S x else M + 1 + x := by
  simp only [startAt, Nat.add_sub_cancel_left]
  split_ifs <;> omega

private theorem startAt_d1 {d : ℕ} (hd : d < c1) :
    startAt N k M c1 c3 S (4 + N * N + N + d) = k + 1 + d := by
  simp only [startAt, Nat.add_sub_cancel_left]
  split_ifs <;> omega

private theorem startAt_d3 (d : ℕ) :
    startAt N k M c1 c3 S (4 + N * N + N + c1 + d) = 2 * M + d := by
  simp only [startAt, Nat.add_sub_cancel_left]
  split_ifs <;> omega

end StartAt

private theorem card_CE {N k : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range N) (hSk : S.card = k) :
    (nonCE N S).card + k * k = N * N + k := by
  classical
  have hce : ((Finset.range (N * N)).filter fun q => InCE N S q) =
      S.offDiag.image fun p => p.1 * N + p.2 := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_offDiag,
      Prod.exists]
    constructor
    · rintro ⟨-, h1, h2, h3⟩
      exact ⟨q / N, q % N, ⟨h1, h2, h3⟩, Nat.div_add_mod' q N⟩
    · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
      have ha' := Finset.mem_range.1 (hS ha)
      have hb' := Finset.mem_range.1 (hS hb)
      refine ⟨code_lt ha' hb', ?_⟩
      simp only [InCE, code_div hb', code_mod hb']
      exact ⟨ha, hb, hab⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * N + p.2) (S.offDiag : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    simp only [Finset.coe_offDiag, Set.mem_offDiag, Finset.mem_coe] at hab hcd
    have hb := Finset.mem_range.1 (hS hab.2.1)
    have hd := Finset.mem_range.1 (hS hcd.2.1)
    simp only at h
    have e1 := code_div (x := a) hb
    have e2 := code_mod (x := a) hb
    rw [h, code_div hd] at e1
    rw [h, code_mod hd] at e2
    rw [e1, e2]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range (N * N))
    (fun q => InCE N S q)
  rw [hce, Finset.card_image_of_injOn hinj, Finset.offDiag_card, hSk,
    Finset.card_range] at hsplit
  have : k ≤ k * k := Nat.le_mul_self k
  unfold nonCE
  omega

private theorem complete {N k l M c1 c3 K : ℕ} {adj : ℕ → ℕ → Bool}
    (hk : k ≤ N) (hl : l + k = k * k) (hM : N * N + N + 2 ≤ M)
    (hc1 : c1 + k + 1 = M) (hc3 : c3 + N * N + 1 = M + l) (hK : K + 1 = 4 * M)
    {S : Finset ℕ} (hS : S ⊆ Finset.range N) (hSk : S.card = k)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y = true) :
    (∀ i < 4 + N * N + N + c1 + c3, ∀ j < 4 + N * N + N + c1 + c3,
      startAt N k M c1 c3 S i = startAt N k M c1 c3 S j → i = j) ∧
    (∀ i j, Arc N c1 c3 adj i j → startAt N k M c1 c3 S i + M ≤ startAt N k M c1 c3 S j) ∧
    ∀ j < 4 + N * N + N + c1 + c3, startAt N k M c1 c3 S j + M ≤ K := by
  classical
  have hC := card_CE hS hSk
  set C := nonCE N S with hCdef
  have s0 : startAt N k M c1 c3 S 0 = 0 := by simp [startAt]
  have s1 : startAt N k M c1 c3 S 1 = 2 * M - 1 := by simp [startAt]
  have s2 : startAt N k M c1 c3 S 2 = M := by simp [startAt]
  have s3 : startAt N k M c1 c3 S 3 = 3 * M - 1 := by simp [startAt]
  -- Every job lies in one of ten classes with known start times.
  have spec : ∀ j < 4 + N * N + N + c1 + c3,
      (j = 0 ∧ startAt N k M c1 c3 S j = 0) ∨
      (j = 1 ∧ startAt N k M c1 c3 S j = 2 * M - 1) ∨
      (j = 2 ∧ startAt N k M c1 c3 S j = M) ∨
      (j = 3 ∧ startAt N k M c1 c3 S j = 3 * M - 1) ∨
      (∃ q, j = 4 + q ∧ q < N * N ∧ startAt N k M c1 c3 S j = M + 1 + N + q) ∨
      (∃ q, j = 4 + q ∧ q ∈ C ∧ startAt N k M c1 c3 S j = 2 * M + c3 + rank C q ∧
        rank C q < C.card) ∨
      (∃ x, j = 4 + N * N + x ∧ x ∈ S ∧ startAt N k M c1 c3 S j = 1 + rank S x ∧
        rank S x < S.card) ∨
      (∃ x, j = 4 + N * N + x ∧ x < N ∧ startAt N k M c1 c3 S j = M + 1 + x) ∨
      (∃ d, j = 4 + N * N + N + d ∧ d < c1 ∧ startAt N k M c1 c3 S j = k + 1 + d) ∨
      (∃ d, j = 4 + N * N + N + c1 + d ∧ d < c3 ∧ startAt N k M c1 c3 S j = 2 * M + d) := by
    intro j hj
    by_cases h0 : j = 0
    · exact Or.inl ⟨h0, h0 ▸ s0⟩
    by_cases h1 : j = 1
    · exact Or.inr (Or.inl ⟨h1, h1 ▸ s1⟩)
    by_cases h2 : j = 2
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h2 ▸ s2⟩))
    by_cases h3 : j = 3
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h3 ▸ s3⟩)))
    right; right; right; right
    by_cases hp : j < 4 + N * N
    · obtain ⟨q, rfl⟩ : ∃ q, j = 4 + q := ⟨j - 4, by omega⟩
      have hq : q < N * N := by omega
      rw [startAt_pair N k M c1 c3 S hq]
      by_cases hin : InCE N S q
      · exact Or.inl ⟨q, rfl, hq, by rw [ite_eq_left hin]⟩
      · have hqC : q ∈ C := by
          simp only [hCdef, nonCE, Finset.mem_filter, Finset.mem_range]
          exact ⟨hq, hin⟩
        exact Or.inr (Or.inl ⟨q, rfl, hqC, by rw [ite_eq_right hin], rank_lt hqC⟩)
    right; right
    by_cases hv : j < 4 + N * N + N
    · obtain ⟨x, rfl⟩ : ∃ x, j = 4 + N * N + x := ⟨j - (4 + N * N), by omega⟩
      have hx : x < N := by omega
      rw [startAt_vertex N k M c1 c3 S hx]
      by_cases hxS : x ∈ S
      · exact Or.inl ⟨x, rfl, hxS, by rw [ite_eq_left hxS], rank_lt hxS⟩
      · exact Or.inr (Or.inl ⟨x, rfl, hx, by rw [ite_eq_right hxS]⟩)
    right; right
    by_cases hd : j < 4 + N * N + N + c1
    · obtain ⟨d, rfl⟩ : ∃ d, j = 4 + N * N + N + d := ⟨j - (4 + N * N + N), by omega⟩
      exact Or.inl ⟨d, rfl, by omega, startAt_d1 N k M c1 c3 S (by omega)⟩
    · obtain ⟨d, rfl⟩ : ∃ d, j = 4 + N * N + N + c1 + d :=
        ⟨j - (4 + N * N + N + c1), by omega⟩
      exact Or.inr ⟨d, rfl, by omega, startAt_d3 N k M c1 c3 S d⟩
  refine ⟨fun i hi j hj hij => ?_, fun i j h => ?_, fun j hj => ?_⟩
  · rcases spec i hi with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨q, rfl, hq, ha⟩ |
      ⟨q, rfl, hq, ha, hr⟩ | ⟨x, rfl, hx, ha, hr⟩ | ⟨x, rfl, hx, ha⟩ | ⟨d, rfl, hd, ha⟩ |
      ⟨d, rfl, hd, ha⟩ <;>
    rcases spec j hj with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨q', rfl, hq', hb⟩ |
      ⟨q', rfl, hq', hb, hr'⟩ | ⟨x', rfl, hx', hb, hr'⟩ | ⟨x', rfl, hx', hb⟩ |
      ⟨d', rfl, hd', hb⟩ | ⟨d', rfl, hd', hb⟩ <;>
    first
    | omega
    | (have := rank_inj hq hq' (by omega); omega)
    | (have := rank_inj hx hx' (by omega); omega)
  · have hv : ∀ x < N, startAt N k M c1 c3 S (4 + N * N + x) ≤ M + N := by
      intro x hx
      rw [startAt_vertex N k M c1 c3 S hx]
      split_ifs with hxS
      · have := rank_lt hxS
        omega
      · omega
    rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨q, hq, rfl, hc⟩ | ⟨d, hd, rfl, rfl⟩ |
      ⟨d, hd, rfl, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · have hdm := div_mod_lt hq
      rw [startAt_pair N k M c1 c3 S hq]
      split_ifs with hin
      · obtain ⟨hxS, hyS, hxy⟩ := hin
        have ha := hcl _ hxS _ hyS hxy
        rcases hc with ⟨-, rfl | rfl⟩ | ⟨hf, -⟩
        · rw [startAt_vertex N k M c1 c3 S hdm.1, ite_eq_left hxS]
          have := rank_lt hxS
          omega
        · rw [startAt_vertex N k M c1 c3 S hdm.2, ite_eq_left hyS]
          have := rank_lt hyS
          omega
        · rw [ha] at hf
          exact absurd hf (by decide)
      · rcases hc with ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩
        · have := hv _ hdm.1
          omega
        · have := hv _ hdm.2
          omega
        · omega
    · rw [startAt_d1 N k M c1 c3 S hd]
      omega
    · rw [startAt_d3 N k M c1 c3 S d]
      omega
  · rcases spec j hj with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨q, rfl, hq, ha⟩ |
      ⟨q, rfl, hq, ha, hr⟩ | ⟨x, rfl, hx, ha, hr⟩ | ⟨x, rfl, hx, ha⟩ | ⟨d, rfl, hd, ha⟩ |
      ⟨d, rfl, hd, ha⟩ <;> omega

/-! ### The general correctness theorem -/

private theorem schedule_iff {N c1 c3 M J K : ℕ} {adj : ℕ → ℕ → Bool} (hM : 0 < M)
    (hJ : J = 4 + N * N + N + c1 + c3) :
    UnitFlowShopPrecedenceMakespanFeasible
        (M, List.replicate J (List.replicate M 1), arcList N c1 c3 adj, K) ↔
      ∃ f : ℕ → ℕ, (∀ i < J, ∀ j < J, f i = f j → i = j) ∧
        (∀ i j, Arc N c1 c3 adj i j → f i + M ≤ f j) ∧ ∀ j < J, f j + M ≤ K := by
  rw [feasible_iff_noWait _ _ _ _ hM]
  constructor
  · rintro ⟨s, hs, hP, hK⟩
    refine ⟨fun j => if h : j < J then s ⟨j, by simpa using h⟩ else 0, fun i hi j hj hij => ?_,
      fun i j h => ?_, fun j hj => ?_⟩
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact congrArg Fin.val (hs hij)
    · obtain ⟨hi, hj⟩ := arc_lt h
      rw [← hJ] at hi hj
      simp only [hi, hj, ↓reduceDIte]
      exact hP _ _ (mem_arcList.2 h)
    · simp only [hj, ↓reduceDIte]
      exact hK _
  · rintro ⟨f, hf, hA, hK⟩
    refine ⟨fun j => f j, fun a b hab => Fin.ext (hf a (by simpa using a.isLt) b
      (by simpa using b.isLt) hab), fun a b hab => hA a b (mem_arcList.1 hab),
      fun j => hK j (by simpa using j.isLt)⟩

private theorem general {N k l M c1 c3 J K : ℕ} {adj : ℕ → ℕ → Bool}
    (hirr : ∀ x, adj x x = false) (hk : k ≤ N) (hl : l + k = k * k)
    (hM : N * N + N + 2 ≤ M) (hc1 : c1 + k + 1 = M) (hc3 : c3 + N * N + 1 = M + l)
    (hJ : J = 4 + N * N + N + c1 + c3) (hK : K + 1 = 4 * M) :
    unitFlowShopPrecedenceMakespanDec
        (bitEncode (M, List.replicate J (List.replicate M 1), arcList N c1 c3 adj, K)) =
      decide (∃ S : Finset ℕ, S ⊆ Finset.range N ∧ S.card = k ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y = true) := by
  classical
  have hM0 : 0 < M := by omega
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [unitFlowShopPrecedenceMakespanDec, bitDecode_bitEncode, decide_eq_true_iff,
    wellFormed_inst hM0 hJ, true_and, schedule_iff hM0 hJ]
  constructor
  · rintro ⟨f, hf, hA, hK'⟩
    subst hJ
    exact sound hirr hk hl hc1 hc3 hK hf hA hK'
  · rintro ⟨S, hS, hSk, hcl⟩
    subst hJ
    exact ⟨_, complete hk hl hM hc1 hc3 hK hS hSk hcl⟩

/-! ### 3-colorings and cliques of the color graph

Vertex `c n + u` (`c < 3`, `u < n`) of the color graph stands for vertex `u` with color `c`. Two
vertices are adjacent when they stand for different vertices of the graph and do not give one
color to the two ends of an edge. The color graph has an `n`-clique exactly when the graph is
3-colorable. -/

private def hasE (es : List (ℕ × ℕ)) (u v : ℕ) : Bool := decide ((u, v) ∈ es ∨ (v, u) ∈ es)

private def adjC (n : ℕ) (es : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  decide (x % n ≠ y % n) && !(decide (x / n = y / n) && hasE es (x % n) (y % n))

private theorem adjC_irrefl (n : ℕ) (es : List (ℕ × ℕ)) (x : ℕ) : adjC n es x x = false := by
  simp [adjC]

private theorem adjC_code {n : ℕ} {es : List (ℕ × ℕ)} {a b u v : ℕ} (hu : u < n) (hv : v < n) :
    adjC n es (a * n + u) (b * n + v) = (decide (u ≠ v) && !(decide (a = b) && hasE es u v)) := by
  simp only [adjC, code_div hu, code_mod hu, code_div hv, code_mod hv]

private theorem colorable_iff_clique {n : ℕ} {es : List (ℕ × ℕ)} :
    (edgeGraph n es).Colorable 3 ↔ ∃ S : Finset ℕ, S ⊆ Finset.range (3 * n) ∧ S.card = n ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adjC n es x y = true := by
  classical
  constructor
  · rintro ⟨c⟩
    let cv : ℕ → ℕ := fun v => if h : v < n then (c ⟨v, h⟩ : ℕ) else 0
    have hcv : ∀ v, cv v < 3 := by
      intro v
      simp only [cv]
      split
      · exact (c _).isLt
      · omega
    have hprop : ∀ u < n, ∀ v < n, u ≠ v → hasE es u v = true → cv u ≠ cv v := by
      intro u hu v hv huv he
      simp only [hasE, decide_eq_true_eq] at he
      have hadj : (edgeGraph n es).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
        simp only [edgeGraph, SimpleGraph.fromRel_adj]
        exact ⟨fun h => huv (congrArg Fin.val h), he⟩
      have hne := c.valid hadj
      simp only [cv, hu, hv, ↓reduceDIte]
      exact fun h => hne (Fin.ext h)
    refine ⟨(Finset.range n).image (fun u => cv u * n + u), fun x hx => ?_, ?_,
      fun x hx y hy hxy => ?_⟩
    · simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
      obtain ⟨u, hu, rfl⟩ := hx
      have h3 := Nat.mul_le_mul_right n (Nat.succ_le_of_lt (hcv u))
      rw [Nat.succ_mul] at h3
      omega
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro u hu v hv h
      simp only [Finset.coe_range, Set.mem_Iio] at hu hv
      have := congrArg (· % n) h
      simp only [code_mod hu, code_mod hv] at this
      exact this
    · simp only [Finset.mem_image, Finset.mem_range] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      have huv : u ≠ v := by
        rintro rfl
        exact hxy rfl
      rw [adjC_code hu hv]
      by_cases he : hasE es u v = true
      · have := hprop u hu v hv huv he
        simp [huv, this]
      · simp [huv, he]
  · rintro ⟨S, hS, hSn, hcl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨SimpleGraph.Coloring.mk (fun v => Fin.elim0 v) (fun {v} => Fin.elim0 v)⟩
    have hinj : Set.InjOn (· % n) (S : Set ℕ) := by
      intro x hx y hy hxy
      by_contra hne
      have := hcl x hx y hy hne
      simp only [adjC, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1 hxy
    have himg : S.image (· % n) = Finset.range n := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hu
        exact Finset.mem_range.2 (Nat.mod_lt _ hn)
      · rw [Finset.card_image_of_injOn hinj, Finset.card_range, hSn]
    have hcover : ∀ v < n, ∃ x ∈ S, x % n = v := by
      intro v hv
      rw [← Finset.mem_range, ← himg] at hv
      obtain ⟨x, hx, hxv⟩ := Finset.mem_image.1 hv
      exact ⟨x, hx, hxv⟩
    choose! pick hpickS hpick using hcover
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨pick v / n, ?_⟩) ?_⟩
    · have := Finset.mem_range.1 (hS (hpickS v v.isLt))
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
    · intro u v hadj heq
      simp only [edgeGraph, SimpleGraph.fromRel_adj] at hadj
      obtain ⟨hne, he⟩ := hadj
      have hval : (u : ℕ) ≠ v := fun h => hne (Fin.ext h)
      have hm : pick u / n = pick v / n := congrArg Fin.val heq
      have hu := hpick u u.isLt
      have hv := hpick v v.isLt
      have hpne : pick u ≠ pick v := fun h => hval (by rw [← hu, ← hv, h])
      have := hcl _ (hpickS u u.isLt) _ (hpickS v v.isLt) hpne
      have hE : hasE es u v = true := by
        simp only [hasE, decide_eq_true_eq]
        exact he
      simp only [adjC, hu, hv, hm, hE, decide_true, Bool.true_and, Bool.not_true,
        Bool.and_false] at this
      exact Bool.false_ne_true this

/-! ### Emitting the instance with bounded loops -/

private theorem equalSize_unary (x y : ℕ) : equalSize (unary x) (unary y) = decide (x = y) := by
  rw [Bool.eq_iff_iff]
  simp only [equalSize, unary_length, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem anyF_unary (u v : ℕ) (es : List (ℕ × ℕ)) :
    anyF sameEdge (delimit (unary u) ++ unary v) (rawEdges es) = hasE es u v := by
  rw [Bool.eq_iff_iff, hasE, decide_eq_true_iff]
  exact hasEdge u v es

private theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem a hx)]

private theorem range_mul_flatMap {β : Type} (m n : ℕ) (F : ℕ → List β) :
    (List.range (m * n)).flatMap F =
      (List.range m).flatMap fun a => (List.range n).flatMap fun u => F (a * n + u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ,
      List.flatMap_append, List.flatMap_map]
    simp

private theorem encode_map {α β : Type} [BitstringEncoding β] (L : List α) (g : α → β) :
    bitEncode (L.map g) = L.flatMap fun a => delimit (bitEncode (g a)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.flatMap_cons, ← ih]
    rfl

private theorem encode_two {α : Type} [BitstringEncoding α] (p q : α) :
    bitEncode [p, q] = delimit (bitEncode p) ++ delimit (bitEncode q) := by
  change (([p, q].map bitEncode).map delimit).flatten = _
  simp

private theorem encode_one {α : Type} [BitstringEncoding α] (p : α) :
    bitEncode [p] = delimit (bitEncode p) := by
  change (([p].map bitEncode).map delimit).flatten = _
  simp

private theorem encode_replicate {α : Type} [BitstringEncoding α] (m : ℕ) (x : α) :
    bitEncode (List.replicate m x) = (List.range m).flatMap fun _ => delimit (bitEncode x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ', encode_append, ih, encode_one, List.range_succ,
      List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

private def loop (c f : Bits → Bits) (s : Bits) : Bits := collect f (c s).length s

private theorem polyLoop {c f : Bits → Bits} (hc : IsPolyTime c) (hf : IsPolyTime f) :
    IsPolyTime (loop c f) := by
  have h := (polyPack hc polyId).comp (polyCollect hf)
  simp only [comp_def, firstFrame_delimit, afterFrame_delimit] at h
  exact h

private theorem loop_eq (c f : Bits → Bits) (s : Bits) :
    loop c f s = (List.range (c s).length).flatMap fun i => f (delimit (unary i) ++ s) := rfl

-- `rep c w s` repeats the word `w s` exactly `|c s|` times.
private def rep (c w : Bits → Bits) : Bits → Bits := loop c fun t => w (afterFrame t)

private theorem polyRep {c w : Bits → Bits} (hc : IsPolyTime c) (hw : IsPolyTime w) :
    IsPolyTime (rep c w) := polyLoop hc (polyAfterFrame.comp hw)

private theorem rep_eq (c w : Bits → Bits) (s : Bits) :
    rep c w s = (List.range (c s).length).flatMap fun _ => w s := by
  simp only [rep, loop_eq, afterFrame_delimit]

private theorem length_flatMap_const (m : ℕ) (L : Bits) :
    ((List.range m).flatMap fun _ => L).length = m * L.length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [Nat.succ_mul]

private theorem length_rep (c w : Bits → Bits) (s : Bits) :
    (rep c w s).length = (c s).length * (w s).length := by
  rw [rep_eq, length_flatMap_const]

-- A word of length `a n² + b n + c`, read off the unary count `n` at the front of `g`.
private def wd (a b c : ℕ) (g : Bits) : Bits :=
  rep (fun _ => unary a) (rep firstFrame firstFrame) g ++
    (rep (fun _ => unary b) firstFrame g ++ unary c)

private theorem polyWd (a b c : ℕ) : IsPolyTime (wd a b c) :=
  polyAppend (polyRep (polyConst _) (polyRep polyFirstFrame polyFirstFrame))
    (polyAppend (polyRep (polyConst _) polyFirstFrame) (polyConst _))

private theorem length_wd (a b c n : ℕ) (r : Bits) :
    (wd a b c (delimit (unary n) ++ r)).length = a * (n * n) + b * n + c := by
  simp only [wd, List.length_append, length_rep, firstFrame_delimit, unary_length]
  ring

-- The encoded arc `(|p s|, |q s|)`.
private def arcB (p q : Bits → Bits) (s : Bits) : Bits :=
  delimit (delimit (bitEncode (p s).length) ++ bitEncode (q s).length)

private theorem polyArcB {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (arcB p q) :=
  (polyPack (hp.comp polyNumber) (hq.comp polyNumber)).comp polyDelimit

private theorem arcB_eq (p q : Bits → Bits) (s : Bits) :
    arcB p q s = delimit (bitEncode ((p s).length, (q s).length)) := rfl

-- In the pair loops the input is `δ(v) δ(u) G`, where `G` is the unary graph.
private def ctxG (s : Bits) : Bits := afterFrame (afterFrame s)

private def cU (s : Bits) : Bits := firstFrame (afterFrame s)

private theorem polyCtxG : IsPolyTime ctxG := polyAfterFrame.comp polyAfterFrame

private theorem polyCU : IsPolyTime cU := polyAfterFrame.comp polyFirstFrame

-- The pair job `4 + ((a n + u) 3n + (b n + v))`.
private def pIdx (a b : ℕ) (s : Bits) : Bits :=
  unary 4 ++ (rep (fun _ => unary a) (fun t => wd 3 0 0 (ctxG t)) s ++
    (rep cU (fun t => wd 0 3 0 (ctxG t)) s ++
      (rep (fun _ => unary b) (fun t => wd 0 1 0 (ctxG t)) s ++ firstFrame s)))

-- The vertex job `4 + 9 n² + (a n + w)`.
private def vIdx (a : ℕ) (w : Bits → Bits) (s : Bits) : Bits :=
  unary 4 ++ (wd 9 0 0 (ctxG s) ++ (rep (fun _ => unary a) (fun t => wd 0 1 0 (ctxG t)) s ++ w s))

private def adjB (a b : ℕ) : Bits → Bool :=
  if a = b then fun s => !(equalSize (cU s) (firstFrame s)) &&
    !(anyF sameEdge (delimit (cU s) ++ firstFrame s) (afterFrame (ctxG s)))
  else fun s => !(equalSize (cU s) (firstFrame s))

private def body (a b : ℕ) (s : Bits) : Bits :=
  if adjB a b s then arcB (vIdx a cU) (pIdx a b) s ++ arcB (vIdx b firstFrame) (pIdx a b) s
  else arcB (fun _ => unary 2) (pIdx a b) s

private theorem polyBody (a b : ℕ) : IsPolyTime (body a b) := by
  have hP : IsPolyTime (pIdx a b) :=
    polyAppend (polyConst _) (polyAppend (polyRep (polyConst _) (polyCtxG.comp (polyWd 3 0 0)))
      (polyAppend (polyRep polyCU (polyCtxG.comp (polyWd 0 3 0)))
        (polyAppend (polyRep (polyConst _) (polyCtxG.comp (polyWd 0 1 0))) polyFirstFrame)))
  have hV : ∀ (c : ℕ) {w : Bits → Bits}, IsPolyTime w → IsPolyTime (vIdx c w) := fun c _ hw =>
    polyAppend (polyConst _) (polyAppend (polyCtxG.comp (polyWd 9 0 0))
      (polyAppend (polyRep (polyConst _) (polyCtxG.comp (polyWd 0 1 0))) hw))
  have hE := polyNotB (polyEqualSize polyCU polyFirstFrame)
  have hA : IsPolyTime (adjB a b) := by
    unfold adjB
    split
    · exact IsPolyTime.combine Bool.and hE (polyNotB (polyAnyF polySameEdge
        (polyPack polyCU polyFirstFrame) (polyCtxG.comp polyAfterFrame)))
    · exact hE
  exact polyIte hA (polyAppend (polyArcB (hV a polyCU) hP) (polyArcB (hV b polyFirstFrame) hP))
    (polyArcB (polyConst _) hP)

private def ctx (n : ℕ) (es : List (ℕ × ℕ)) : Bits := delimit (unary n) ++ rawEdges es

private theorem body_eq {n : ℕ} {es : List (ℕ × ℕ)} {a b u v : ℕ} (hu : u < n) (hv : v < n) :
    body a b (delimit (unary v) ++ (delimit (unary u) ++ ctx n es)) =
      bitEncode (pairArcs (3 * n) (adjC n es) (a * n + u) (b * n + v)) := by
  set s := delimit (unary v) ++ (delimit (unary u) ++ ctx n es) with hs
  have hG : ctxG s = ctx n es := by simp [hs, ctxG]
  have hU : cU s = unary u := by simp [hs, cU]
  have hV : firstFrame s = unary v := by simp [hs]
  have hadj : adjB a b s = adjC n es (a * n + u) (b * n + v) := by
    rw [adjC_code hu hv]
    unfold adjB
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, hU, hV, hG, ctx, afterFrame_delimit, equalSize_unary,
        anyF_unary, decide_true, Bool.true_and, decide_not]
    · simp only [hab, ↓reduceIte, hU, hV, equalSize_unary, decide_false, Bool.false_and,
        Bool.not_false, Bool.and_true, decide_not]
  have hP : (pIdx a b s).length = 4 + ((a * n + u) * (3 * n) + (b * n + v)) := by
    simp only [pIdx, List.length_append, length_rep, hG, hU, hV, ctx, length_wd, unary_length]
    ring
  have hVx : (vIdx a cU s).length = 4 + 3 * n * (3 * n) + (a * n + u) := by
    simp only [vIdx, List.length_append, length_rep, hG, hU, ctx, length_wd, unary_length]
    ring
  have hVy : (vIdx b firstFrame s).length = 4 + 3 * n * (3 * n) + (b * n + v) := by
    simp only [vIdx, List.length_append, length_rep, hG, hV, ctx, length_wd, unary_length]
    ring
  have h2 : ((fun _ => unary 2 : Bits → Bits) s).length = 2 := unary_length 2
  unfold body pairArcs
  rw [hadj]
  cases adjC n es (a * n + u) (b * n + v)
  · simp only [Bool.false_eq_true, ↓reduceIte, encode_one, arcB_eq, hP, h2]
  · simp only [↓reduceIte, encode_two, arcB_eq, hP, hVx, hVy]

private def uBody (a : ℕ) (s : Bits) : Bits :=
  (List.range 3).flatMap fun b => loop cU (body a b) s

private def pairB (g : Bits) : Bits := (List.range 3).flatMap fun a => loop firstFrame (uBody a) g

private theorem polyPairB : IsPolyTime pairB :=
  polyFlatMap _ _ fun a => polyLoop polyFirstFrame
    (polyFlatMap _ _ fun b => polyLoop polyCU (polyBody a b))

private theorem pairB_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    pairB (ctx n es) = bitEncode ((List.range (3 * n)).flatMap fun x =>
      (List.range (3 * n)).flatMap fun y => pairArcs (3 * n) (adjC n es) x y) := by
  simp only [range_mul_flatMap, encode_flatMap]
  unfold pairB
  refine flatMap_congr' fun a _ => ?_
  rw [loop_eq, ctx, firstFrame_delimit, unary_length, ← ctx]
  refine flatMap_congr' fun u hu => ?_
  unfold uBody
  refine flatMap_congr' fun b _ => ?_
  rw [loop_eq, cU, afterFrame_delimit, ctx, firstFrame_delimit, unary_length, ← ctx]
  refine flatMap_congr' fun v hv => ?_
  exact body_eq (List.mem_range.1 hu) (List.mem_range.1 hv)

private def d1B : Bits → Bits :=
  loop (wd 9 2 1) (arcB (fun t => wd 9 3 4 (afterFrame t) ++ firstFrame t) fun _ => unary 1)

private def d3B : Bits → Bits :=
  loop (wd 1 2 1) (arcB (fun _ => unary 2) fun t => wd 18 5 5 (afterFrame t) ++ firstFrame t)

private def hubs : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 3), (2, 3)]

private def arcsB (g : Bits) : Bits := bitEncode hubs ++ (pairB g ++ (d1B g ++ d3B g))

private def jobsB : Bits → Bits :=
  rep (wd 19 7 6) fun t => delimit (rep (wd 9 3 2) (fun _ => delimit (bitEncode (1 : ℕ))) t)

private def build (g : Bits) : Bits :=
  delimit (bitEncode (wd 9 3 2 g).length) ++
    (delimit (jobsB g) ++ (delimit (arcsB g) ++ bitEncode (wd 36 12 7 g).length))

private theorem polyBuild : IsPolyTime build := by
  have hW := fun a b c => (polyWd a b c).comp polyNumber
  have hJ : IsPolyTime jobsB := polyRep (polyWd 19 7 6)
    ((polyRep (polyWd 9 3 2) (polyConst _)).comp polyDelimit)
  have hD1 : IsPolyTime d1B := polyLoop (polyWd 9 2 1)
    (polyArcB (polyAppend (polyAfterFrame.comp (polyWd 9 3 4)) polyFirstFrame) (polyConst _))
  have hD3 : IsPolyTime d3B := polyLoop (polyWd 1 2 1)
    (polyArcB (polyConst _) (polyAppend (polyAfterFrame.comp (polyWd 18 5 5)) polyFirstFrame))
  have hA : IsPolyTime arcsB := polyAppend (polyConst _) (polyAppend polyPairB (polyAppend hD1 hD3))
  exact polyPack (hW 9 3 2) (polyPack hJ (polyPack hA (hW 36 12 7)))

/-- The instance built from a graph on `n` vertices with edge list `es`. -/
private def inst (n : ℕ) (es : List (ℕ × ℕ)) : UnitFlowShopPrecedenceMakespanInstance :=
  (9 * (n * n) + 3 * n + 2,
    List.replicate (19 * (n * n) + 7 * n + 6) (List.replicate (9 * (n * n) + 3 * n + 2) 1),
    arcList (3 * n) (9 * (n * n) + 2 * n + 1) (n * n + 2 * n + 1) (adjC n es),
    36 * (n * n) + 12 * n + 7)

private theorem build_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    build (ctx n es) = bitEncode (inst n es) := by
  have hjobs : jobsB (ctx n es) = bitEncode (List.replicate (19 * (n * n) + 7 * n + 6)
      (List.replicate (9 * (n * n) + 3 * n + 2) (1 : ℕ))) := by
    rw [encode_replicate, encode_replicate, jobsB, rep_eq, rep_eq, ctx, length_wd, length_wd]
  have hd1 : d1B (ctx n es) = bitEncode ((List.range (9 * (n * n) + 2 * n + 1)).map fun d =>
      (4 + 3 * n * (3 * n) + 3 * n + d, 1)) := by
    rw [encode_map, d1B, loop_eq, ctx, length_wd]
    refine flatMap_congr' fun d _ => ?_
    rw [arcB_eq]
    simp only [List.length_append, afterFrame_delimit, firstFrame_delimit, length_wd,
      unary_length]
    congr 3
    ring
  have hd3 : d3B (ctx n es) = bitEncode ((List.range (n * n + 2 * n + 1)).map fun d =>
      (2, 4 + 3 * n * (3 * n) + 3 * n + (9 * (n * n) + 2 * n + 1) + d)) := by
    rw [encode_map, d3B, loop_eq, ctx, length_wd, Nat.one_mul]
    refine flatMap_congr' fun d _ => ?_
    rw [arcB_eq]
    simp only [List.length_append, afterFrame_delimit, firstFrame_delimit, length_wd,
      unary_length]
    congr 3
    ring
  have harcs : arcsB (ctx n es) = bitEncode (arcList (3 * n) (9 * (n * n) + 2 * n + 1)
      (n * n + 2 * n + 1) (adjC n es)) := by
    rw [arcList, encode_append, encode_append, encode_append, arcsB, pairB_eq, hd1, hd3,
      List.append_assoc, List.append_assoc]
    rfl
  rw [build, hjobs, harcs, ctx, length_wd, length_wd]
  rfl

/-! ### Correctness -/

private theorem correct (n : ℕ) (es : List (ℕ × ℕ)) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    col3Dec (encodeE n es) =
      unitFlowShopPrecedenceMakespanDec (build (readGraph none (encodeE n es))) := by
  have hsq : 3 * n * (3 * n) = 9 * (n * n) := by ring
  have hn : n ≤ n * n := Nat.le_mul_self n
  rw [read_encodeE, ← ctx, build_eq, inst,
    general (N := 3 * n) (k := n) (l := n * n - n) (M := 9 * (n * n) + 3 * n + 2)
      (c1 := 9 * (n * n) + 2 * n + 1) (c3 := n * n + 2 * n + 1)
      (J := 19 * (n * n) + 7 * n + 6) (K := 36 * (n * n) + 12 * n + 7) (adjC_irrefl n es)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true, decide_eq_true_iff, colorable_iff_clique]
  exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩

/-! ### Singleton machine sets -/

private abbrev singletonStages (m : ℕ) : List (List ℕ) := (List.range m).map fun s => [s]

private theorem singletonStages_length (m : ℕ) : (singletonStages m).length = m := by
  simp [singletonStages]

private theorem singletonStages_get (m : ℕ) (s : Fin (singletonStages m).length) :
    (singletonStages m).get s = [s.val] := by
  simp [singletonStages]

private theorem singletonStages_wellFormed {m : ℕ} (hm : 0 < m) :
    StagesWellFormed m (singletonStages m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · intro machines hmachines k hk
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmachines
    rw [List.mem_singleton.mp hk]
    exact List.mem_range.mp hs
  · rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro a _ b _ hab
    simpa using hab

private def singletonInstance (i : UnitFlowShopPrecedenceMakespanInstance) :
    MultiprocessorTaskFlowShopPrecedenceMakespanInstance :=
  (i.1, singletonStages i.1, i.2.1, i.2.2.1, i.2.2.2)

private theorem singletonInstance_wellFormed (i : UnitFlowShopPrecedenceMakespanInstance) :
    WellFormed (singletonInstance i) ↔ UnitFlowShopPrecedenceMakespan.WellFormed i := by
  change (StagesWellFormed i.1 (singletonStages i.1) ∧
    UnitJobs (singletonStages i.1).length i.2.1 ∧ _) ↔
    (0 < i.1 ∧ UnitJobs i.1 i.2.1 ∧ _)
  rw [singletonStages_length]
  constructor
  · rintro ⟨hs, hj, hp⟩
    refine ⟨Nat.pos_of_ne_zero ?_, hj, hp⟩
    intro h
    exact hs.1 (by simp [singletonStages, h])
  · rintro ⟨hm, hj, hp⟩
    exact ⟨singletonStages_wellFormed hm, hj, hp⟩

private theorem singletonSchedule_iff {m n : ℕ} {arcs : List (ℕ × ℕ)}
    (σ : Fin n → Fin (singletonStages m).length → ℕ) :
    IsMPTPrecedenceSchedule (singletonStages m) arcs σ ↔
      IsSchedule (singletonStages m).length n arcs (fun s j => σ j s) := by
  constructor
  · rintro ⟨⟨horder, hconflict⟩, hprec⟩
    refine ⟨?_, fun s hs j => horder j s hs, ?_⟩
    · intro s i j hij
      by_contra hne
      have hdisj := hconflict i s j s (fun h => hne (congrArg Prod.fst h))
        ⟨s.val, by rw [singletonStages_get]; simp⟩
      have : σ i s ≠ σ j s := by
        simpa only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] using hdisj
      exact this hij
    · intro i j hij s t
      exact (Finset.le_sup (f := fun u => σ i u + 1) (Finset.mem_univ s)).trans
        (hprec i j hij t)
  · rintro ⟨hinj, horder, hprec⟩
    refine ⟨⟨fun i s hs => horder s hs i, ?_⟩, ?_⟩
    · rintro i s j t hne ⟨k, hk, hk'⟩
      rw [singletonStages_get] at hk hk'
      have hks : k = s.val := List.mem_singleton.mp hk
      have hkt : k = t.val := List.mem_singleton.mp hk'
      have hst : s = t := Fin.ext (hks.symm.trans hkt)
      subst t
      simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton]
      exact fun he => hne (congrArg (·, s) (hinj s he))
    · intro i j hij t
      exact Finset.sup_le fun s _ => hprec i j hij s t

private theorem singletonInstance_feasible (i : UnitFlowShopPrecedenceMakespanInstance) :
    MultiprocessorTaskFlowShopPrecedenceMakespanFeasible (singletonInstance i) ↔
      UnitFlowShopPrecedenceMakespanFeasible i := by
  rcases i with ⟨m, jobs, arcs, bound⟩
  let e := finCongr (singletonStages_length m)
  constructor
  · rintro ⟨σ, hs, hb⟩
    obtain ⟨hinj, hstep, hprec⟩ := (singletonSchedule_iff σ).mp hs
    refine ⟨fun s j => σ j (e.symm s), ?_, ?_⟩
    · refine ⟨fun s => hinj (e.symm s), ?_, fun i j hij s t => hprec i j hij _ _⟩
      intro s hs j
      exact hstep (e.symm s) (by simpa [e, finCongr, singletonStages_length] using hs) j
    · intro s j
      exact (Finset.le_sup (f := fun u => σ j u + 1) (Finset.mem_univ (e.symm s))).trans (hb j)
  · rintro ⟨σ, ⟨hinj, hstep, hprec⟩, hb⟩
    refine ⟨fun j s => σ (e s) j, (singletonSchedule_iff _).mpr ?_, ?_⟩
    · refine ⟨fun s => hinj (e s), ?_, fun i j hij s t => hprec i j hij _ _⟩
      intro s hs j
      exact hstep (e s) (by simpa [e, finCongr, singletonStages_length] using hs) j
    · exact fun j => Finset.sup_le fun s _ => hb (e s) j

private theorem singletonInstance_dec (i : UnitFlowShopPrecedenceMakespanInstance) :
    multiprocessorTaskFlowShopPrecedenceMakespanDec (bitEncode (singletonInstance i)) =
      unitFlowShopPrecedenceMakespanDec (bitEncode i) := by
  simp [multiprocessorTaskFlowShopPrecedenceMakespanDec, unitFlowShopPrecedenceMakespanDec,
    singletonInstance_wellFormed, singletonInstance_feasible]

/-! ### Emitting the singleton stages -/

private def stagesB : Bits → Bits :=
  loop (wd 9 3 2) fun t => delimit (delimit (bitEncode (firstFrame t).length))

private def mptBuild (g : Bits) : Bits :=
  delimit (bitEncode (wd 9 3 2 g).length) ++ (delimit (stagesB g) ++ afterFrame (build g))

private theorem polyMptBuild : IsPolyTime mptBuild := by
  have hS : IsPolyTime stagesB :=
    polyLoop (polyWd 9 3 2) ((polyFirstFrame.comp polyNumber).comp (polyDelimit.comp polyDelimit))
  exact polyPack ((polyWd 9 3 2).comp polyNumber)
    (polyPack hS (polyBuild.comp polyAfterFrame))

private theorem mptBuild_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    mptBuild (ctx n es) = bitEncode (singletonInstance (inst n es)) := by
  have hst : stagesB (ctx n es) = bitEncode (singletonStages (9 * (n * n) + 3 * n + 2)) := by
    rw [singletonStages, encode_map, stagesB, loop_eq, ctx, length_wd]
    refine flatMap_congr' fun s _ => ?_
    rw [encode_one, firstFrame_delimit, unary_length]
  have hsplit : bitEncode (inst n es) =
      delimit (bitEncode (9 * (n * n) + 3 * n + 2)) ++ bitEncode (inst n es).2 := rfl
  rw [mptBuild, build_eq, hsplit, afterFrame_delimit, hst, ctx, length_wd]
  rfl

private theorem mptCorrect (n : ℕ) (es : List (ℕ × ℕ)) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    col3Dec (encodeE n es) =
      multiprocessorTaskFlowShopPrecedenceMakespanDec
        (mptBuild (readGraph none (encodeE n es))) := by
  rw [correct n es hb, read_encodeE, ← ctx, mptBuild_eq, singletonInstance_dec, build_eq]

private def reduction : Bits → Bits := (mptBuild ∘ readGraph none) ∘ reduceCol

private theorem polyReduction : IsPolyTime reduction := by
  have hpoly : IsPolyTime (mptBuild ∘ readGraph none) :=
    (polyScan readBit (fun _ => []) none).comp polyMptBuild
  exact isPolyTime_reduceCol.comp hpoly

private theorem reduction_correct (x : List Bool) :
    Cslib.CookLevin.satDec x = multiprocessorTaskFlowShopPrecedenceMakespanDec (reduction x) := by
  rw [satDec_eq_col3Dec_reduceCol, reduction, Function.comp_apply, Function.comp_apply,
    reduceCol]
  split
  · apply mptCorrect
    intro e he
    exact colSt_em_lt _ e (List.mem_reverse.mp he)
  · apply mptCorrect
    decide

end Helpers

/-- **SAT reduces to `FMPT|prec; p_ij = 1|C_max`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Brucker (2004), Chapter 11; Timkovsky (2003); Brucker and
Knust, *Complexity results for scheduling problems*. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskFlowShopPrecedenceMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskFlowShopPrecedenceMakespanDec
    := by
  exact ⟨reduction, polyReduction, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespan
