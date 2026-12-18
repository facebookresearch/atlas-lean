/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Evaluation from an implicit Boolean adjacency matrix

Gate names need not form a topological ordering. First materialize the directory by clocked
local machine executions, then make synchronous passes over all rows. A topological ranking
appears only in the correctness proof: it is not input to either phase.
-/

@[expose] public section
namespace Cslib.Circuit.MatrixPass
open Relation

/-- **Local read-only-input, binary-work-tape directory machine.**
A finite control inspects the current input symbol (none at the end) and work bit. It halts
with one answer, or supplies a new control, replacement work bit and two head directions.
An absent direction stays; false goes left and true goes right, clamped at either boundary.
The input includes the length and the gate query, never the circuit's data valuation.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7,
p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source specifies circuits by querying their descriptions. The bounded directory machine
is defined here. -/
structure Machine (q : ℕ) where
  start : Fin q
  step : Fin q → Option Bool → Bool → Bool ⊕ (Fin q × Bool × Option Bool × Option Bool)
private abbrev Config (q l w : ℕ) := Fin q × Fin (l+1) × Fin (w+1) × (Fin (w+1) → Bool)
private def slide {n} (p : Fin (n + 1)) : Option Bool → Fin (n+1)
  | none => p | some false => ⟨p.val-1,by omega⟩ | some true => ⟨min n (p.val+1),by omega⟩
private def tick {q} (M : Machine q) (s : List Bool) (w : ℕ) (c : Config q s.length w) :
    Bool ⊕ Config q s.length w :=
  let (u,i,j,tape) := c
  match M.step u s[i.val]? (tape j) with
  | .inl b => .inl b
  | .inr (u',b,di,dj) => .inr (u',slide i di,slide j dj,Function.update tape j b)
private def initial {q l w} (M : Machine q) : Config q l w := (M.start,0,0,fun _ => false)
private def clock (q l w : ℕ) := q*(l+1)*(w+1)*2^(w+1)
private def drive {C} (step : C → Bool ⊕ C) : ℕ → C → Bool × ℕ
  | 0,_ => (false,0)
  | n+1,c => match step c with
    | .inl b => (b,1)
    | .inr d => let z := drive step n d; (z.1,z.2+1)
private theorem time_le {C} (f : C → Bool ⊕ C) (n : ℕ) (c : C) : (drive f n c).2 ≤ n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => cases e : f c with
    | inl b => simp [drive,e]
    | inr d => simpa only [drive,e] using Nat.succ_le_succ (ih d)
private theorem hit_drive {C} (f : C → Bool ⊕ C) {a b : C} {k : ℕ}
    (path : RelatesInSteps (fun u v => f u = .inr v) a b k) (ans : Bool) (stop : f b = .inl ans)
    (fuel : ℕ) (enough : k < fuel) : (drive f fuel a).1 = ans := by
  induction path using RelatesInSteps.head_induction_on generalizing fuel with
  | hrefl => cases fuel <;> simp_all [drive]
  | hhead h _ ih => cases fuel with
    | zero => omega
    | succ n => simp [drive,h,ih n (by omega)]

/-- **Finite halting semantics for a directory bit.**
There is a path of local transitions from the blank initial work tape to a state returning
the specified answer. There are $w+1$ work cells, with $w=0$ still giving one cell. This
predicate imposes no running-time bound on a directory promised to halt.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7,
p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source specifies circuits by querying their descriptions. The finite halting semantics
are defined here. -/
@[no_expose] def Halts {q} (M : Machine q) (s : List Bool) (w : ℕ) (ans : Bool) : Prop :=
  ∃ c, ReflTransGen (fun u v => tick M s w u = .inr v) (initial M) c ∧ tick M s w c = .inl ans

/-- **Run a bit query, charging its input length and local inspections.**
A query receives a copy of its read-only word. Clock the local machine by the number of
possible configurations and default to false if no verdict appears. A halting computation
needs no time promise in addition to its bound on work cells.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7,
p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source specifies circuits by querying their descriptions. The query clock and charges are
specified here. -/
@[no_expose] def query {q} (M : Machine q) (s : List Bool) (w : ℕ) : Bool × ℕ :=
  let v := drive (tick M s w) (clock q s.length w) (initial M)
  (v.1,s.length+1+v.2)

/-- **The clock captures every halting bit of the implicit description.**
For a word of length $l$ and $q$ control states, the local query costs at most
$l+1+q(l+1)(w+1)2^{w+1}$. If it halts, the result is unchanged by installing that clock.
The factors count control, the read head, the work head and the full binary work tape.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7,
p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source specifies circuits by querying their descriptions. The finite-configuration clock
is proved here. -/
theorem query_bound {q} (M : Machine q) (s : List Bool) (w : ℕ) (b : Bool) :
    (Halts M s w b → (query M s w).1 = b) ∧
      (query M s w).2 ≤ s.length+1+q*(s.length+1)*(w+1)*2^(w+1) := by
  constructor
  · rintro ⟨c,reach,stop⟩; obtain ⟨k,path,h⟩ := reach.relatesInSteps_lt_encard
    have all := Set.encard_le_encard (Set.subset_univ {y | ReflTransGen
      (fun u v => tick M s w u = .inr v) (initial M) y})
    rw [Set.encard_univ,ENat.card_eq_coe_fintype_card] at all
    have cfg : Fintype.card (Config q s.length w) = clock q s.length w := by
      simp [Config,clock,Fintype.card_prod,Nat.mul_assoc]
    rw [cfg] at all
    exact hit_drive _ path b stop _ (by exact_mod_cast h.trans_le all)
  · exact Nat.add_le_add_left (time_le ..) _

/-- **A materialized row of a labelled Boolean adjacency matrix.**
Use conjunction when `allPins` is true, disjunction otherwise; `invert` negates the result.
Two selector vectors name the input bits and internal gate predecessors. A marked row is an
output; one output marker suffices for a decision circuit. Empty conjunction/disjunction gives
constants, and a one-bit disjunction with inversion gives NOT. Slots may be padded with zeros.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7,
p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source specifies circuits by querying their descriptions. The row encoding is defined
here. -/
structure Row (m n : ℕ) where
  allPins : Bool
  invert : Bool
  marked : Bool
  gates : Vector Bool m
  inputs : Vector Bool n
  deriving DecidableEq

private def packet (n tag i j : ℕ) := List.replicate n true ++ false :: (List.replicate tag true ++
  false :: (List.replicate i true ++ false :: List.replicate j true))
private theorem packet_len (n tag i j : ℕ) : (packet n tag i j).length = n+tag+i+j+3 := by
  simp [packet]; omega
private def probes (m n : ℕ) (row : Fin m → Row m n) (i : Fin m) (tag j : ℕ) : Bool :=
  match tag with
  | 0 => (row i).allPins | 1 => (row i).invert | 2 => (row i).marked
  | 3 => ((row i).gates.toArray[j]?).getD false
  | _ => ((row i).inputs.toArray[j]?).getD false

/-- **Uniformity promise on the supplied size bound and local bit program.**
The $m$ slots are an available capacity, with dummy unmarked zero rows if necessary; no
assumption gives a topological ordering. Tag 0, 1 or 2 asks for a gate's conjunction,
inversion or output flag; tag 3 or 4 asks for one internal or input incidence bit. Each word
contains the input length and query indices in delimited unary. The machine must actually halt
with the indicated bit in its work window. No cost or oracle for circuit evaluation is assumed.

Source: explicit padded format for Arora–Barak, joint 8 January 2007 draft, §6.1,
Definition 6.5 and Theorem 6.7, p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>.
Capacity and the work bound are supplied; this does not construct a size transducer for them. -/
@[no_expose] def Describes {q m n} (M : Machine q) (w : ℕ) (rows : Fin m → Row m n) : Prop :=
  ∀ i tag j, tag ≤ 4 → (tag ≤ 2 → j = 0) → (tag = 3 → j < m) → (tag = 4 → j < n) →
    Halts M (packet n tag i.val j) w (probes m n rows i tag j)

private def gather {α : Type} (N : ℕ) (f : Fin N → α × ℕ) : Vector α N × ℕ :=
  let a := Vector.ofFn f
  (a.map Prod.fst,a.toList.foldr (fun v cost => v.2+1+cost) 0)
private theorem fold_bound {α : Type} (l : List (α × ℕ)) (B : ℕ) (h : ∀ a ∈ l, a.2 ≤ B) :
    l.foldr (fun v c => v.2+1+c) 0 ≤ l.length*(B+1) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p (by simp); have hl := ih (fun a ha => h a (by simp [ha]))
    simp only [List.foldr_cons,List.length_cons,Nat.succ_mul]; omega
private theorem gathered {α : Type} (N : ℕ) (f : Fin N → α × ℕ) (B : ℕ) (h : ∀ i, (f i).2 ≤ B) :
    (∀ i : Fin N, (gather N f).1[i] = (f i).1) ∧ (gather N f).2 ≤ N*(B+1) := by
  constructor
  · simp [gather]
  · have hl := fold_bound (Vector.ofFn f).toList B (by
      intro a ha; obtain ⟨i,hi,eq⟩ := List.getElem_of_mem ha
      subst a; simpa using h ⟨i,by simpa using hi⟩)
    simpa [gather] using hl
private def rowRead {q} (M : Machine q) (w n m : ℕ) (i : Fin m) : Row m n × ℕ :=
  let ask t j := query M (packet n t i.val j) w
  let a := ask 0 0; let b := ask 1 0; let c := ask 2 0
  let g := gather m fun j => ask 3 j.val; let x := gather n fun j => ask 4 j.val
  (⟨a.1,b.1,c.1,g.1,x.1⟩,a.2+b.2+c.2+g.2+x.2+3)
private def load {q} (M : Machine q) (w n m : ℕ) := gather m (rowRead M w n m)
private def cellCap (q w n m : ℕ) :=
  let l := 2*(n+m)+8
  l+q*l*(w+1)*2^(w+1)
private theorem read_cap {q} (M : Machine q) (w n m : ℕ) (i : Fin m) (t j : ℕ)
    (ht : t ≤ 4) (hj : j ≤ n + m) : (query M (packet n t i.val j) w).2 ≤ cellCap q w n m := by
  have le : (packet n t i.val j).length+1 ≤ 2*(n+m)+8 := by rw [packet_len]; omega
  exact (query_bound M _ w false).2.trans (Nat.add_le_add le (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))))
private theorem row_cap {q} (M : Machine q) (w n m : ℕ) (i : Fin m) :
    (rowRead M w n m i).2 ≤ (m+n+3)*(cellCap q w n m+1) := by
  let B := cellCap q w n m
  have g := (gathered m (fun j => query M (packet n 3 i.val j.val) w) B
    (fun j => read_cap M w n m i _ _ (by decide) (by omega))).2
  have x := (gathered n (fun j => query M (packet n 4 i.val j.val) w) B
    (fun j => read_cap M w n m i _ _ (by decide) (by omega))).2
  have base (t : ℕ) (ht : t ≤ 4) := read_cap M w n m i t 0 ht (by omega)
  change _ + _ + _ + _ + _ + 3 ≤ _
  dsimp only [rowRead]; change _ ≤ (m+n+3)*(B+1); rw [Nat.add_mul,Nat.add_mul]
  have h0 : _ ≤ B := base 0 (by decide); have h1 : _ ≤ B := base 1 (by decide)
  have h2 : _ ≤ B := base 2 (by decide); omega
private theorem row_ok {q m n} (M : Machine q) (w : ℕ) (rows : Fin m → Row m n)
    (desc : Describes M w rows) (i : Fin m) : (rowRead M w n m i).1 = rows i := by
  let get (t j : ℕ) := query M (packet n t i.val j) w
  have yes (t j : ℕ) (ht : t ≤ 4) (h0 : t ≤ 2 → j = 0) (h3 : t = 3 → j < m)
      (h4 : t = 4 → j < n) : (get t j).1 = probes m n rows i t j :=
    (query_bound ..).1 (desc i t j ht h0 h3 h4)
  have g := (gathered m (fun j => get 3 j.val) _
    (fun j => read_cap M w n m i _ _ (by decide) (by omega))).1
  have x := (gathered n (fun j => get 4 j.val) _
    (fun j => read_cap M w n m i _ _ (by decide) (by omega))).1
  have flags (t : ℕ) (ht : t ≤ 2) := yes t 0 (by omega) (by simp) (by omega) (by omega)
  cases h : rows i
  dsimp only [rowRead]; congr 1
  · exact (flags 0 (by decide)).trans (by simp [probes,h])
  · exact (flags 1 (by decide)).trans (by simp [probes,h])
  · exact (flags 2 (by decide)).trans (by simp [probes,h])
  · apply Vector.ext; intro j hj
    have e := (g ⟨j,hj⟩).trans (yes 3 j (by decide) (by omega) (by omega) (by omega))
    simpa [get,probes,h,hj] using e
  · apply Vector.ext; intro j hj
    have e := (x ⟨j,hj⟩).trans (yes 4 j (by decide) (by omega) (by omega) (by omega))
    simpa [get,probes,h,hj] using e

private def combine (isAnd a b : Bool) : Bool := if isAnd then a && b else a || b
private def pins {s} (isAnd : Bool) (mask : Vector Bool s) (vals : Fin s → Bool) : Bool :=
  let dst := Vector.ofFn fun j : Fin s => if mask[j] then vals j else isAnd
  if isAnd then dst.toList.all id else dst.toList.any id
private def gate {m n} (r : Row m n) (x : Fin n → Bool) (v : Fin m → Bool) : Bool :=
  let y := combine r.allPins (pins r.allPins r.gates v) (pins r.allPins r.inputs x)
  if r.invert then !y else y
private theorem gate_congr {m n} (r : Row m n) (x : Fin n → Bool) (v u : Fin m → Bool)
    (h : ∀ j : Fin m, r.gates[j] = true → v j = u j) : gate r x v = gate r x u := by
  have masked : (fun j : Fin m => if r.gates[j] then v j else r.allPins) =
      (fun j : Fin m => if r.gates[j] then u j else r.allPins) := by
    funext j; cases e : r.gates[j] <;> simp_all
  simp only [gate,pins,masked]
private def levels {m n} (rows : Fin m → Row m n) (x : Fin n → Bool) : ℕ → Fin m → Bool
  | 0 => fun _ => false | k+1 => fun i => gate (rows i) x (levels rows x k)
private theorem stable {m n} (rows : Fin m → Row m n) (x : Fin n → Bool) (rank : Fin m → Fin m)
    (dag : ∀ i j : Fin m, (rows i).gates[j] = true → rank j < rank i)
    (k more : ℕ) (i : Fin m) (h : (rank i).val < k) :
    levels rows x (k+more) i = levels rows x k i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih => rw [Nat.succ_add]; apply gate_congr; intro j edge
                 exact ih j (by have := dag i j edge; omega)

/-- **Circuit value as simultaneous Boolean equations.**
An assignment solves the matrix when every gate equals its row applied to that same assignment
and the supplied input. This definition does not refer to the algorithm, evaluation order or a
ranking. A ranking is needed for the existence and uniqueness theorem, not as an input.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7,
p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source specifies circuits by querying their descriptions. The simultaneous valuation
equations are defined here. -/
@[no_expose] def Solves {m n} (rows : Fin m → Row m n) (x : Fin n → Bool) (v : Fin m → Bool) :=
  ∀ i, v i = gate (rows i) x v
private theorem unique_levels {m n} (rows : Fin m → Row m n) (x : Fin n → Bool)
    (rank : Fin m → Fin m) (dag : ∀ i j : Fin m, (rows i).gates[j] = true → rank j < rank i) :
    ∀ v, Solves rows x v ↔ v = levels rows x m := by
  intro v; constructor
  · intro sol; have eq (k : ℕ) (i : Fin m) (h : (rank i).val < k) : v i = levels rows x k i := by
                  induction k generalizing i with
                  | zero => omega
                  | succ k ih => rw [sol i]; apply gate_congr; intro j edge
                                 exact ih j (by have := dag i j edge; omega)
    funext i; exact eq m i (rank i).isLt
  · rintro rfl i; exact (stable rows x rank dag m 1 i (rank i).isLt).symm
private def fill {m n} (table : Vector (Row m n) m) (x : Vector Bool n) : ℕ → Vector Bool m × ℕ
  | 0 => (Vector.replicate m false,m)
  | k+1 =>
    let (v,c) := fill table x k
    let (u,d) := gather m fun i => (gate table[i] (fun j => x[j]) (fun j => v[j]),m+n+1)
    (u,c+d)
private theorem filled {m n} (table : Vector (Row m n) m) (x : Vector Bool n) (k : ℕ) :
    (∀ i : Fin m, (fill table x k).1[i] = levels (fun j : Fin m => table[j]) (fun j => x[j]) k i) ∧
    (fill table x k).2 ≤ m+k*(m*(m+n+2)) := by
  induction k with
  | zero => simp [fill,levels]
  | succ k ih =>
    have gathered' := gathered m (fun i : Fin m =>
      (gate table[i] (fun j => x[j]) (fun j => (fill table x k).1[j]),m+n+1)) (m+n+1) (by simp)
    constructor
    · intro i; change (gather _ _).1[i] = _; rw [gathered'.1 i]
      apply gate_congr; intro j _; exact ih.1 j
    · rw [Nat.succ_mul]; exact (Nat.add_le_add ih.2 gathered'.2).trans (by rw [Nat.add_assoc])

/-- **Run simultaneous evaluation passes over the materialized circuit.**
Return all gate values and their scan charge. Initialize one false bit per slot; each pass
uses only the preceding vector, scans both incidence masks, and writes one result per row.
Run one pass per gate slot. The charged operations are indexed mask/bit inspections, fixed
Boolean work per inspection and vector writes; no precomputed ordering is requested.

Source: polynomial evaluation construction for the converse of Arora–Barak, 8 January 2007
joint draft, §6.1, Theorem 6.7, p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>.
Repeated passes implement the source's evaluation step when gate labels are not topological. -/
@[no_expose] def passes {m n} (table : Vector (Row m n) m) (x : Vector Bool n) := fill table x m

/-- **Run the implicit-matrix evaluator, including directory generation.**
Given the input valuation and slot capacity, execute the bit machine for each flag and
incidence entry, retaining its answers in vectors. Evaluate these rows, then test whether any
marked output is true. The returned count includes constructing the unary queries, their local
transitions, storing the matrix, and evaluating it. It is not Lean runtime or a TM bit-time bound.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7,
p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source specifies circuits by querying their descriptions. The evaluator and its
accounting for matrix construction are defined here. -/
@[no_expose] def evaluate {q n} (M : Machine q) (w m : ℕ) (x : Vector Bool n) : Bool × ℕ :=
  let z := load M w n m
  let v := passes z.1 x
  ((List.ofFn fun i : Fin m => z.1[i].marked && v.1[i]).any id,z.2+v.2+m+1)

/-- **The answer is the unique circuit value, with polynomial generation and scan cost.**
Suppose the directory machine halts with the prescribed matrix bits and internal edges
strictly decrease a ranking in the $m$ slots. Then a unique satisfying valuation exists and
the algorithm accepts exactly if it makes a marked output true. Each input-dependent query
has length plus one at most $l=2(n+m)+8$ and costs at most $b=l+ql(w+1)2^{w+1}$. The displayed
bound sums all directory queries and $m$ full matrix passes. In particular, with fixed finite
control, polynomial capacity and logarithmically many work cells, this cost is polynomial.

Source: Arora–Barak, 8 January 2007 joint draft, §6.1, Definition 6.5 and converse of
Theorem 6.7, p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the
padded matrix construction, not equivalence of canonical machine complexity classes. -/
theorem evaluate_correct {q m n} (M : Machine q) (w : ℕ) (rows : Fin m → Row m n)
    (desc : Describes M w rows) (rank : Fin m → Fin m)
    (dag : ∀ i j : Fin m, (rows i).gates[j] = true → rank j < rank i) (x : Vector Bool n) :
    let L := 2*(n+m)+8
    let B := L+q*L*(w+1)*2^(w+1)
    (∃! v : Fin m → Bool, Solves rows (fun j => x[j]) v) ∧
    ((evaluate M w m x).1 = true ↔ ∃ v : Fin m → Bool, Solves rows (fun j => x[j]) v ∧
      ∃ i : Fin m, (rows i).marked = true ∧ v i = true) ∧
    (evaluate M w m x).2 ≤ m*((m+n+3)*(B+1)+1)+m+m*(m*(m+n+2))+m+1 := by
  let table := (load M w n m).1
  have gatherRows := gathered m (rowRead M w n m) _ (row_cap M w n m)
  have rowEq (i : Fin m) : table[i] = rows i := (gatherRows.1 i).trans (row_ok M w rows desc i)
  have val := filled table x m
  simp only [rowEq] at val
  let solution := levels rows (fun i => x[i]) m
  have sol := unique_levels rows (fun j => x[j]) rank dag
  have correct (i : Fin m) : (passes table x).1[i] = solution i := val.1 i
  refine ⟨⟨solution,(sol _).mpr rfl,fun v h => (sol v).mp h⟩,?_,?_⟩
  · change (List.ofFn fun i : Fin m => table[i].marked && (passes table x).1[i]).any id = true ↔ _
    simp only [rowEq,correct,List.any_eq_true,List.mem_ofFn,id_eq]
    constructor
    · rintro ⟨a,⟨i,rfl⟩,pass⟩; exact ⟨solution,(sol _).mpr rfl,i,Bool.and_eq_true_iff.mp pass⟩
    · rintro ⟨v,h,i,label,ok⟩; have same := (sol v).mp h; change v = solution at same; subst v
      exact ⟨true,⟨i,by simp [label,ok]⟩,rfl⟩
  · have cost := gatherRows.2; have count := val.2
    change (load M w n m).2 + (fill table x m).2 + m+1 ≤ _
    exact Nat.add_le_add_right (Nat.add_le_add_right ((Nat.add_le_add cost count).trans
      (by dsimp [load,cellCap]; omega)) _) _

/-- **Binary size field of an implicit circuit family.**
Tag 5 asks for one bit of SIZE, least significant first. Specify a width $s$ containing the
true gate count $m$, and require the same bounded machine to halt correctly on all $s$ queries.
It need not answer any TYPE or EDGE query yet to recover the number of actual gate rows.

Source: SIZE in Arora–Barak, joint 8 January 2007 draft, §6.1, Definition 6.5, p. 104,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The word framing is defined here. -/
@[no_expose] def SizeBits {q} (M : Machine q) (w n s m : ℕ) := m < 2 ^ s ∧
  ∀ i : Fin s, Halts M (packet n 5 0 i.val) w (m.testBit i.val)
private def loadSize {q} (M : Machine q) (w n s : ℕ) : ℕ × ℕ :=
  let z := gather s fun i => query M (packet n 5 0 i.val) w
  ((BitVec.ofBoolListLE z.1.toList).toNat,z.2+s+1)
private def sizeCap (q w n s : ℕ) :=
  let a := n+s+9
  s*(a+q*a*(w+1)*2^(w+1)+1)+s+1
private theorem size_ok {q} (M : Machine q) (w n s m : ℕ) (h : SizeBits M w n s m) :
    (loadSize M w n s).1 = m ∧ (loadSize M w n s).2 ≤ sizeCap q w n s := by
  let a := n+s+9
  let bits := gather s fun i => query M (packet n 5 0 i.val) w
  have gs := gathered s (fun i => query M (packet n 5 0 i.val) w) (a+q*a*(w+1)*2^(w+1))
    (fun i => by
      have le : (packet n 5 0 i.val).length+1 ≤ a := by rw [packet_len]; dsimp [a]; omega
      exact (query_bound M _ w false).2.trans (Nat.add_le_add le (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)))))
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    change (BitVec.ofBoolListLE bits.1.toList).toNat.testBit i = _
    rw [BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
    by_cases hi : i < s
    · rw [List.getElem?_eq_getElem (by simpa using hi),Option.getD_some,Vector.getElem_toList]
      exact (gs.1 ⟨i,hi⟩).trans ((query_bound ..).1 (h.2 ⟨i,hi⟩))
    · have large := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ i by omega)
      have out : bits.1.toList.length ≤ i := by simpa using Nat.le_of_not_gt hi
      simp [List.getElem?_eq_none out,
        Nat.testBit_lt_two_pow (h.1.trans_le large)]
  · exact Nat.add_le_add_right (Nat.add_le_add_right gs.2 _) _

/-- **Evaluate after obtaining the row count from the directory itself.**
Only an upper width for the binary size field is supplied. Run the size queries, decode the
word, then run the matrix evaluator at that exact gate count. Charge also for consuming all
size bits and dispatching the evaluator.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7,
p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source specifies circuits by querying their descriptions. This algorithm obtains the row
count by reading the size bits. -/
@[no_expose] def decideOutput {q n} (M : Machine q) (w s : ℕ) (x : Vector Bool n) : Bool × ℕ :=
  let z := loadSize M w n s
  let result := evaluate M w z.1 x
  (result.1,z.2+result.2)

/-- **Polynomial evaluation of the complete implicit description.**
Suppose the directory computes the size bits and all matrix bits in the specified work window.
The algorithm needs neither the value of SIZE nor a ranking as input. On acyclic descriptions
it accepts iff a solution to the gate equations makes some marked output true. The count
includes the extra size queries as well as matrix construction and evaluation. All factors are
polynomial in $n,m,s,q,w+1,2^{w+1}$; hence a logspace work bound and polynomial gate count
with polynomially bounded supplied size width suffice in this model.

Source: Arora–Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7, p. 104,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The binary SIZE field is implemented
here; no conversion to canonical gate-list CVP or canonical TM class equality is claimed. -/
theorem implicit_correct {q m n} (M : Machine q) (w s : ℕ) (rows : Fin m → Row m n)
    (sz : SizeBits M w n s m) (desc : Describes M w rows) (rank : Fin m → Fin m)
    (dag : ∀ i j : Fin m, (rows i).gates[j] = true → rank j < rank i) (x : Vector Bool n) :
    let L := 2*(n+m)+8
    let B := L+q*L*(w+1)*2^(w+1)
    let A := n+s+9
    ((decideOutput M w s x).1 = true ↔ ∃ v : Fin m → Bool, Solves rows (fun j => x[j]) v ∧
      ∃ i : Fin m, (rows i).marked = true ∧ v i = true) ∧
      (decideOutput M w s x).2 ≤ (s*(A+q*A*(w+1)*2^(w+1)+1)+s+1) +
        (m*((m+n+3)*(B+1)+1)+m+m*(m*(m+n+2))+m+1) := by
  have cert := size_ok M w n s m sz
  obtain ⟨_,yes,cost⟩ := evaluate_correct M w rows desc rank dag x
  simp only [decideOutput,cert.1]; exact ⟨yes,Nat.add_le_add cert.2 cost⟩

end Cslib.Circuit.MatrixPass
