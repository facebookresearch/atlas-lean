/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-!
# An oblivious sweep schedule for finite-horizon decisions

One packed tape column holds all simulated tracks at a single address. A sweep reads one column,
updates finite registers and writes one column per visit. The list of processed cells is the
other side of the physical head, in reverse order, so a turnaround never copies or reverses a
tape. The returned movement log is observational and is not work storage.
-/

@[expose] public section
namespace Cslib.Complexity.ObliviousSweep

private abbrev Sym := Option Bool
private abbrev Move := Option Bool
private abbrev Track (k : ℕ) := Option (Fin k)
private abbrev Row (k : ℕ) := Track k → Sym
private abbrev Marks (k : ℕ) := Track k → Bool
private abbrev Cell (k : ℕ) := Bool × Row k × Marks k
private abbrev Temp (k : ℕ) := Bool × Row k × Marks k × Marks k
private abbrev Event := Move × Move × Move
private abbrev State (Q : Type) (k : ℕ) := Q × (Track k → ℕ) × (ℕ → Row k)

/-- **Local decision machine with one input track and finitely many work tracks.**
There are $k$ binary work tapes with a distinct blank, plus a read-only input. The absent track
index means input; a present index chooses a work tape. Inspect the scanned symbols, change
control, write one symbol on each work tape and move each head (absent = stay, false = left,
true = right). Left motion at the origin stays there. A recorded verdict makes the machine
stationary. For finite control this is a fixed finite local directory.

Source: model defined here for Arora–Barak, 8 January 2007 joint draft, §1.2, Claim 1.9 and
Remark 1.10, pp. 20–21, <https://theory.cs.princeton.edu/complexity/book.pdf>. We treat a
Boolean decision, with a single final output write, rather than an arbitrary output transducer. -/
structure Machine (Q : Type) (k : ℕ) where
  start : Q
  verdict : Q → Option Bool
  act : Q → (Option (Fin k) → Option Bool) →
    Q × (Fin k → Option Bool) × (Option (Fin k) → Option Bool)

private def dest (j : ℕ) : Move → ℕ | none => j | some false => j-1 | some true => j+1
private def command {Q k} (M : Machine Q k) (q : Q) (r : Row k) :=
  if (M.verdict q).isSome then (q, fun i => r (some i), fun _ : Track k => none) else M.act q r
private def paint {k} (old : Row k) (marks : Marks k) (new : Fin k → Sym) : Row k
  | none => old none
  | some i => if marks (some i) then new i else old (some i)
private def marked {k} (h : Track k → ℕ) (j : ℕ) : Marks k := fun i => h i == j
private def readHeads {Q k} (s : State Q k) : Row k := fun i => s.2.2 (s.2.1 i) i
private def step {Q k} (M : Machine Q k) (s : State Q k) : State Q k :=
  let a := command M s.1 (readHeads s)
  (a.1,fun i => dest (s.2.1 i) (a.2.2 i),fun j => paint (s.2.2 j) (marked s.2.1 j) a.2.1)
private def init {Q k} (M : Machine Q k) (x : List Bool) : State Q k :=
  (M.start,fun _ => 0,fun j i => match i with | none => x[j]? | some _ => none)
private def pack {Q k} (s : State Q k) (j : ℕ) : Cell k := (j == 0,s.2.2 j,marked s.2.1 j)
private def cols {A : Type} (f : ℕ → A) : ℕ → ℕ → List A
  | _,0 => [] | j,n+1 => f j :: cols f (j+1) n
private theorem cols_len {A} (f : ℕ → A) (j n) : (cols f j n).length = n := by
  induction n generalizing j with | zero => rfl | succ n ih => simp [cols,ih]
private theorem snoc {A} (f : ℕ → A) (j n) : cols f j (n+1) = cols f j n ++ [f (j+n)] := by
  induction n generalizing j with
  | zero => simp [cols]
  | succ n ih =>
    change f j :: cols f (j+1) (n+1) = f j :: (cols f (j+1) n ++ [f (j+(n+1))])
    rw [ih,show j+1+n = j+(n+1) by omega]

-- Direction true means increasing addresses. An end column is visited but the head stays on it
-- at turnaround. On preload the input head advances every visit, even over trailing blanks.
private def event (load dir last : Bool) : Event :=
  (if load then some true else none,if last then none else some dir,none)
private def motion (load dir : Bool) : ℕ → List Event
  | 0 => [] | n+1 => event load dir (n == 0) :: motion load dir n
private theorem motion_len (p b : Bool) (n) : (motion p b n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [motion,ih]
private def walk {A B R : Type} (load dir : Bool) (f : R → A → R × B) :
    R → List A → List B → (R × List B) × List Event
  | r,[],done => ((r,done),[])
  | r,a::s,done =>
    let (r',b) := f r a
    let z := walk load dir f r' s (b::done)
    (z.1,event load dir s.isEmpty :: z.2)
private theorem forward {A B R} (p dir : Bool) (f : R → A → R × B) (r : ℕ → R)
    (a : ℕ → A) (b : ℕ → B) (localStep : ∀ j, f (r j) (a j) = (r (j + 1), b j))
    (lo n : ℕ) (done : List B) :
    walk p dir f (r lo) (cols a lo n) done =
      ((r (lo+n),(cols b lo n).reverse ++ done),motion p dir n) := by
  induction n generalizing lo done with
  | zero => simp [walk,cols,motion]
  | succ n ih =>
    have emp : (cols a (lo+1) n).isEmpty = (n == 0) := by cases n <;> rfl
    simp only [cols,walk,localStep,ih,motion,emp,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append]
    rw [show lo+1+n = lo+(n+1) by omega]
private theorem backward {A B R} (p dir : Bool) (f : R → A → R × B) (r : ℕ → R)
    (a : ℕ → A) (b : ℕ → B) (localStep : ∀ j, f (r (j + 1)) (a j) = (r j, b j))
    (lo n : ℕ) (done : List B) : walk p dir f (r (lo+n)) (cols a lo n).reverse done =
      ((r lo,cols b lo n ++ done),motion p dir n) := by
  induction n generalizing done with
  | zero => simp [walk,cols,motion]
  | succ n ih =>
    have emp : (cols a lo n).reverse.isEmpty = (n == 0) := by cases n <;> simp [cols]
    rw [snoc a,List.reverse_append]
    change walk p dir f (r (lo+n+1)) (a (lo+n)::(cols a lo n).reverse) done = _
    simp only [walk,localStep,ih,emp,motion,snoc b lo n,List.append_assoc,
      List.cons_append,List.nil_append]
private def gather {k} (r : Row k) (a : Cell k) : Row k × Cell k :=
  (fun i => if a.2.2 i then a.2.1 i else r i,a)
private def partialRow {Q k} (s : State Q k) (j : ℕ) : Row k :=
  fun i => if s.2.1 i < j then readHeads s i else none
private theorem gathering {Q k} (s : State Q k) (j) :
    gather (partialRow s j) (pack s j) = (partialRow s (j+1),pack s j) := by
  refine Prod.ext ?_ rfl; funext i; by_cases e : s.2.1 i = j
  · simp [gather,partialRow,pack,marked,e,readHeads]
  · have less : (s.2.1 i < j+1) ↔ s.2.1 i < j := by omega
    by_cases lt : s.2.1 i < j <;> simp [gather,partialRow,pack,marked,e,lt,less]
private def rewriteL {k} (new : Fin k → Sym) (dir : Track k → Move) (carry : Marks k)
    (a : Cell k) : Marks k × Temp k :=
  let tag := a.2.2
  ((fun i => tag i && dir i == some false),a.1,paint a.2.1 tag new,
    (fun i => carry i || (tag i && (dir i == none || (a.1 && dir i == some false)))),
    (fun i => tag i && dir i == some true))
private def rewriteR {k} (carry : Marks k) (a : Temp k) : Marks k × Cell k :=
  (a.2.2.2,a.1,a.2.1,fun i => a.2.2.1 i || carry i)
private def leftAt {k} (h : Track k → ℕ) (d : Track k → Move) (j : ℕ) : Marks k :=
  fun i => (h i == j) && d i == some false
private def rightAt {k} (h : Track k → ℕ) (d : Track k → Move) (j : ℕ) : Marks k :=
  fun i => (h i + 1 == j) && d i == some true
private def tempAt {Q k} (s : State Q k) (new : Fin k → Sym) (d : Track k → Move) (j) :=
  (rewriteL new d (leftAt s.2.1 d (j+1)) (pack s j)).2
private theorem writingL {Q k} (s : State Q k) (new d j) :
    rewriteL new d (leftAt s.2.1 d (j+1)) (pack s j) = (leftAt s.2.1 d j,tempAt s new d j) := rfl
private theorem writingR {Q k} (M : Machine Q k) (s : State Q k) (j : ℕ) :
    let a := command M s.1 (readHeads s)
    rewriteR (rightAt s.2.1 a.2.2 j) (tempAt s a.2.1 a.2.2 j) =
      (rightAt s.2.1 a.2.2 (j+1),pack (step M s) j) := by
  let a := command M s.1 (readHeads s)
  apply Prod.ext
  · funext i; change ((s.2.1 i == j) && _) = ((s.2.1 i+1 == j+1) && _); simp
  · refine Prod.ext rfl (Prod.ext rfl ?_); funext i
    change (((s.2.1 i == j+1) && a.2.2 i == some false) ||
      ((s.2.1 i == j) && (a.2.2 i == none || ((j == 0) && a.2.2 i == some false))) ||
      ((s.2.1 i+1 == j) && a.2.2 i == some true)) = (dest (s.2.1 i) (a.2.2 i) == j)
    cases h : a.2.2 i with
    | none => simp [dest]
    | some b => cases b <;> apply Bool.eq_iff_iff.mpr <;> simp [dest]; omega

private def quiet {A : Type} (_ : Unit) (a : A) := ((),a)
private def epoch {Q k} (M : Machine Q k) (q : Q) (t : List (Cell k)) :=
  let g := walk false true gather (fun _ => none) t []
  let a := command M q g.1.1
  let l := walk false false (rewriteL a.2.1 a.2.2) (fun _ => false) g.1.2 []
  let r := walk false true rewriteR (fun _ => false) l.1.2 []
  let z := walk false false quiet () r.1.2 []
  ((a.1,z.1.2),g.2 ++ l.2 ++ r.2 ++ z.2)
private def epochLog (W : ℕ) := motion false true W ++ motion false false W ++
  motion false true W ++ motion false false W
private theorem epoch_ok {Q k} (M : Machine Q k) (s : State Q k) (W : ℕ)
    (inRange : ∀ i, s.2.1 i < W) : epoch M s.1 (cols (pack s) 0 W) =
      (((step M s).1,cols (pack (step M s)) 0 W),epochLog W) := by
  let a := command M s.1 (readHeads s)
  have g := forward false true gather (partialRow s) (pack s) (pack s) (gathering s) 0 W []
  have endRow : partialRow s W = readHeads s := by funext i; simp [partialRow,inRange]
  have beginRow : partialRow s 0 = fun _ => none := by funext i; simp [partialRow]
  simp only [Nat.zero_add,List.append_nil,endRow,beginRow] at g
  have l := backward false false (rewriteL a.2.1 a.2.2) (leftAt s.2.1 a.2.2) (pack s)
    (tempAt s a.2.1 a.2.2) (writingL s a.2.1 a.2.2) 0 W []
  have noLeft : leftAt s.2.1 a.2.2 W = fun _ => false := by
    funext i; simp [leftAt,(inRange i).ne]
  simp only [Nat.zero_add,List.append_nil,noLeft] at l
  have r := forward false true rewriteR (rightAt s.2.1 a.2.2) (tempAt s a.2.1 a.2.2)
    (pack (step M s)) (writingR M s) 0 W []
  have noRight : rightAt s.2.1 a.2.2 0 = fun _ => false := by funext i; simp [rightAt]
  simp only [Nat.zero_add,List.append_nil,noRight] at r
  have z := backward false false quiet (fun _ => ()) (pack (step M s)) (pack (step M s))
    (fun _ => rfl) 0 W []
  simp only [List.append_nil] at z
  dsimp only [a] at l r
  simp only [epoch,g,l,r,z,epochLog]; rfl

private def loadCell {k} (r : List Bool × Bool) (_ : Unit) : (List Bool × Bool) × Cell k :=
  ((r.1.tail,false),r.2,(fun i => match i with | none => r.1.head? | some _ => none),fun _ => r.2)
private def preload (k W : ℕ) (x : List Bool) :=
  let g := walk true true (loadCell (k := k)) (x,true) (cols (fun _ => ()) 0 W) []
  let r := walk false false quiet () g.1.2 []
  (r.1.2,g.2 ++ r.2)
private theorem preload_ok {Q k} (M : Machine Q k) (x : List Bool) (W : ℕ) :
    preload k W x = (cols (pack (init M x)) 0 W,motion true true W ++ motion false false W) := by
  let reg := fun j : ℕ => (x.drop j,j == 0)
  have once (j : ℕ) : loadCell (reg j) () = (reg (j+1),pack (init M x) j) := by
    apply Prod.ext
    · simp [loadCell,reg,List.tail_drop]
    · refine Prod.ext rfl (Prod.ext ?_ ?_)
      · funext i; cases i <;> simp [loadCell,reg,pack,init,List.head?_drop]
      · funext i; simp [loadCell,reg,pack,marked,init,eq_comm]
  have g := forward true true loadCell reg (fun _ => ()) (pack (init M x)) once 0 W []
  have r := backward false false quiet (fun _ => ()) (pack (init M x)) (pack (init M x))
    (fun _ => rfl) 0 W []
  simp only [reg,List.drop_zero,beq_self_eq_true,Nat.zero_add,List.append_nil] at g
  simp only [List.append_nil] at r
  dsimp only [preload]; rw [g]; dsimp only; rw [r]
private def repeatEpoch {Q k} (M : Machine Q k) :
    ℕ → Q → List (Cell k) → (Q × List (Cell k)) × List Event
  | 0,q,t => ((q,t),[])
  | d+1,q,t => let a := epoch M q t; let b := repeatEpoch M d a.1.1 a.1.2; (b.1,a.2++b.2)
private theorem moveBound (j : ℕ) (d : Move) : dest j d ≤ j+1 := by
  rcases d with _ | (_ | _) <;> simp [dest]; omega
private theorem all_epochs {Q k} (M : Machine Q k) (s : State Q k) (d W bound : ℕ)
    (heads : ∀ i, s.2.1 i ≤ bound) (space : bound + d < W) :
    let y := (step M)^[d] s
    repeatEpoch M d s.1 (cols (pack s) 0 W) =
      ((y.1,cols (pack y) 0 W),(List.replicate d (epochLog W)).flatten) := by
  induction d generalizing s bound with
  | zero => simp [repeatEpoch]
  | succ d ih =>
    have a := epoch_ok M s W (fun i => by have := heads i; omega)
    have next (i) : (step M s).2.1 i ≤ bound+1 := (moveBound _ _).trans (Nat.succ_le_succ (heads i))
    have b := ih (step M s) (bound+1) next (by omega)
    simp only [repeatEpoch,a,b,Function.iterate_succ_apply,List.replicate_succ,List.flatten_cons]

/-- **Run the fixed-horizon sweeping decision simulator and record all three head movements.**
With horizon $T$, preload $T+1$ input cells (read blank after end) while laying out the packed
input and work tracks, then sweep back. Each of $T$ simulated transitions uses four local passes:
gather symbols, write and propagate left marks, propagate right marks, and return. Finite track
operations at a visited column cost one tick; a decision is emitted at the stationary output
head in one final tick. Absence of a verdict by the horizon is reported as none. The supplied
window and pass count are scheduling parameters, not a constructed time-bound clock.

Source: Arora–Barak, joint 8 January 2007 web draft, §1.2, Claim 1.9 and Remark 1.10,
pp. 20–21, <https://theory.cs.princeton.edu/complexity/book.pdf>. These are packed tracks,
not the book's interleaved layout or its $5kT^2$ count. -/
@[no_expose] def simulate {Q k} (M : Machine Q k) (T : ℕ) (x : List Bool) :
    Option Bool × List (Option Bool × Option Bool × Option Bool) :=
  let a := preload k (T+1) x
  let b := repeatEpoch M T M.start a.1
  (M.verdict b.1.1,a.2 ++ b.2 ++ [(none,none,none)])

/-- **Source decision after a bounded number of local steps.**
Start with the input on its read-only track, blank work tapes, and every simulated head at the
origin. Return the verdict after $T$ source transitions, or none if control is still live. A
halted state is held fixed for any remaining transitions.

Source: Arora and Barak, 8 January 2007 joint draft, §1.2, Claim 1.9 and Remark 1.10, pp. 20–21,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source simulates a decision machine;
freezing a halted state until the supplied horizon is the convention used here. -/
@[no_expose] def sourceVerdict {Q k} (M : Machine Q k) (T : ℕ) (x : List Bool) :=
  M.verdict ((step M)^[T] (init M x)).1

/-- **Exact simulator verdict, movement trace independence and visit count.**
For any machine and horizon the verdict agrees with the local one-sided multi-track source.
The physical trace for every other input of equal length agrees tick-for-tick, simultaneously
for input, work and output heads. There are exactly $(4T+2)(T+1)+1$ scheduled ticks. Track
count and finite alphabet are fixed for the unit packed-column cost convention.

Source: Arora and Barak, 8 January 2007 joint draft, §1.2, Claim 1.9 and Remark 1.10, pp. 20–21,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives a quadratic simulation
and states that head movements can be independent of the tape contents. The exact visit count
here is for the packed layout and supplied horizon, not the source’s interleaved layout. -/
theorem simulation {Q k} (M : Machine Q k) (T : ℕ) (x : List Bool) :
    (simulate M T x).1 = sourceVerdict M T x ∧
    (simulate M T x).2.length = (4*T+2)*(T+1)+1 ∧
    ∀ y : List Bool, y.length = x.length → (simulate M T y).2 = (simulate M T x).2 := by
  have spec (w : List Bool) := all_epochs M (init M w) T (T+1) 0 (fun _ => le_rfl) (by omega)
  have out (w : List Bool) : simulate M T w = (sourceVerdict M T w,
      (motion true true (T+1) ++ motion false false (T+1)) ++
        (List.replicate T (epochLog (T+1))).flatten ++ [(none,none,none)]) := by
    have h := spec w
    change repeatEpoch M T M.start _ = _ at h
    simp only [simulate,preload_ok M w (T+1),h,sourceVerdict]
  simp only [out]
  have len (W d : ℕ) : (List.replicate d (epochLog W)).flatten.length = d*(4*W) := by
    induction d with
    | zero => simp
    | succ d ih => rw [List.replicate_succ,List.flatten_cons,List.length_append,ih]
                   simp [epochLog,motion_len]; ring
  simp [List.length_append,motion_len,len]; ring

private theorem frozen {Q k} (M : Machine Q k) (s : State Q k) (v : Bool)
    (halt : M.verdict s.1 = some v) : step M s = s := by
  rcases s with ⟨q,h,t⟩
  have cmd : command M q (fun i => t (h i) i) =
      (q,fun i => t (h (some i)) (some i),fun _ => none) := by
    simp only [command,halt,Option.isSome_some,ite_true]
  change M.verdict q = some v at halt
  change command M q (readHeads (q,h,t)) = _ at cmd
  simp only [step,cmd,dest,Prod.mk.injEq,true_and]
  funext j i; cases i with
  | none => rfl
  | some u => by_cases e : h (some u) = j <;> simp [paint,marked,e]

private def advance (pos : ℕ × ℕ × ℕ) (dirs : Event) :=
  (dest pos.1 dirs.1,dest pos.2.1 dirs.2.1,dest pos.2.2 dirs.2.2)

/-- **Physical head positions after a prefix of the movement log.**
Start all heads at cell zero. Apply up to $u$ logged movements, treating a left move at zero as
stationary, and return the input, work, and output cell indices in that order. Positions stop
changing once the log is exhausted. The movement log is an observation, not simulated storage.

Source: position observation defined here for Arora–Barak, joint 8 January 2007 draft, §1.2,
Remark 1.10, p. 21, <https://theory.cs.princeton.edu/complexity/book.pdf>. -/
@[no_expose] def positions (u : ℕ) (log : List (Option Bool × Option Bool × Option Bool)) :=
  (log.take u).foldl advance (0,0,0)

/-- **Earlier halting is preserved and all three positions depend only on length and time.**
Supply a horizon function $H$ of the input length. If the source returns bit $b$ by a time
$t\le H(|x|)$, simulation on $x$ writes $b$ at the fixed final action. For every other input
of the same length the three head positions agree after every physical tick, with no hypothesis
that the other run has the same verdict or even halts by the horizon. No cost for constructing
the supplied schedule from $H$ is included.

Source: Arora–Barak, joint 8 January 2007 draft, §1.2, Remark 1.10 following Claim 1.9,
pp. 20–21, <https://theory.cs.princeton.edu/complexity/book.pdf>. This is the all-head
obliviousness assertion in the fixed-horizon decision model specified here. -/
theorem padded_decision {Q k} (M : Machine Q k) (H : ℕ → ℕ) (x : List Bool) (t : ℕ)
    (b : Bool) (le : t ≤ H x.length) (halt : sourceVerdict M t x = some b) :
    (simulate M (H x.length) x).1 = some b ∧ ∀ y : List Bool, y.length = x.length →
      ∀ u : ℕ, positions u (simulate M (H y.length) y).2 =
        positions u (simulate M (H x.length) x).2 := by
  have h := simulation M (H x.length) x
  constructor
  · rw [h.1]; obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le le
    rw [hr,Nat.add_comm]; unfold sourceVerdict at *; rw [Function.iterate_add_apply]
    let s := (step M)^[t] (init M x)
    have same (d : ℕ) : (step M)^[d] s = s := by
      induction d with
      | zero => rfl
      | succ d ih => rw [Function.iterate_succ_apply',ih]; exact frozen M s b halt
    exact (congrArg (fun z : State Q k => M.verdict z.1) (same r)).trans halt
  · intro y len u; rw [len]; exact congrArg (positions u) (h.2.2 y len)

end Cslib.Complexity.ObliviousSweep
