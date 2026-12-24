/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

/-!
# A clocked binary block compiler

The source can write and then move every work head. In the proof's machine, each tick either
writes one bit or moves one position per tape. The input is a separate read-only, blank-padded
bit tape. Use Mathlib's pointed tapes and its block translation, but count physical tape operations,
not the jumps of a TM1 program. The target finite control consists of dispatch labels and
the residual subprograms of finitely many fixed instruction trees.
-/

@[expose] public section

namespace Turing.BlockClock

variable {k b : ℕ} {A Q : Type} [Inhabited A]

private abbrev Work (k : ℕ) (A : Type) [Inhabited A] := Fin k → Tape A
/-- **An optional unit move on a pointed tape.**
A missing direction keeps the head over its current symbol; a present direction moves it one
cell on the two-sided tape over an inhabited alphabet, with the default symbol used as blank.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, <https://theory.cs.princeton.edu/complexity/book.pdf>, §1.2.1, pp. 15–17
(not read; unverified), for heads that move left, right or stay, and Claim 1.11, p. 21
(not read; unverified), for tapes infinite in both directions. -/
def shift {B} [Inhabited B] (d : Option Dir) (t : Tape B) := d.elim t (fun e => t.move e)

/-- **Local work-tape transition with a separate binary input.**
A state in $Q$ reads the current bit or blank on the input tape and one symbol of $A$ on each
of $k$ work tapes. Its table chooses a new control label or Boolean verdict, an input-head move,
and a replacement symbol and move for each work head. Heads may move left, right, or stay;
tapes are two-sided with the default work symbol as blank. Exits are absorbing.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, <https://theory.cs.princeton.edu/complexity/book.pdf>, §1.2.1, pp. 15–17
(not read; unverified), for the machine model with a read-only input tape, and Claim 1.11, p. 21
(not read; unverified), for tapes infinite in both directions. Defined here: a raw read-only bit
input with no start symbol, the verdict as a Boolean exit label instead of an
output tape and halting state, and the default symbol as the only designated work symbol. -/
structure Machine (k : ℕ) (A Q : Type) where
  start : Q
  table : Q → Option Bool → (Fin k → A) → (Q ⊕ Bool) × Option Dir × (Fin k → A × Option Dir)

private abbrev Snapshot (k : ℕ) (A S : Type) [Inhabited A] := S × Tape (Option Bool) × Work k A

/-- **One local transition of a deterministic decider.**
A configuration comprises a live label or a verdict, a pointed read-only input on bits and blank,
and $k$ pointed work tapes. A live label consults the table on the scanned symbols, writes the
chosen work symbols, moves the heads, and takes the successor. A verdict makes no further change.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, <https://theory.cs.princeton.edu/complexity/book.pdf>, §1.2.1, pp. 15–17
(not read; unverified), for steps that write and move the heads at once and for no change after
halting. The verdict as a Boolean exit label is defined here. -/
def Machine.step (M : Machine k A Q)
    (c : (Q ⊕ Bool) × Tape (Option Bool) × (Fin k → Tape A)) :
    (Q ⊕ Bool) × Tape (Option Bool) × (Fin k → Tape A) :=
  match c.1 with
  | .inr _ => c
  | .inl q =>
    let a := M.table q c.2.1.head (fun j => (c.2.2 j).head)
    (a.1, shift a.2.1 c.2.1, fun j => shift (a.2.2 j).2 ((c.2.2 j).write (a.2.2 j).1))

private inductive Op where | walk (d : Option Dir) | put (v : Bool)
private def Op.apply (t : Tape Bool) : Op → Tape Bool
  | .walk d => shift d t
  | .put v => t.write v

private inductive Tree (k : ℕ) (R : Type) where
  | ret (r : R)
  | tick (act : (Fin k → Bool) → Fin k → Op) (branch : (Fin k → Bool) → Tree k R)

private abbrev P (k : ℕ) (Q : Type) := Tree k ((Q ⊕ Bool) × Option Dir)
private abbrev PC (k : ℕ) (Q : Type) := (Q ⊕ Bool) ⊕ P k Q

private def walk (dirs : Fin k → Option Dir) (p : P k Q) : P k Q :=
  .tick (fun _ j => .walk (dirs j)) (fun _ => p)
private def put (bits : Fin k → Bool) (p : P k Q) : P k Q :=
  .tick (fun _ j => .put (bits j)) (fun _ => p)
private def scan : (d : ℕ) → ((Fin k → List.Vector Bool d) → P k Q) → P k Q
  | 0, f => f (fun _ => .nil)
  | d+1, f => .tick (fun _ _ => .walk (.some .right))
      (fun obs => scan d (fun v => f (fun j => List.Vector.cons (obs j) (v j))))
private def replaceBack : (d : ℕ) → (Fin k → List.Vector Bool d) → P k Q → P k Q
  | 0, _, p => p
  | d+1, v, p => replaceBack d (fun j => (v j).tail)
      (walk (fun _ => some .left) (put (fun j => (v j).head) p))

variable (enc : A → List.Vector Bool b) (dec : List.Vector Bool b → A) (M : Machine k A Q)

private def program (q : Q) (i : Option Bool) : P k Q :=
  scan b fun bits =>
    let a := M.table q i (fun j => dec (bits j))
    replaceBack b (fun j => enc (a.2.2 j).1)
      ((walk (fun j => (a.2.2 j).2))^[b] (.ret (a.1, a.2.1)))

private def next (c : Snapshot k Bool (PC k Q)) : Snapshot k Bool (PC k Q) :=
  match c.1 with
  | .inl (.inr _) => c
  | .inl (.inl q) => (.inr (program enc dec M q c.2.1.head), c.2)
  | .inr (.ret r) => (.inl r.1, shift r.2 c.2.1, c.2.2)
  | .inr (.tick act branch) =>
    let obs := fun j => (c.2.2 j).head
    (.inr (branch obs), c.2.1, fun j => (act obs j).apply (c.2.2 j))

private def parts {R} : Tree k R → Set (Tree k R)
  | .ret r => {.ret r}
  | .tick a f => insert (.tick a f) (⋃ o, parts (f o))
private theorem finite_parts {R} (p : Tree k R) : (parts p).Finite := by
  induction p with
  | ret r => exact Set.finite_singleton _
  | tick a f ih => exact (Set.finite_iUnion ih).insert _
private theorem self_parts {R} (p : Tree k R) : p ∈ parts p := by cases p <;> simp [parts]
private theorem branch_parts {R} {p : Tree k R} {a f} (h : Tree.tick a f ∈ parts p)
    (o : Fin k → Bool) : f o ∈ parts p := by
  induction p with
  | ret r => simp [parts] at h
  | tick a' f' ih =>
    rcases h with h | h
    · cases h; exact Or.inr (Set.mem_iUnion.mpr ⟨o, self_parts _⟩)
    · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp h
      exact Or.inr (Set.mem_iUnion.mpr ⟨v, ih v hv⟩)

private def labels : Set (PC k Q) :=
  Set.range Sum.inl ∪ Sum.inr '' (⋃ q, ⋃ i, parts (program enc dec M q i))
omit [Inhabited A] in
private theorem finite_labels [Finite Q] : (labels enc dec M).Finite := by
  let _ := Fintype.ofFinite Q
  exact (Set.finite_range _).union ((Set.finite_iUnion (fun _ => Set.finite_iUnion
    (fun _ => finite_parts _))).image _)
omit [Inhabited A] in
private theorem next_label (c : Snapshot k Bool (PC k Q)) (h : c.1 ∈ labels enc dec M) :
    (next enc dec M c).1 ∈ labels enc dec M := by
  rcases c with ⟨(q | p), i, w⟩
  · cases q with
    | inr b => exact h
    | inl q => exact Or.inr ⟨_, Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨_, self_parts _⟩⟩, rfl⟩
  · cases p with
    | ret r => exact Or.inl ⟨_, rfl⟩
    | tick a f =>
      rcases h with ⟨_, he⟩ | ⟨p, hp, he⟩
      · cases he
      · cases he
        obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hp
        obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hq
        exact Or.inr ⟨_, Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨v, branch_parts hv _⟩⟩, rfl⟩

-- `frame L bits R` exposes the column lists at the current heads. Scanning pushes each bit
-- onto the left stack; two primitive ticks per column restore a replacement from right to left.
private def frame (L R : Fin k → ListBlank Bool) (a : Fin k → List Bool) : Work k Bool :=
  fun j => Tape.mk' (L j) (ListBlank.append (a j) (R j))
private def pushRev (L : Fin k → ListBlank Bool) (a : Fin k → List Bool) :=
  fun j => ListBlank.append (a j).reverse (L j)

local notation "stepB" => next enc dec M
omit [Inhabited A] in
private theorem scan_run (d : ℕ) (f : (Fin k → List.Vector Bool d) → P k Q)
    (v : Fin k → List.Vector Bool d) (L R : Fin k → ListBlank Bool) (i : Tape (Option Bool)) :
    stepB^[d] (.inr (scan d f), i, frame L R (fun j => (v j).1)) =
      (.inr (f v), i, fun j => Tape.mk' (pushRev L (fun l => (v l).1) j) (R j)) := by
  induction d generalizing L with
  | zero =>
    have h : v = fun _ => List.Vector.nil := funext fun j => Subsingleton.elim _ _
    subst v; rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    let L' := fun j => (L j).cons (v j).head
    have hv (j) : (v j).1 = (v j).head :: (v j).tail.1 :=
      congrArg Subtype.val (List.Vector.cons_head_tail (v j)).symm
    simp only [scan, next, frame, hv, ListBlank.append, Tape.mk'_head, ListBlank.head_cons,
      Op.apply, shift, Option.elim, Tape.move_right_mk', ListBlank.tail_cons]
    trans (.inr (f (fun j => List.Vector.cons (v j).head (v j).tail)), i,
      fun j => Tape.mk' (pushRev L' (fun l => (v l).tail.1) j) (R j))
    · exact ih _ _ _
    · simp only [List.Vector.cons_head_tail, pushRev, List.reverse_cons, ListBlank.append_assoc,
        ListBlank.append, L']

omit [Inhabited A] in
private theorem back_run (d : ℕ) (p : P k Q) (v u : Fin k → List.Vector Bool d)
    (L R : Fin k → ListBlank Bool) (i : Tape (Option Bool)) :
    stepB^[2*d] (.inr (replaceBack d u p), i,
      fun j => Tape.mk' (pushRev L (fun l => (v l).1) j) (R j)) =
      (.inr p, i, frame L R (fun j => (u j).1)) := by
  induction d generalizing L R p with
  | zero =>
    have hv (j) := List.Vector.eq_nil (v j)
    have hu (j) := List.Vector.eq_nil (u j)
    simp only [hv, hu, Nat.mul_zero, Function.iterate_zero_apply, replaceBack]; rfl
  | succ d ih =>
    have hv (j) : (v j).1 = (v j).head :: (v j).tail.1 :=
      congrArg Subtype.val (List.Vector.cons_head_tail (v j)).symm
    have hu (j) : (u j).1 = (u j).head :: (u j).tail.1 :=
      congrArg Subtype.val (List.Vector.cons_head_tail (u j)).symm
    let L' := fun j => (L j).cons (v j).head
    have push : pushRev L (fun j => (v j).1) = pushRev L' (fun j => (v j).tail.1) := by
      funext j; change ListBlank.append (v j).1.reverse _ = _
      rw [hv j, List.reverse_cons, ListBlank.append_assoc]; rfl
    rw [Nat.mul_succ, Nat.add_comm (2*d), Function.iterate_add_apply, replaceBack, push, ih]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, walk, put, next,
      Op.apply, shift, Option.elim, frame, L', Tape.move_left_mk', ListBlank.tail_cons,
      ListBlank.head_cons, Tape.write_mk', hu]
    rfl

omit [Inhabited A] in
private theorem walk_run (d : ℕ) (dirs : Fin k → Option Dir) (p : P k Q) (w : Work k Bool)
    (i : Tape (Option Bool)) :
    stepB^[d] (.inr ((walk dirs)^[d] p), i, w) =
      (.inr p, i, fun j => (shift (dirs j))^[d] (w j)) := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', show
      stepB (.inr (walk dirs ((walk dirs)^[d] p)), i, w) =
        (.inr ((walk dirs)^[d] p), i, fun j => shift (dirs j) (w j)) from rfl, ih]
    simp [Function.iterate_succ_apply]

variable (h0 : enc default = List.Vector.replicate b false) (hd : ∀ a, dec (enc a) = a)

private def E (t : Tape A) := TM1to1.trTape h0 t
private theorem E_shift (d : Option Dir) (t : Tape A) :
    (shift d)^[b] (E enc h0 t) = E enc h0 (shift d t) := by
  obtain ⟨L, R, rfl⟩ := t.exists_mk'
  rcases d with _ | (_ | _)
  · change id^[b] _ = _; simp; rfl
  · change (Tape.move .left)^[b] _ = E enc h0 ((Tape.mk' L R).move .left)
    simpa only [E, Tape.move_left_mk', TM1to1.trTape_mk'] using
      TM1to1.trTape'_move_left h0 L R
  · change (Tape.move .right)^[b] _ = E enc h0 ((Tape.mk' L R).move .right)
    simpa only [E, Tape.move_right_mk', TM1to1.trTape_mk'] using
      TM1to1.trTape'_move_right h0 L R

private def image (c : Snapshot k A (Q ⊕ Bool)) : Snapshot k Bool (PC k Q) :=
  (.inl c.1, c.2.1, fun j => E enc h0 (c.2.2 j))

include hd in
private theorem round_eq (c : Snapshot k A (Q ⊕ Bool)) :
    stepB^[4*b+2] (image enc h0 c) = image enc h0 (Machine.step M c) := by
  rcases c with ⟨(q | verdict), inp, w⟩
  case inr => exact Function.iterate_fixed rfl _
  let L := fun j => (TM1to1.trTape' h0 (w j).left (w j).right).left
  let R := fun j => (TM1to1.trTape' h0 (w j).left (w j).right).right₀
  let v := fun j => enc (w j).head
  have layout (j) : E enc h0 (w j) = Tape.mk' (L j) (ListBlank.append (v j).1 (R j)) := by
    simp [E, TM1to1.trTape, TM1to1.trTape', Tape.right₀, ListBlank.cons_flatMap, L, R, v]; rfl
  have afterWrite (j) (a : A) : E enc h0 ((w j).write a) =
      Tape.mk' (L j) (ListBlank.append (enc a).1 (R j)) := by
    simp [E, TM1to1.trTape, TM1to1.trTape', Tape.right₀, Tape.write, ListBlank.cons_flatMap,
      L, R]; rfl
  let a := M.table q inp.head (fun j => (w j).head)
  let tail := (walk (fun j => (a.2.2 j).2))^[b] (.ret (a.1, a.2.1))
  let u := fun j => enc (a.2.2 j).1
  have hscan := scan_run enc dec M b (fun bits =>
    let z := M.table q inp.head (fun j => dec (bits j))
    replaceBack b (fun j => enc (z.2.2 j).1) ((walk (fun j => (z.2.2 j).2))^[b]
      (.ret (z.1,z.2.1)))) v L R inp
  simp only [v, hd] at hscan
  have h1 : stepB^[b] (stepB (image enc h0 (.inl q, inp, w))) =
      (.inr (replaceBack b u tail), inp,
        fun j => Tape.mk' (pushRev L (fun j => (v j).1) j) (R j)) := by
    simp only [image, next, program, layout]
    exact hscan
  rw [show 4*b+2 = ((1+b)+2*b)+(b+1) by omega, Function.iterate_add_apply,
    Function.iterate_add_apply, Function.iterate_succ_apply, h1, back_run enc dec M]
  rw [Function.iterate_add_apply, Function.iterate_one, walk_run enc dec M]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext j
  change (shift (a.2.2 j).2)^[b] (Tape.mk' (L j) (ListBlank.append (enc (a.2.2 j).1).1 (R j))) = _
  rw [← afterWrite, E_shift]; rfl

private abbrev States := ↥(labels enc dec M)
private noncomputable def label (p : PC k Q) : States enc dec M ⊕ Bool := by
  classical
  exact match p with
    | .inl (.inr v) => .inr v
    | x => if h : x ∈ labels enc dec M then .inl ⟨x, h⟩ else .inr false

private def rule (p : PC k Q) (i : Option Bool) (o : Fin k → Bool) :
    PC k Q × Option Dir × (Fin k → Bool × Option Dir) :=
  match p with
  | .inl (.inl q) => (.inr (program enc dec M q i), none, fun j => (o j, none))
  | .inl (.inr v) => (.inl (.inr v), none, fun j => (o j, none))
  | .inr (.ret r) => (.inl r.1, r.2, fun j => (o j, none))
  | .inr (.tick act f) => (.inr (f o), none, fun j => match act o j with
      | .walk d => (o j, d) | .put v => (v, none))

private noncomputable def binary : Machine k Bool (States enc dec M) where
  start := ⟨.inl (.inl M.start), Or.inl ⟨_,rfl⟩⟩
  table p i o := let a := rule enc dec M p.1 i o; (label enc dec M a.1, a.2)

private noncomputable def project (c : Snapshot k Bool (PC k Q)) :
    Snapshot k Bool (States enc dec M ⊕ Bool) :=
  (label enc dec M c.1, c.2)

omit [Inhabited A] in
private theorem project_step (c : Snapshot k Bool (PC k Q)) (h : c.1 ∈ labels enc dec M) :
    Machine.step (binary enc dec M) (project enc dec M c) = project enc dec M (stepB c) := by
  rcases c with ⟨(q | p), i, w⟩
  · cases q with
    | inr v => rfl
    | inl q =>
      change Sum.inl (Sum.inl q) ∈ _ at h
      simp [project, Machine.step, label, h, binary, rule, next, shift]
  · change Sum.inr p ∈ _ at h
    cases p with
    | ret r => simp [project, Machine.step, label, h, binary, rule, next, shift]
    | tick a f =>
      simp only [Machine.step, project, label, h, ↓reduceDIte, binary, rule, shift,
        Option.elim_none, next, Prod.mk.injEq, true_and]
      funext j
      cases a (fun l => (w l).head) j <;> simp [Op.apply, shift]

omit [Inhabited A] in
private theorem project_run (c : Snapshot k Bool (PC k Q)) (h : c.1 ∈ labels enc dec M) (t : ℕ) :
    (Machine.step (binary enc dec M))^[t] (project enc dec M c) =
      project enc dec M (stepB^[t] c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simpa only [Function.iterate_succ_apply, project_step enc dec M c h]
      using ih (stepB c) (next_label enc dec M c h)

/-- **Run a local decider from a raw binary word.**
Start the read-only head at the first input position, scanning blank on an empty word. Every
work tape is initially blank. After $t$ local steps a left summand is a live control label and
a right summand is a Boolean verdict. A halted machine keeps its configuration at later times.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, <https://theory.cs.princeton.edu/complexity/book.pdf>, §1.2.1, p. 17
(not read; unverified), for the start configuration and the step-by-step run, and Claim 1.8,
pp. 19–20, which gives a fixed-alphabet simulation with time $4\log_2 |\Gamma|\,T(n)$ using binary
symbols and its special tape markers. Specified here: the input head starts on the first input
bit with no start symbol, the work tapes carry no start symbol, and the result is read as a live
control label or a Boolean verdict after each number of steps. -/
def Machine.status (M : Machine k A Q) (w : List Bool) (t : ℕ) : Q ⊕ Bool :=
  ((Machine.step M)^[t] (.inl M.start, Tape.mk₁ (w.map some), fun _ => Tape.mk₁ [])).1

/-- **Clocked binary simulation without changing the number of work tapes.**
For finite control $Q$ and a finite work alphabet $A$ containing a designated blank, one binary
machine simulates a deterministic $k$-work-tape decider on every raw bit word. Write
$b=\lceil\log_2 |A|\rceil$. After $(4b+2)t$ target ticks the Boolean verdict agrees in both
directions with time $t$ of the source. Both have a separate read-only bit port and use two-way
work tapes.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 1.8, pp. 19–20,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text gives a fixed-alphabet simulation with time $4\log_2 |\Gamma|\,T(n)$ using binary
symbols and its special tape markers. For a designated blank on two-way work tapes and a
separate input port, the simulation with $b=\lceil\log_2 |A|\rceil$ and exactly $(4b+2)t$
target ticks per $t$ source steps is proved here, not the book’s $4b$ clock. -/
theorem binary_simulation [Fintype A] [Finite Q] (M : Machine k A Q) :
    ∃ (S : Type) (_ : Finite S) (N : Machine k Bool S), ∀ w t v,
      N.status w ((4 * Nat.clog 2 (Fintype.card A) + 2) * t) = .inr v ↔ M.status w t = .inr v := by
  -- The proof's machine: a block has `b` bits, and false padding represents the source blank.
  -- Each simulated step takes `b` outward reads, `2b` ticks for backward moves and writes, and
  -- `b` ticks for the prescribed work-head moves, bracketed by one input dispatch and one
  -- input-move/verdict commit.
  classical
  let d := Nat.clog 2 (Fintype.card A)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := Fin d → Bool)
    (by simpa [d] using Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card A))
  let E := (e.trans (Equiv.vectorEquivFin Bool d).symm.toEmbedding).setValue default
    (List.Vector.replicate d false)
  let D := Function.invFun E
  have hz : E default = List.Vector.replicate d false := Function.Embedding.setValue_eq ..
  have hD : ∀ a, D (E a) = a := Function.leftInverse_invFun E.injective
  refine ⟨States E D M, (finite_labels E D M).to_subtype, binary E D M, fun w t v => ?_⟩
  let start : Snapshot k A (Q ⊕ Bool) := (.inl M.start, Tape.mk₁ (w.map some), fun _ => Tape.mk₁ [])
  let conv := fun c => project E D M (image E hz c)
  have sim (c : Snapshot k A (Q ⊕ Bool)) : (Machine.step (binary E D M))^[4*d+2] (conv c) =
      conv (Machine.step M c) := (project_run E D M _ (Or.inl ⟨_,rfl⟩) _).trans
        (congrArg (project E D M) (round_eq E D M hz hD c))
  have run : (Machine.step (binary E D M))^[(4*d+2)*t] (conv start) =
      conv ((Machine.step M)^[t] start) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, sim,
                        Function.iterate_succ_apply' (Machine.step M)]
  have blank : Turing.BlockClock.E E hz (Tape.mk₁ []) = Tape.mk₁ [] := by
    simp [Turing.BlockClock.E, TM1to1.trTape, Tape.mk₁, Tape.mk₂, TM1to1.trTape',
      ListBlank.flatMap_mk]
  have initial : conv start = (.inl (binary E D M).start, Tape.mk₁ (w.map some),
      fun _ => Tape.mk₁ []) := by
    simp [conv, start, image, project, label, labels, binary, blank]
  rw [initial] at run
  change ((Machine.step (binary E D M))^[(_+2)*t] _).1 = Sum.inr v ↔
    ((Machine.step M)^[t] start).1 = Sum.inr v
  rw [run]
  cases h : ((Machine.step M)^[t] start).1 <;> simp [conv, image, project, label, labels, h]

end Turing.BlockClock
