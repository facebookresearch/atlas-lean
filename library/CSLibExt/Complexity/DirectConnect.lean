/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Direct-connection circuits for quantified row predicates

A directory answers a gate-type or edge question from the two names alone. In the construction
from a quantified predicate, the bottom layer is a truth-table DNF over the *actual* input bits.
The directory can call the supplied matrix on a *candidate* input encoded in a gate name: it
never needs the input being evaluated. In the other direction two addresses per level suffice.
-/

@[expose] public section

namespace Cslib.Complexity.DirectConnect

/-- **Direct-connect gate directory.**
For $n$ input bits and an address type $A$, type lookup gives a signed input literal (variable
and required bit), or a gate polarity: true for an unbounded disjunction, false for conjunction.
A second lookup tests whether the proposed child is wired to the parent. An empty disjunction
is false and an empty conjunction true. No internal negation gate is needed.

Source: Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with
input-level negations. The finite gate-directory representation is defined here. -/
structure Directory (n : ℕ) (A : Type) where
  kind : A → (Fin n × Bool) ⊕ Bool
  wire : A → A → Bool

/-- **Depth-limited truth of an addressed gate.**
Lookup a signed input literal directly on the valuation $x$. At an or-gate some wired child
must hold; at an and-gate every wired child must hold. Descending an edge consumes one level.
A nonliteral at depth zero is false, so use a budget sufficient to evaluate all internal gates.

Source: Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with
input-level negations. The depth-limited evaluator is defined here. -/
def holds {n A} (C : Directory n A) (x : Fin n → Bool) : ℕ → A → Prop
  | 0,g => match C.kind g with | .inl (i,b) => x i = b | .inr _ => False
  | h+1,g => match C.kind g with
    | .inl (i,b) => x i = b
    | .inr true => ∃ a, C.wire g a = true ∧ holds C x h a
    | .inr false => ∀ a, C.wire g a = true → holds C x h a

private abbrev Word (k : ℕ) := Fin k → Bool
/-- **Padded gate names for the quantified-predicate construction.**
A name has a two-bit tag, an input-index field through $n$, a prefix length through $d$,
a candidate $n$-bit input and $d$ rows of $w$ bits. Unused fields produce duplicate gates;
they are counted, not silently identified. Tags zero and one stand for the two literal signs,
two for an input minterm, and three for a witness prefix. An out-of-range literal is a minterm.

Source: Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with
input-level negations. The padded gate-address format is defined here. -/
abbrev Address (n d w : ℕ) :=
  Fin 4 × Fin (n+1) × Fin (d+1) × (Fin n → Bool) × (Fin d → Fin w → Bool)
private inductive Node (n w : ℕ) where
  | lit (i : Fin n) (b : Bool)
  | term (a : Word n)
  | prefixRows (xs : List (Word w))
private def decode {n d w} (g : Address n d w) : Node n w :=
  let (tag,i,k,a,rows) := g
  if tag.val < 2 then if h : i.val < n then .lit ⟨_,h⟩ (tag.val == 1) else .term a
  else if tag.val = 2 then .term a else .prefixRows ((List.ofFn rows).take k.val)
private def literalId {n d w} (i : Fin n) (b : Bool) : Address n d w :=
  (if b then 1 else 0,i.castSucc,0,fun _ => false,fun _ _ => false)
private def termId {n d w} (a : Word n) : Address n d w := (2,0,0,a,fun _ _ => false)
private def prefixId {n d w} (xs : List (Word w)) (h : xs.length ≤ d) : Address n d w :=
  (3,0,⟨xs.length,by omega⟩,fun _ => false,fun i => xs[i.val]?.getD (fun _ => false))
private theorem lit_ok {n d w} (i : Fin n) (b : Bool) :
    decode (literalId (d := d) (w := w) i b) = .lit i b := by
  cases b <;> simp [literalId,decode,i.isLt]
private theorem pre_ok {n d w} (xs : List (Word w)) (h : xs.length ≤ d) :
    decode (prefixId (n := n) xs h) = .prefixRows xs := by
  let padded := List.ofFn (fun i : Fin d => xs[i.val]?.getD (fun _ => false))
  change Node.prefixRows (padded.take xs.length) = Node.prefixRows xs
  dsimp only [padded]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro j hj hx; simp [List.getElem?_eq_getElem hx]
private def kind {n w} (qs : List Bool) : Node n w → (Fin n × Bool) ⊕ Bool
  | .lit i b => .inl (i,b)
  | .term _ => .inr false
  | .prefixRows xs => .inr (qs[xs.length]?.getD true)
private def wire {n w} (d : ℕ) (R : Word n → List (Word w) → Bool) : Node n w → Node n w → Bool
  | .term a,.lit i b => a i == b
  | .prefixRows xs,.term a => xs.length == d && R a xs.reverse
  | .prefixRows xs,.prefixRows (_::ys) => xs.length < d && xs == ys
  | _,_ => false

/-- **Local type and edge lookup for a quantified row predicate.**
Given a polarity list and a matrix predicate $R$ on input words and witness rows, a prefix gate
checks only whether one row extends its prefix. Full prefixes are or-gates pointing to the
minterms whose candidate inputs make $R$ true for those rows. Each minterm is an and-gate of
signed literals, not an input-dependent constant in the directory. A connection query uses at
most one matrix call and otherwise compares fields or at most $d$ rows of width $w$.

Source: Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with
input-level negations. The padded type and edge directory for the supplied matrix is defined
here; its lookup cost is not bounded merely by giving the matrix predicate. -/
@[no_expose] def compile {n w} (qs : List Bool) (R : (Fin n → Bool) → List (Fin w → Bool) → Bool) :
    Directory n (Address n qs.length w) :=
  ⟨fun a => kind qs (decode a),fun a b => wire qs.length R (decode a) (decode b)⟩

/-- **Output gate of the quantified directory.**
For input width $n$, $d$ witness rows and row width $w$, take the empty-prefix gate with all
unused payload bits zero. Its name is independent of the input valuation and of the matrix.

Source: Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with
input-level negations. The output address in the padded directory is defined here. -/
@[no_expose] def root (n d w : ℕ) : Address n d w := prefixId [] (Nat.zero_le _)
private def block {A} (p : Bool) (P : A → Prop) := if p then ∃ a, P a else ∀ a, P a
private def game {w} (R : List (Word w) → Bool) : List Bool → List (Word w) → Prop
  | [],xs => R xs.reverse = true
  | q::qs,xs => block q fun v => game R qs (v::xs)

/-- **Truth of a polynomial-hierarchy-style bounded row matrix.**
Each flag quantifies one whole $w$-bit row, existentially for true and universally for false.
After the last choice test the matrix on the given $n$-bit input and the rows in choice order.
Widths are fixed here; consecutive equal polarities and zero-width rows are allowed.

Source: Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with
input-level negations. The finite row game with an arbitrary polarity list is defined here. -/
@[no_expose] def rowTruth {n w} (qs : List Bool) (R : (Fin n → Bool) → List (Fin w → Bool) → Bool)
    (x : Fin n → Bool) := game (R x) qs []

private theorem lit_eval {n w} (qs : List Bool) (R : Word n → List (Word w) → Bool)
    (x : Word n) (g : Address n qs.length w) {i b} (hg : decode g = .lit i b) :
    holds (compile qs R) x 0 g ↔ x i = b := by simp [holds,compile,hg,kind]
private theorem minterm {n w} (qs : List Bool) (R : Word n → List (Word w) → Bool)
    (x a : Word n) (g : Address n qs.length w) (hg : decode g = .term a) :
    holds (compile qs R) x 1 g ↔ x = a := by
  simp only [holds,compile,hg,kind]; constructor
  · intro h; funext i
    have eq := h (literalId i (a i)) (by simp [lit_ok,wire])
    simpa [lit_ok,kind] using eq
  · rintro rfl t ht; cases e : decode t <;> simp [wire,e] at ht; simp_all
private theorem base {n w} (qs : List Bool) (R : Word n → List (Word w) → Bool)
    (x : Word n) (xs : List (Word w)) (hl : xs.length = qs.length)
    (g : Address n qs.length w) (hg : decode g = .prefixRows xs) :
    holds (compile qs R) x 2 g ↔ R x xs.reverse = true := by
  change (match (compile qs R).kind g with
    | .inl (i,b) => x i = b
    | .inr true => ∃ t, (compile qs R).wire g t = true ∧ holds (compile qs R) x 1 t
    | .inr false => ∀ t, (compile qs R).wire g t = true → holds (compile qs R) x 1 t) ↔ _
  have kg : (compile qs R).kind g = .inr true := by simp [compile,hg,kind,hl]
  rw [kg]; constructor
  · rintro ⟨t,hit,v⟩; cases e : decode t with
    | lit => simp [compile,hg,wire,e] at hit
    | term a => have eq := (minterm qs R x a t e).mp v; simpa [compile,hg,wire,e,hl,eq] using hit
    | prefixRows l => cases l <;> simp [compile,hg,wire,e,hl] at hit
  · intro h; exact ⟨termId x,by
      change wire qs.length R (decode g) (.term x) = true; simpa [hg,wire,hl] using h,
      (minterm qs R x x _ rfl).mpr rfl⟩
private theorem prefix_eval {n w} (R : Word n → List (Word w) → Bool) (x : Word n)
    (qs rem past : List Bool) (split : qs = past ++ rem) (xs : List (Word w))
    (len : xs.length = past.length) (g : Address n qs.length w) (hg : decode g = .prefixRows xs) :
    holds (compile qs R) x (rem.length+2) g ↔ game (R x) rem xs := by
  induction rem generalizing past xs g with
  | nil => exact base _ R x xs (by simp [split,len]) g hg
  | cons p ps ih =>
    have small : xs.length < qs.length := by simp [split,len]
    have typ : (compile qs R).kind g = .inr p := by simp only [compile,hg,kind]; simp [split,len]
    have child (t : Address n qs.length w) : (compile qs R).wire g t = true ↔
        ∃ a : Word w, decode t = .prefixRows (a::xs) := by
      cases h : decode t with
      | term => simp [compile,hg,h,wire,small.ne]
      | lit => simp [compile,hg,h,wire]
      | prefixRows l => cases l <;> simp [compile,hg,h,wire,small]; tauto
    have below (a : Word w) (t : Address n qs.length w) (h : decode t = .prefixRows (a::xs)) :
        holds (compile qs R) x (ps.length+2) t ↔ game (R x) ps (a::xs) :=
      ih (past++[p]) (by simp [split,List.append_assoc]) (a::xs) (by simp [len]) t h
    have existsGate (a : Word w) : ∃ t : Address n qs.length w, decode t = .prefixRows (a::xs) :=
      ⟨prefixId _ (by simp; omega),pre_ok ..⟩
    change holds (compile qs R) x ((ps.length+2)+1) g ↔ block p _
    rw [holds,typ]; cases p <;> simp only [block,Bool.false_eq_true,↓reduceIte]
    · constructor
      · intro all a; obtain ⟨t,h⟩ := existsGate a
        exact (below a t h).mp (all t ((child t).mpr ⟨a,h⟩))
      · intro all t hit; obtain ⟨a,h⟩ := (child t).mp hit; exact (below a t h).mpr (all a)
    · constructor
      · rintro ⟨t,hit,v⟩; obtain ⟨a,h⟩ := (child t).mp hit; exact ⟨a,(below a t h).mp v⟩
      · rintro ⟨a,v⟩; obtain ⟨t,h⟩ := existsGate a
        exact ⟨t,(child t).mpr ⟨a,h⟩,(below a t h).mpr v⟩

/-- **Quantified row predicates compile to shallow exponential-size circuits.**
For $d$ quantifier flags, the output gate evaluated through $d+2$ internal levels agrees with
the row game on every input. The directory has exactly $4(n+1)(d+1)2^{n+dw}$ padded names.
The last two levels implement an or of accepting input minterms and an and of signed literals.
Exponential gate enumeration is not required to answer a type or connection query.

Source: Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with
input-level negations. This finite forward translation and its padded address count are proved
here. -/
theorem compile_correct {n w} (qs : List Bool) (R : (Fin n → Bool) → List (Fin w → Bool) → Bool)
    (x : Fin n → Bool) :
    (holds (compile qs R) x (qs.length+2) (root n qs.length w) ↔ rowTruth qs R x) ∧
      Fintype.card (Address n qs.length w) = 4*(n+1)*(qs.length+1)*2^(n+qs.length*w) := by
  constructor
  · exact prefix_eval R x qs qs [] rfl [] rfl _ (pre_ok [] _)
  · simp [Address,Fintype.card_prod,Fintype.card_pi,pow_add,pow_mul]; ring

-- To check an arbitrary diagram, propose two child names per internal level. Or gates consume
-- the existential name, and gates the universal one. A nonexistent edge at an and gate is a
-- vacuous obligation; treating it as rejection would even break an empty conjunction.
private abbrev Cursor (A : Type) := Bool ⊕ A
private def final {n A} (C : Directory n A) (x : Word n) : Cursor A → Bool
  | .inl b => b
  | .inr g => match C.kind g with | .inl (i,b) => x i == b | .inr _ => false
private def jump {n A} (C : Directory n A) (x : Word n) (a b : A) : Cursor A → Cursor A × ℕ
  | .inl v => (.inl v,0)
  | .inr g => match C.kind g with
    | .inl (i,s) => (.inl (x i == s),1)
    | .inr p => let child := if p then a else b
                (if C.wire g child then .inr child else .inl (!p),2)
private def budget {n A} (C : Directory n A) (x : Word n) (d : ℕ) : Cursor A → Prop
  | .inl v => v = true
  | .inr g => holds C x d g
private theorem one_level {n A B} (C : Directory n A) (x : Word n) (D : Word B → A)
    (onto : Function.Surjective D) (d : ℕ) (s : Cursor A) : budget C x (d+1) s ↔
    ∃ u, ∀ v, budget C x d (jump C x (D u) (D v) s).1 := by
  cases s with
  | inl b => simp [budget,jump]
  | inr g => cases e : C.kind g with
    | inl p => rcases p with ⟨i,b⟩; simp [budget,holds,e,jump]
    | inr p => cases p with
      | false =>
        simp only [budget,holds,e,jump,Bool.false_eq_true,ite_false]
        constructor
        · intro h; refine ⟨fun _ => false,fun v => ?_⟩; cases hv : C.wire g (D v) <;>
            simp_all
        · rintro ⟨_,h⟩ b hb; obtain ⟨v,rfl⟩ := onto b; simpa [hb,budget] using h v
      | true =>
        simp only [budget,holds,e,jump,ite_true]; constructor
        · rintro ⟨a,ha,ok⟩; obtain ⟨u,rfl⟩ := onto a; exact ⟨u,fun _ => by simpa [ha,budget]⟩
        · rintro ⟨u,h⟩; have hv := h (fun _ => false)
          by_cases hu : C.wire g (D u) = true
          · exact ⟨_,hu,by simpa [hu,budget] using hv⟩
          · simp [hu] at hv


private abbrev Pairs (d B : ℕ) := Fin d → Word B × Word B
private def paired {B} : (d : ℕ) → (Pairs d B → Prop) → Prop
  | 0,P => P Fin.elim0
  | d+1,P => ∃ u, ∀ v, paired d (fun tail => P (Fin.cons (u,v) tail))
private def path {n A B} (C : Directory n A) (x : Word n) (D : Word B → A) :
    (d : ℕ) → Pairs d B → Cursor A → Bool × ℕ
  | 0,_,s => (final C x s,1)
  | d+1,t,s =>
    let j := jump C x (D (t 0).1) (D (t 0).2) s
    let r := path C x D d (t ∘ Fin.succ) j.1
    (r.1,j.2+r.2)
private theorem paired_congr {B} (d : ℕ) (P Q : Pairs d B → Prop) (h : ∀ w, P w ↔ Q w) :
    paired d P ↔ paired d Q := by
  induction d with
  | zero => exact h _
  | succ d ih => exact exists_congr fun u => forall_congr' fun v => ih _ _ (fun t => h _)
private theorem path_ok {n A B} (C : Directory n A) (x : Word n) (D : Word B → A)
    (onto : Function.Surjective D) (d : ℕ) (s : Cursor A) : budget C x d s ↔
    paired d (fun t => (path C x D d t s).1 = true) := by
  induction d generalizing s with
  | zero => cases s with
    | inl => rfl
    | inr g => cases e : C.kind g <;> simp [budget,holds,paired,path,final,e]
  | succ d ih =>
    rw [one_level C x D onto]; apply exists_congr; intro u; apply forall_congr'; intro v
    rw [ih]; apply paired_congr; intro t; simp [path,Function.comp_def,Fin.cons]

/-- **Check one path proposed by quantified gate addresses.**
At every level take two $B$-bit names and a decoder into gate identifiers. For a disjunction
follow the first proposed wire, rejecting a nonedge. For a conjunction follow the second wire,
accepting a nonedge. A reached literal fixes the verdict immediately. Count at most one type
and one wire lookup per level, and reserve one final test at the depth boundary.

Source: Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with
input-level negations. The reverse path-checking program and its lookup convention are defined
here. -/
@[no_expose] def checkPath {n A B} (C : Directory n A) (x : Fin n → Bool) (D : (Fin B → Bool) → A)
    (g : A) (d : ℕ) (t : Fin d → (Fin B → Bool) × (Fin B → Bool)) : Bool × ℕ :=
  path C x D d t (.inr g)

/-- **Quantifier prefix for proposed gate addresses.**
For each of $d$ levels, existentially choose a $B$-bit address and then universally choose a
$B$-bit address. After all choices, apply the supplied predicate to the ordered table of pairs.
At depth zero the table is empty. This defines the game independently of any circuit.

Source: Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with
input-level negations. The address-quantifier order for this path check is specified here. -/
@[no_expose] def addressGame {B : ℕ} (d : ℕ)
    (P : (Fin d → (Fin B → Bool) × (Fin B → Bool)) → Prop) :=
  paired d P

/-- **Two quantified address blocks suffice per circuit level.**
Given a surjective decoder, the alternating pairs of address words recognize exactly the truth
of the designated output at the given depth. Every proposed path costs at most twice the depth
plus one in lookup charges. No enumeration of the gates or their incoming wires occurs along a
single checked path.

Source: Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with
input-level negations. The finite-depth converse, counting lookups rather than their
implementation time, is proved here. -/
theorem path_correct {n A B} (C : Directory n A) (x : Fin n → Bool) (D : (Fin B → Bool) → A)
    (onto : Function.Surjective D) (d : ℕ) (g : A) :
    (holds C x d g ↔ addressGame d (fun t => (checkPath C x D g d t).1 = true)) ∧
      ∀ t, (checkPath C x D g d t).2 ≤ 2*d+1 := by
  refine ⟨path_ok C x D onto d (.inr g),?_⟩
  have bd (k) (s : Cursor A) (t : Pairs k B) : (path C x D k t s).2 ≤ 2*k+1 := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      let j := jump C x (D (t 0).1) (D (t 0).2) s
      have hj : j.2 ≤ 2 := by
        cases s with
        | inl => exact Nat.zero_le _
        | inr g => cases e : C.kind g <;> simp [j,jump,e]
      have := ih j.1 (t ∘ Fin.succ); change j.2 + (path C x D k (t ∘ Fin.succ) j.1).2 ≤ _; omega
  exact fun t => bd d (.inr g) t

-- Unary header fields give a simple explicit polynomial-width decoder; no inversion of an
-- exponential catalogue of gates is needed. The row payload itself is not unary-coded.
private structure Codec (B : ℕ) (A : Type) where
  read : Word B → A
  onto : Function.Surjective read
private def both {a b A B} (l : Codec a A) (r : Codec b B) : Codec (a+b) (A × B) where
  read w := (l.read (fun i => w (i.castAdd b)),r.read (fun j => w (j.natAdd a)))
  onto := by
    rintro ⟨x,y⟩; obtain ⟨u,rfl⟩ := l.onto x; obtain ⟨v,rfl⟩ := r.onto y
    exact ⟨Fin.append u v,by simp⟩
private def mark : (k : ℕ) → Word k → Fin (k+1)
  | 0,_ => 0
  | k+1,v => if v 0 then (mark k (v ∘ Fin.succ)).succ else 0
private def header (k : ℕ) : Codec k (Fin (k+1)) := ⟨mark k,by
  induction k with
  | zero => intro i; exact ⟨Fin.elim0,by apply Fin.ext; have := i.isLt; change 0 = i.val; omega⟩
  | succ k ih =>
    intro i; refine Fin.cases ⟨fun _ => false,rfl⟩ (fun j => ?_) i
    obtain ⟨v,rfl⟩ := ih j; exact ⟨Fin.cons true v,by simp [mark,Fin.cons,Function.comp_def]⟩⟩
private def codec (n d w : ℕ) : Codec (3+(n+(d+(n+d*w)))) (Address n d w) :=
  both (header 3) (both (header n) (both (header d) (both ⟨id,Function.surjective_id⟩
    ⟨fun f i j => f (finProdFinEquiv (i,j)),by
      intro rows; exact ⟨fun t => rows (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2,
        by simp⟩⟩)))

/-- **Decode a polynomial-length bit name into a gate address.**
Split the name into unary tag, input index and row-count fields, followed by a candidate input
and a rectangular row-major payload. The first zero ends a unary field; an all-one field takes
its largest value. The decoder consumes $3+2n+d+dw$ bits regardless of the circuit's gate count.

Source: Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with
input-level negations. The fixed-width decoder for these gate names is defined here. -/
@[no_expose] def gateName (n d w : ℕ) : (Fin (3+(n+(d+(n+d*w)))) → Bool) → Address n d w :=
  (codec n d w).read

/-- **Every gate is selectable by a short Boolean address.**
For input width $n$, $d$ witness rows and row width $w$, every padded gate address has a binary
representative of length $3+2n+d+dw$. In particular the path test can quantify over bits rather
than using one variable for each gate in the exponential circuit.

Source: Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with
input-level negations. Surjectivity of the chosen address decoder is proved here. -/
theorem gateName_surjective (n d w : ℕ) : Function.Surjective (gateName n d w) := (codec ..).onto

private def rank {n d w} (g : Address n d w) := match decode g with
  | .lit .. => 0 | .term _ => 1 | .prefixRows xs => d - xs.length + 2

/-- **Direct connections strictly descend within the claimed depth.**
Every edge in the compiled directory lowers a natural rank, with literals at zero and minterms
at one. All gate ranks are at most the number of quantified rows plus two, even for padded
identifiers carrying unused data. Thus the depth budget is a bound on the graph itself, not
just a cutoff in an evaluator that might otherwise traverse a cycle.

Source: Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with
input-level negations. The depth and acyclicity bounds for this particular directory are
proved here. -/
theorem depth_bound {n w} (qs : List Bool) (R : (Fin n → Bool) → List (Fin w → Bool) → Bool) :
    ∃ level : Address n qs.length w → ℕ, (∀ g, level g ≤ qs.length + 2) ∧
      ∀ a b, (compile qs R).wire a b = true → level b < level a := by
  refine ⟨rank,fun g => ?_,fun a b hit => ?_⟩
  · cases h : decode g <;> simp [rank,h]
  · cases ha : decode a <;> cases hb : decode b <;>
      simp only [compile,ha,hb,wire,Bool.false_eq_true,Bool.and_eq_true,beq_iff_eq] at hit
    all_goals simp only [rank,ha,hb]
    case term.lit => decide
    case prefixRows.term => simp [hit.1]
    rename_i xs ys; cases ys with
    | nil => simp at hit
    | cons y ys =>
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
      obtain ⟨lt,eq⟩ := hit; subst ys
      change qs.length - (xs.length+1) + 2 < qs.length - xs.length + 2
      omega

end Cslib.Complexity.DirectConnect
