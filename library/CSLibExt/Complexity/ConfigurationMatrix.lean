/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Random access to the adjacency matrix of a bounded-work configuration graph

A branch is checked on the two decoded vertex numbers. Only the work cells of one configuration
are packed in an integer; the input word stays read-only. One additional vertex joins all
accepting configurations into a single reachability target.
-/

@[expose] public section

namespace Cslib.Complexity.ConfigurationMatrix
open Relation

/-- **Binary nondeterministic transition directory.**
The $q$ control labels include the initial label and a designated subset of accepting labels.
On a nonaccepting label, an input bit or endmarker, a scanned work bit and a branch bit, return
no instruction or a new label, a write bit, and moves for both heads. No move means stay, false
moves left and true moves right. Accepting labels halt without reading another branch bit.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.4, proof of Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source represents the machine configuration graph by an implicit adjacency matrix. The
local binary nondeterministic transition convention is defined here. -/
structure Machine (q : ℕ) where
  start : Fin q
  accepts : Fin q → Bool
  rule : Fin q → Option Bool → Bool → Bool → Option (Fin q × Bool × Option Bool × Option Bool)

private def move (i : ℕ) : Option Bool → ℕ | none => i | some false => i-1 | some true => i+1
private def inp {n} (x : Fin n → Bool) (i : Fin (n + 1)) :=
  if h : i.val < n then some (x ⟨_,h⟩) else none
private def headMove {n} (i : Fin (n + 1)) (b : Option Bool) : Fin (n + 1) :=
  ⟨min (move i b) n,by omega⟩
private abbrev Raw (q n : ℕ) := Fin q × Fin (n + 1) × ℕ × (ℕ → Bool)
private abbrev Cfg (q n w : ℕ) := Fin q × Fin (n + 1) × Fin (w+1) × BitVec (w+1)
variable {q n w : ℕ} (M : Machine q) (x : Fin n → Bool)
private def rawStep (s : Raw q n) (b : Bool) : Option (Raw q n) := do
  let (p,i,j,t) := s
  if M.accepts p then none else
    let (r,v,m,k) ← M.rule p (inp x i) (t j) b
    return (r,headMove i m,move j k,Function.update t j v)
private def rawEdge (w : ℕ) (s t : Raw q n) := ∃ b, rawStep M x s b = some t ∧ t.2.2.1 ≤ w

/-- **Acceptance inside a binary work window.**
Start with an all-zero one-sided work tape and both heads at zero. The input head stays between
zero and the right endmarker. A word is accepted within $w+1$ work cells if some finite branch
sequence reaches an accepting label without moving the work head past $w$. An attempted overflow
is disallowed, not clamped to the last work cell. A zero-step accepting path is permitted.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.4, proof of Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source represents the machine configuration graph by an implicit adjacency matrix. The
within-window path semantics for the machine is defined here. -/
@[no_expose] def acceptsWithin (w : ℕ) := ∃ t, ReflTransGen (rawEdge M x w)
  (M.start,0,0,fun _ => false) t ∧ M.accepts t.1 = true

private def put {W} (v : BitVec W) (j : Fin W) (b : Bool) :=
  let m := (1 : BitVec W) <<< j.val
  if b then v ||| m else v &&& ~~~m
private theorem put_bits {W} (v : BitVec W) (j : Fin W) (b : Bool) :
    (put v j b).getLsbD = Function.update v.getLsbD j.val b := by
  funext i
  have mask : ((1 : BitVec W) <<< j.val).getLsbD i = decide (i = j.val) := by
    simp only [BitVec.getLsbD_shiftLeft]; by_cases e : i = j.val <;> simp_all <;> omega
  cases b <;> simp only [put,Bool.false_eq_true,↓reduceIte,BitVec.getLsbD_or,BitVec.getLsbD_and,
    BitVec.getLsbD_not,mask]
  all_goals by_cases eq : i = j.val
  all_goals first | subst i; simp [j.isLt] | rw [Function.update_of_ne eq]; simp [eq]
  by_cases hi : i < W
  · simp [hi]
  · simp [BitVec.getLsbD_of_ge v _ (Nat.le_of_not_lt hi)]

private def widen (c : Cfg q n w) : Raw q n := (c.1,c.2.1,c.2.2.1.val,c.2.2.2.getLsbD)
private def compact (c : Cfg q n w) (b : Bool) : Option (Cfg q n w) := do
  let (p,i,j,t) := c
  if M.accepts p then none else
    let (r,v,m,k) ← M.rule p (inp x i) (t.getLsbD j.val) b
    if h : move j k ≤ w then
      return (r,headMove i m,⟨move j k,Nat.lt_succ_of_le h⟩,put t j v) else none
private def edgeC (c t : Cfg q n w) := ∃ b, compact M x c b = some t
private theorem sim_step (s : Cfg q n w) (b : Bool) (z : Raw q n) :
    (rawStep M x (widen s) b = some z ∧ z.2.2.1 ≤ w) ↔
      ∃ t, compact M x s b = some t ∧ widen t = z := by
  rcases s with ⟨p,i,j,t⟩; simp only [rawStep,compact,widen]
  by_cases a : M.accepts p = true
  · simp [a]
  · simp only [a]; cases h : M.rule p (inp x i) (t.getLsbD j.val) b with
    | none => simp
    | some data =>
      rcases data with ⟨r,v,m,k⟩; by_cases hj : move j k ≤ w <;>
        simp [hj,put_bits] <;> grind

private def initial : Cfg q n w := (M.start,0,0,0)
private theorem path_iff : acceptsWithin M x w ↔ ∃ t, ReflTransGen (edgeC M x)
    (initial M : Cfg q n w) t ∧ M.accepts t.1 = true := by
  let s : Cfg q n w := initial M
  have init : widen s = (M.start,0,0,fun _ => false) := by
    have blank : (0 : BitVec (w+1)).getLsbD = fun _ => false := by funext z; simp
    exact congrArg (fun tape : ℕ → Bool => (M.start,(0 : Fin (n+1)),(0 : ℕ),tape)) blank
  constructor
  · rintro ⟨z,path,yes⟩
    rw [←init] at path
    have liftPath {z} (p : ReflTransGen (rawEdge M x w) (widen s) z) :
        ∃ c, ReflTransGen (edgeC M x) s c ∧ widen c = z := by
      induction p with
      | refl => exact ⟨s,.refl,rfl⟩
      | tail _ h ih =>
        obtain ⟨u,base,rfl⟩ := ih; obtain ⟨b,h⟩ := h
        obtain ⟨v,step,e⟩ := (sim_step M x u b _).mp h; exact ⟨v,base.tail ⟨b,step⟩,e⟩
    obtain ⟨t,h,rfl⟩ := liftPath path; exact ⟨t,h,yes⟩
  · rintro ⟨t,p,yes⟩; refine ⟨widen t,?_,yes⟩; rw [←init]
    apply ReflTransGen.lift widen (p := rawEdge M x w) _ _ _ p
    rintro u v ⟨b,step⟩; exact ⟨b,(sim_step M x u b _).mpr ⟨v,step,rfl⟩⟩

/-- **Vertex count of the configuration matrix.**
For $q$ labels, $n$ input bits and $w+1$ work bits, enumerate every control, head-position and
tape-content combination in mixed radix, then add one accepting sink. This counts unreachable
configurations as well; none must be found or removed before requesting an adjacency bit.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.4, proof of Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source represents the machine configuration graph by an implicit adjacency matrix. The
mixed-radix vertex count for this particular bounded machine is proved by its construction
here. -/
def vertices (q n w : ℕ) := q*((n+1)*((w+1)*2^(w+1)))+1
private def tapeE (W : ℕ) : BitVec W ≃ Fin (2^W) :=
  ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
private def rank : Cfg q n w ≃ Fin (vertices q n w - 1) :=
  ((Equiv.refl _).prodCongr (((Equiv.refl _).prodCongr
    (((Equiv.refl _).prodCongr (tapeE _)).trans finProdFinEquiv)).trans finProdFinEquiv)).trans
    finProdFinEquiv
private def layout : Option (Cfg q n w) ≃ Fin (vertices q n w) :=
  (Equiv.optionCongr rank).trans finSuccEquivLast.symm
/-- **Source and target identifiers of the implicit graph.**
For a machine, input length and budget, the source encodes its initial label, heads at zero and
blank work tape. The distinct target is the extra sink, even if the machine accepts immediately.
These identifiers require no knowledge of whether any computation accepts.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.4, proof of Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source represents the machine configuration graph by an implicit adjacency matrix. The
source vertex and separate accepting sink in this layout are defined here. -/
@[no_expose] def endpoints (M : Machine q) (n w : ℕ) :
    Fin (vertices q n w) × Fin (vertices q n w) :=
  (layout (some (initial M : Cfg q n w)),layout none)
private def arc : Option (Cfg q n w) → Option (Cfg q n w) → Bool
  | none,_ => false
  | some c,none => M.accepts c.1
  | some c,some z => compact M x c false == some z || compact M x c true == some z
private theorem arc_step (u v : Cfg q n w) : arc M x (some u) (some v) = true ↔ edgeC M x u v := by
  simp [arc,edgeC,Bool.exists_bool]

/-- **Implicit row-major adjacency query.**
Given a local machine, an input, a work budget and an address $j$, return the bit in row
$\lfloor j/V\rfloor$ and column $j\bmod V$, or no bit past the $V^2$-bit matrix. Decode the
two vertex numbers and compare the destination with each possible local successor of the source.
Accepting configurations link to the extra sink. The matrix itself is never constructed.

Source: Arora–Barak, 8 January 2007 joint web draft, §4.4, proof of Theorem 4.16, pp. 85–86,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The row here is the source and the column
the successor, implementing the directed path from the initial configuration to acceptance. -/
@[no_expose] def matrixBit (w j : ℕ) : Option Bool :=
  if h : j < vertices q n w * vertices q n w then
    let (a,b) := finProdFinEquiv.symm (⟨j,h⟩ : Fin (vertices q n w * vertices q n w))
    some (arc M x (layout.symm a) (layout.symm b))
  else none
private theorem cell (a b : Option (Cfg q n w)) :
    matrixBit M x w (finProdFinEquiv (layout a,layout b)).val = some (arc M x a b) := by
  simp only [matrixBit,Fin.isLt,↓reduceDIte,Fin.eta,Equiv.symm_apply_apply]
private theorem sink_path (c : Cfg q n w) :
    ReflTransGen (fun u v => arc M x u v = true) (some c) none ↔
    ∃ t, ReflTransGen (edgeC M x) c t ∧ M.accepts t.1 = true := by
  constructor
  · intro h
    have inv {v} (p : ReflTransGen (fun a b => arc M x a b = true) (some c) v) :
        match v with
        | some t => ReflTransGen (edgeC M x) c t
        | none => ∃ t, ReflTransGen (edgeC M x) c t ∧ M.accepts t.1 = true := by
      induction p with
      | refl => exact .refl
      | @tail a b _ e ih => cases a with
        | none => simp [arc] at e
        | some u => cases b with
          | none => exact ⟨u,ih,e⟩
          | some v => exact ih.tail ((arc_step M x u v).mp e)
    exact inv h
  · rintro ⟨t,path,yes⟩; exact (ReflTransGen.lift some (p := fun a b => arc M x a b = true)
      (fun u v h => (arc_step M x u v).mpr h) _ _ path).tail yes

/-- **Bounded machine acceptance equals reachability in the implicit matrix.**
For a binary nondeterministic machine on an $n$-bit input, acceptance without leaving $w+1$
work cells is equivalent to a finite directed path from the encoded blank starting state to
the final sink. Edges in the path are precisely the true bits of the row-major query procedure.
This holds for arbitrary branch lengths, including cycles, rejection, and immediate acceptance.

Source: Arora–Barak, 8 January 2007 joint web draft, §4.4, Theorem 4.16, pp. 85–86,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the configuration-graph map
for the stated local model, not the full class-completeness theorem for a list-encoded graph. -/
theorem reduction_correct (w : ℕ) :
    let (s,t) := endpoints M n w
    s ≠ t ∧ (acceptsWithin M x w ↔ ReflTransGen
      (fun a b => matrixBit M x w (finProdFinEquiv (a,b)).val = some true) s t) := by
  dsimp only [endpoints]
  let s : Cfg q n w := initial M
  refine ⟨fun e => Option.some_ne_none _ (layout.injective e),?_⟩
  rw [path_iff,←sink_path]; constructor
  · intro p; exact ReflTransGen.lift layout (p := fun a b =>
      matrixBit M x w (finProdFinEquiv (a,b)).val = some true)
      (fun a b h => (cell M x a b).trans (congrArg some h)) _ _ p
  · intro p; have h := ReflTransGen.lift layout.symm (p := fun u v => arc M x u v = true)
      (fun a b (e : matrixBit M x w
      (finProdFinEquiv (a,b)).val = some true) => by
        have hh := cell M x (layout.symm a) (layout.symm b)
        rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,e] at hh
        exact Option.some.inj hh.symm) _ _ p
    simpa [s,Function.onFun] using h

/-- **Polynomial matrix length and logarithmic address width.**
Suppose the work window has at most $a\lfloor\log_2(n+2)\rfloor+b$ bits. Put
$K=q2^{2b}+1$. The matrix has at most $K^2(n+2)^{4a+2}$ entries. Every in-range address, vertex
identifier and work word therefore fits in a constant times $\lceil\log_2(n+2)\rceil$ bits for
fixed $q,a,b$. The bound is on the indexed integer representation, not bit-operation time.

Source: quantitative configuration count for Arora–Barak, joint 8 January 2007 web draft,
§4.4, proof of Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source gives a polynomial matrix and logarithmic workspace; the mixed-radix factors are ours. -/
theorem matrix_bound (q n w a b : ℕ) (hw : w + 1 ≤ a * Nat.log 2 (n + 2) + b) :
    let K := q * 2^(2*b) + 1
    (vertices q n w)^2 ≤ K^2*(n+2)^(4*a+2) ∧
      (vertices q n w)^2 ≤ 2^(2*Nat.clog 2 K + (4*a+2)*Nat.clog 2 (n+2)) := by
  let N := n+2
  have powb : 2^(w+1) ≤ N^a*2^b := calc
    _ ≤ 2^(a*Nat.log 2 N+b) := Nat.pow_le_pow_right (by decide) hw
    _ = (2^(Nat.log 2 N))^a*2^b := by rw [pow_add,Nat.mul_comm a,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by dsimp [N]; omega)) _)
  have j : w+1 ≤ N^a*2^b := (Nat.le_of_lt (Nat.lt_two_pow_self)).trans powb
  have base : vertices q n w ≤ (q*2^(2*b)+1)*N^(2*a+1) := by
    have prod := Nat.mul_le_mul j powb
    have mul := Nat.mul_le_mul_left q (Nat.mul_le_mul (show n+1 ≤ N by dsimp [N]; omega) prod)
    have one : 1 ≤ N^(2*a+1) := Nat.one_le_pow _ _ (by dsimp [N]; omega)
    have ident : q*(N*(N^a*2^b*(N^a*2^b))) = q*2^(2*b)*N^(2*a+1) := by
      rw [Nat.mul_comm 2 b,pow_mul,Nat.mul_comm 2 a,pow_succ N,pow_mul]; ring
    rw [ident] at mul; unfold vertices; nlinarith
  have first := Nat.pow_le_pow_left base 2
  have eq : ((q*2^(2*b)+1)*N^(2*a+1))^2 = (q*2^(2*b)+1)^2*N^(4*a+2) := by
    rw [mul_pow,←pow_mul]; congr 2; ring
  rw [eq] at first; refine ⟨first,first.trans ?_⟩
  let K := q*2^(2*b)+1
  change K^2*N^(4*a+2) ≤ _
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) K) 2)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) N) (4*a+2))
  convert h using 1; rw [pow_add,Nat.mul_comm 2 (Nat.clog 2 K),pow_mul,
    Nat.mul_comm (4*a+2) (Nat.clog 2 N),pow_mul]

private def load (L : ℕ) (r : Fin (L + 1)) (b : Bool) : Fin (L + 1) :=
  ⟨min (2*r.val+b.toNat) L,by omega⟩
private def address (bits : List Bool) := bits.foldl (fun r b => 2*r+b.toNat) 0
private theorem load_eq (L : ℕ) (bits : List Bool) (r : ℕ) :
    (bits.foldl (load L) ⟨min r L,by omega⟩).val =
      min (bits.foldl (fun r b => 2*r+b.toNat) r) L := by
  induction bits generalizing r with
  | nil => rfl
  | cons b bits ih =>
    simp only [List.foldl_cons]; rw [←ih]
    congr 2; apply Fin.ext; dsimp [load]; omega

/-- **One-pass address reader for the implicit matrix.**
Feed a query address most-significant bit first. The accumulator saturates at $V^2$, one past
the last cell, and therefore never stores a huge out-of-range address. End-of-word returns the
matrix bit or no bit on overflow. Leading zeroes and an empty encoding are allowed. Unlike the
accumulator, the read-only input and address streams are not charged as work registers.

Source: address decoding defined here for Arora–Barak, joint 8 January 2007 web draft, §4.4,
Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source
requires implicit access to output bits; it does not specify a binary address decoder. -/
@[no_expose] def readAddress (w : ℕ) (bits : List Bool) : Option Bool :=
  let L := vertices q n w * vertices q n w
  matrixBit M x w (bits.foldl (load L) 0).val

/-- **Serial decoding agrees with row-major access and bounds every address prefix.**
For each address word the serial reader returns the bit indexed by its unsigned value, with
no bit beyond the matrix. For every prefix and next digit the unreduced shift-and-add value
is at most $2V^2+1$. Thus even arbitrarily padded or overflowing queries need no growing
work register. The mixed-radix vertex decoding then uses divisions on the bounded index.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.4, proof of Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source represents the machine configuration graph by an implicit adjacency matrix. The
serial prefix bound and the saturated address decoder are proved correct here. -/
theorem address_correct (w : ℕ) (bits : List Bool) :
    let L := vertices q n w * vertices q n w
    readAddress M x w bits = matrixBit M x w (bits.foldl (fun r b => 2*r+b.toNat) 0) ∧
    ∀ pre : List Bool, ∀ b : Bool, 2 * min (pre.foldl (fun r v => 2*r+v.toNat) 0) L + b.toNat ≤
      2*L+1 := by
  let L := vertices q n w * vertices q n w
  have eq := load_eq L bits 0
  change (bits.foldl (load L) 0).val = min (address bits) L at eq
  constructor
  · change matrixBit M x w (bits.foldl (load L) 0).val = matrixBit M x w (address bits)
    rw [eq]; by_cases h : address bits < L
    · rw [min_eq_left h.le]
    · rw [min_eq_right (by omega)]
      simp only [matrixBit,show ¬ L < vertices q n w * vertices q n w from Nat.lt_irrefl L,
        show ¬ address bits < vertices q n w * vertices q n w from h,↓reduceDIte]
  · intro pre b; cases b <;> simp; omega

end Cslib.Complexity.ConfigurationMatrix
