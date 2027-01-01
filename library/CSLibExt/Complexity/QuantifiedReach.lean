/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Logics.Propositional.Defs
public import CSLibExt.Complexity.Savitch
public import CSLibExt.Logics.Propositional.QuantifiedFormula
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A single-copy quantified formula for directed reachability

A bank is a tuple of Boolean variables, not a new quantifier primitive. At each level the
compiler emits individual bit binders and an implication whose antecedent compares four pairs
of banks. Only the newly bound banks are fresh; the selected endpoint banks are deliberately
reused as the endpoints of the recursive call.

The named syntax stays internal to the construction; `toQBF` translates both compiler outputs
into the quantified propositional formulas `Cslib.Logic.QuantifiedPL.Formula`, preserving truth
and node count.
-/

@[expose] public section

namespace Cslib.Complexity.QuantifiedReach

open Cslib.Logic.PL Relation
variable {m : ℕ}
private abbrev Word (m : ℕ) := Fin m → Bool
private abbrev Key (m : ℕ) := ℕ × Fin m
private abbrev Env (m : ℕ) := Key m → Bool
private abbrev Matrix (m : ℕ) := Proposition (Bool × Fin m)

private def val {V : Type} (r : V → Bool) : Proposition V → Bool
  | .atom x => r x
  | .falsum => false
  | .and p q => val r p && val r q
  | .or p q => val r p || val r q
  | .imp p q => !(val r p) || val r q

/-- **Directed edges given by a Boolean matrix formula.**
The vertices are $m$-bit words. In a propositional formula on two banks of $m$ bits, assign the
false-tagged bank to the source word and the true-tagged bank to the destination. The resulting
Boolean value decides adjacency, without assuming symmetry, reflexivity or determinism.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.3, proof of Theorem 4.11, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The proof recursively expresses bounded reachability in a configuration graph with one copy of
the previous formula. Here an arbitrary adjacency formula on pairs of bit strings is supplied,
not constructed from a machine. -/
@[no_expose] def edge (e : Proposition (Bool × Fin m)) (x y : Fin m → Bool) : Bool :=
  val (fun (b,i) => if b then y i else x i) e

/-- **Bit-quantified formulas with propositional guards.**
A leaf is a propositional formula on named bits. A guard is ordinary implication with a
propositional antecedent, and a binder quantifies exactly one named Boolean variable, existentially
for true and universally for false. The tree is syntax; two occurrences are counted separately.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.3, proof of Theorem 4.11, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The proof recursively expresses bounded reachability in a configuration graph with one copy of
the previous formula. The bit-quantified syntax with propositional guards is defined here. -/
inductive Formula (V : Type) where
  | leaf (p : Proposition V)
  | guard (p : Proposition V) (body : Formula V)
  | bind (ex : Bool) (v : V) (body : Formula V)

/-- **Truth of a guarded bit-quantified formula.**
Given Boolean values for the free names, a guard tests its antecedent under the current values.
Each binder replaces just its named bit for the scope of its body. Existential truth requires
one of the two bit choices to work; universal truth requires both.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.3, proof of Theorem 4.11, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The proof recursively expresses bounded reachability in a configuration graph with one copy of
the previous formula. The semantics of these individual bit binders and propositional guards
is defined here. -/
@[no_expose] def holds {V : Type} [DecidableEq V] : Formula V → (V → Bool) → Prop
  | .leaf p,r => val r p = true
  | .guard p f,r => val r p = true → holds f r
  | .bind ex v f,r => if ex then ∃ b, holds f (Function.update r v b)
    else ∀ b, holds f (Function.update r v b)

private def nodes {V : Type} : Proposition V → ℕ
  | .atom _ | .falsum => 1
  | .and p q | .or p q | .imp p q => nodes p + nodes q + 1

/-- **Tree size with individual bit quantifiers.**
Count every atom, false constant, Boolean connective and one-bit binder as one node. A guard
costs one implication plus its antecedent and body, with no sharing discount. This is a node
count, not the bit cost of serializing variable addresses.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.3, proof of Theorem 4.11, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The proof recursively expresses bounded reachability in a configuration graph with one copy of
the previous formula. The tree-size convention counting each bit quantifier and propositional
connective is defined here. -/
@[no_expose] def treeSize {V : Type} : Formula V → ℕ
  | .leaf p => nodes p
  | .guard p f => nodes p + treeSize f + 1
  | .bind _ _ f => treeSize f + 1

private def vars (k : ℕ) := (List.finRange m).map (fun i => (k,i))
private def bindAll {V} (ex : Bool) (xs : List V) (body : Formula V) :=
  xs.foldr (Formula.bind ex) body
private def sameOff {V} (xs : List V) (a b : V → Bool) := ∀ i, i ∉ xs → a i = b i
private theorem off_cons {V} [DecidableEq V] (i : V) (xs : List V) (a b : V → Bool) :
    sameOff (i::xs) a b ↔ ∃ bit, sameOff xs (Function.update a i bit) b := by
  constructor
  · intro h; refine ⟨b i,fun j hj => ?_⟩; by_cases e : j = i
    · simp [e]
    · rw [Function.update_of_ne e]; exact h j (by simp [e,hj])
  · rintro ⟨bit,h⟩ j hj; have ne : j ≠ i := fun e => hj (by simp [e])
    simpa [ne] using h j (fun mem => hj (List.mem_cons_of_mem _ mem))
private theorem list_sem {V} [DecidableEq V] (ex : Bool) (xs : List V) (body : Formula V) (r) :
    holds (bindAll ex xs body) r ↔ if ex then ∃ a, sameOff xs r a ∧ holds body a
      else ∀ a, sameOff xs r a → holds body a := by
  induction xs generalizing r with
  | nil =>
    have eq (a : V → Bool) : sameOff [] r a ↔ r = a := by simp [sameOff,funext_iff]
    cases ex <;> simp [bindAll,eq]
  | cons i xs ih =>
    change holds (.bind ex i (bindAll ex xs body)) r ↔ _
    cases ex <;> simp only [holds, Bool.false_eq_true, ↓reduceIte, ih, off_cons] <;> grind

private def readBank (r : Env m) (k : ℕ) : Word m := fun i => r (k,i)
private def writeBank (r : Env m) (k : ℕ) (v : Word m) : Env m :=
  fun (j,i) => if j = k then v i else r (j,i)
private theorem bank_sem (ex : Bool) (k : ℕ) (f : Formula (Key m)) (r) :
    holds (bindAll ex (vars k) f) r ↔ if ex then ∃ w, holds f (writeBank r k w)
      else ∀ w, holds f (writeBank r k w) := by
  have off (w : Word m) : sameOff (vars k) r (writeBank r k w) := by
    rintro ⟨j,i⟩ h; by_cases e : j = k <;> simp_all [vars,writeBank]
  have canon (a : Env m) (h : sameOff (vars k) r a) : a = writeBank r k (readBank a k) := by
    funext ⟨j,i⟩; by_cases e : j = k
    · simp [writeBank,readBank,e]
    · exact (h _ (by simp [vars,Ne.symm e])).symm.trans (by simp [writeBank,e])
  rw [list_sem]; cases ex <;> simp only [Bool.false_eq_true,↓reduceIte]
  · exact ⟨fun h w => h _ (off w),fun h a ha => canon a ha ▸ h _⟩
  · exact ⟨fun ⟨a,ha,h⟩ => ⟨_,canon a ha ▸ h⟩,fun ⟨w,h⟩ => ⟨_,off w,h⟩⟩

private def iffBit {V} (x y : V) : Proposition V :=
  .and (.imp (.atom x) (.atom y)) (.imp (.atom y) (.atom x))
private def equal (a b : ℕ) (is : List (Fin m)) : Proposition (Key m) :=
  is.foldr (fun i => Proposition.and (iffBit (a,i) (b,i))) (.imp .falsum .falsum)
private theorem equal_sem (a b : ℕ) (is : List (Fin m)) (r : Env m) : val r (equal a b is) = true ↔
    ∀ i ∈ is, r (a,i) = r (b,i) := by
  induction is with
  | nil => simp [equal,val]
  | cons i is ih =>
    change (val r (iffBit (a,i) (b,i)) && val r (equal a b is)) = true ↔ _
    rw [Bool.and_eq_true,ih]; cases e : r (a,i) <;> cases h : r (b,i) <;>
      simp [iffBit,val,e,h]
private abbrev same (a b : ℕ) : Proposition (Key m) := equal a b (List.finRange m)
private theorem same_sem (a b : ℕ) (r : Env m) :
    val r (same a b) = true ↔ readBank r a = readBank r b := by
  simp [same,equal_sem,readBank,funext_iff]
private def putEdge (e : Matrix m) (a b : ℕ) : Proposition (Key m) :=
  e.subst fun (tag,i) => .atom (if tag then b else a,i)
private theorem put_eval (e : Matrix m) (a b) (r : Env m) :
    val r (putEdge e a b) = edge e (readBank r a) (readBank r b) := by
  induction e with
  | atom t => rcases t with ⟨_ | _,i⟩ <;> rfl
  | falsum => rfl
  | and _ _ il ir => exact congrArg₂ Bool.and il ir
  | or _ _ il ir => exact congrArg₂ Bool.or il ir
  | imp _ _ il ir => exact congrArg₂ (fun x y : Bool => !x || y) il ir

private def build (e : Matrix m) : ℕ → ℕ → ℕ → ℕ → Formula (Key m)
  | 0, _, a, b => .leaf (.or (same a b) (putEdge e a b))
  | d+1, k, a, b =>
    let u := k+1
    let v := k+2
    let g := Proposition.or (.and (same u a) (same v k)) (.and (same u k) (same v b))
    bindAll true (vars k) (bindAll false (vars u) (bindAll false (vars v)
      (.guard g (build e d (k+3) u v))))

/-- **Single-copy quantified reachability formula.**
Supply an adjacency formula for pairs of $m$-bit vertices and a recursion depth $d$. Free banks
zero and one name the directed endpoints. Each level guesses a midpoint and universally selects
two banks, testing the recursively generated formula only when that pair is a directed half of
the proposed route. The base permits equality as well as an edge, so zero-length walks count.

Source: Arora–Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft,
§4.3, proof of Theorem 4.11, pp. 81–82, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The endpoint comparisons here implement the two directed halves described in the prose. -/
@[no_expose] def compile (e : Proposition (Bool × Fin m)) (d : ℕ) : Formula (ℕ × Fin m) :=
  build e d 2 0 1

private theorem corrected (e : Matrix m) (d k a b : ℕ) (ha : a < k) (hb : b < k) (r : Env m) :
    holds (build e d k a b) r ↔ Savitch.reachIn (fun x y => edge e x y = true) d
      (readBank r a) (readBank r b) = true := by
  induction d generalizing k a b r with
  | zero => simp [build,holds,val,same_sem,put_eval,Savitch.reachIn]
  | succ d ih =>
    simp only [build,bank_sem,Bool.false_eq_true,↓reduceIte,holds,val,Bool.or_eq_true,
      Bool.and_eq_true,same_sem,ih (k+3) (k+1) (k+2) (by omega) (by omega),Savitch.reachIn,
      decide_eq_true_eq]
    have rd (env : Env m) (j l) (w : Word m) : readBank (writeBank env j w) l =
        if l = j then w else readBank env l := by
      funext i; by_cases h : l = j <;> simp [h,readBank,writeBank]
    simp only [rd,show k+1 ≠ k by omega,show k+2 ≠ k by omega,show k+1 ≠ k+2 by omega,
      show k ≠ k+1 by omega,show k ≠ k+2 by omega,show a ≠ k+2 by omega,show b ≠ k+2 by omega,
      show a ≠ k+1 by omega,show b ≠ k+1 by omega,ha.ne,hb.ne,ite_false,ite_true]
    constructor
    · rintro ⟨mid,check⟩; refine ⟨mid,check _ _ (.inl ⟨rfl,rfl⟩),check _ _ (.inr ⟨rfl,rfl⟩)⟩
    · rintro ⟨mid,h₁,h₂⟩; refine ⟨mid,?_⟩; rintro x y (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> assumption

private theorem bank_nodes (a b : ℕ) (is : List (Fin m)) :
    nodes (equal a b is) = 8 * is.length + 3 := by
  induction is with
  | nil => rfl
  | cons i is ih => change 7 + nodes (equal a b is) + 1 = _; rw [ih,List.length_cons]; omega
private theorem renamed_nodes (e : Matrix m) (a b) : nodes (putEdge e a b) = nodes e := by
  induction e with
  | atom p => cases p with | mk t i => cases t <;> rfl
  | falsum => rfl
  | and p q il ir | or p q il ir | imp p q il ir =>
    change nodes (putEdge p a b) + nodes (putEdge q a b) + 1 = nodes p + nodes q + 1
    rw [il,ir]
private theorem bound_nodes {V} (ex : Bool) (xs : List V) (f : Formula V) :
    treeSize (bindAll ex xs f) = treeSize f + xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change treeSize (bindAll ex xs f) + 1 = _; rw [ih,List.length_cons]; omega
private theorem build_nodes (e : Matrix m) (d k a b : ℕ) :
    treeSize (build e d k a b) = nodes e + 8*m + 4 + d*(35*m+16) := by
  induction d generalizing k a b with
  | zero =>
    simp only [build,treeSize,nodes,bank_nodes,renamed_nodes,same,List.length_finRange]; omega
  | succ d ih =>
    simp only [build,bound_nodes,vars,List.length_map,List.length_finRange,treeSize,nodes,same,
      bank_nodes,ih,Nat.succ_mul]; omega

/-- **Truth of the single-copy formula is bounded directed reachability.**
For any adjacency formula on two $m$-bit banks, every depth $d$ and every Boolean assignment,
the compiled formula holds exactly when the word in bank zero can reach the word in bank one
in at most $2^d$ edges. Banks not used as endpoints need no initialization.

Source: Arora–Barak, 8 January 2007 web draft, §4.3, proof of Theorem 4.11, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The direction of both halves and the
reflexive base here implement the stated bounded-path invariant; no class hardness is asserted. -/
theorem bounded_correct (e : Proposition (Bool × Fin m)) (d : ℕ) (r : ℕ × Fin m → Bool) :
    holds (compile e d) r ↔ RelatesWithinSteps (fun x y => edge e x y = true)
      (fun i => r (0,i)) (fun i => r (1,i)) (2 ^ d) :=
  (corrected e d 2 0 1 (by decide) (by decide) r).trans (Savitch.reachIn_iff_relatesWithinSteps ..)

/-- **Exact tree-size cost of repeated midpoint tests.**
If the supplied edge formula has $s$ syntax nodes and vertices have $m$ bits, the depth-$d$
formula uses $s+8m+4+d(35m+16)$ nodes. Equality and pair tests are expanded into propositional
connectives; all $3m$ quantifiers per level are individual bit binders. At $d=m$ the overhead
is quadratic in $m$ even when measured as a tree with no subformula sharing.

Source: Arora–Barak, 8 January 2007 web draft, §4.3, proof of Theorem 4.11, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives $O(m)$ growth per level
for a linear-size adjacency description; the constants count the syntax used here. -/
theorem compile_size (e : Proposition (Bool × Fin m)) (d : ℕ) :
    treeSize (compile e d) = treeSize (.leaf e) + 8 * m + 4 + d * (35 * m + 16) :=
  build_nodes e d 2 0 1

/-- **Testing unrestricted reachability in a succinct directed graph.**
For any formula describing edges between $m$-bit vertices, $m$ levels of the construction suffice
for a walk of any finite length. The free variables in bank zero specify the starting vertex;
bank one specifies the target. The empty walk succeeds even without an explicit self-loop.

Source: Arora–Barak, 8 January 2007 web draft, §4.3, proof of Theorem 4.11, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the graph-to-formula construction,
not a proof of complexity-class completeness or of a machine-to-graph encoding. -/
theorem reachability_correct (e : Proposition (Bool × Fin m)) (r : ℕ × Fin m → Bool) :
    holds (compile e m) r ↔ ReflTransGen (fun x y => edge e x y = true)
      (fun i => r (0,i)) (fun i => r (1,i)) := by
  rw [bounded_correct]; constructor
  · rintro ⟨_,_,p⟩; exact p.reflTransGen
  · intro h; obtain ⟨j,p,hj⟩ := h.relatesInSteps_lt_encard
    have ub := Set.encard_le_encard (Set.subset_univ
      {y | ReflTransGen (fun x y => edge e x y = true) (fun i => r (0,i)) y})
    have count : (Set.univ : Set (Fin m → Bool)).encard = ((2^m : ℕ) : ℕ∞) := by
      simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    rw [count] at ub
    exact ⟨j,by exact_mod_cast (hj.trans_le ub).le,p⟩

private def pin (k : ℕ) (x : Word m) (is : List (Fin m)) : Proposition (Key m) :=
  is.foldr (fun i => Proposition.and
    (if x i then .atom (k,i) else .imp (.atom (k,i)) .falsum)) (.imp .falsum .falsum)
private theorem pin_eval (k : ℕ) (x : Word m) (is : List (Fin m)) (r : Env m) :
    val r (pin k x is) = true ↔ ∀ i ∈ is, r (k,i) = x i := by
  induction is with
  | nil => simp [pin,val]
  | cons i is ih =>
    change (val r (if x i then _ else _) && val r (pin k x is)) = true ↔ _
    rw [Bool.and_eq_true,ih]; cases h : x i <;> cases e : r (k,i) <;> simp [val,h,e]
private theorem pin_nodes (k : ℕ) (x : Word m) (is : List (Fin m)) :
    nodes (pin k x is) ≤ 4 * is.length + 3 := by
  induction is with
  | nil => exact le_rfl
  | cons i is ih =>
    change nodes (if x i then _ else _) + nodes (pin k x is) + 1 ≤ _
    cases x i <;> simp only [Bool.false_eq_true,↓reduceIte,nodes,List.length_cons] <;> omega

/-- **A quantified reachability instance for specified endpoints.**
Given an edge formula on pairs of $m$-bit words and words $x,y$, bind the two endpoint banks
universally and guard the depth-$m$ construction by their bitwise agreement with $x,y$. Only
the requested pair imposes a condition. All variables are bound by single-bit quantifiers.

Source: Arora–Barak, 8 January 2007 web draft, §4.3, proof of Theorem 4.11, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text plugs in the endpoints;
the extra binders and constant-bit tests are the specialization used here. -/
@[no_expose] def instanceFor (e : Proposition (Bool × Fin m)) (x y : Fin m → Bool) :
    Formula (ℕ × Fin m) :=
  bindAll false (vars 0) (bindAll false (vars 1) (.guard
    (.and (pin 0 x (List.finRange m)) (pin 1 y (List.finRange m))) (compile e m)))

/-- **Truth and size of the endpoint-specific quantified formula.**
For every adjacency formula of tree size $s$ and any two $m$-bit words, the specialized formula
has the same truth under every initial assignment: it holds precisely for a directed walk from
the first word to the second. Its node count is at most $s+35m^2+34m+12$, counting each Boolean
quantifier, connective, variable occurrence and false constant separately.

Source: Arora–Barak, 8 January 2007 web draft, §4.3, proof of Theorem 4.11, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives quadratic size when the
edge description is linear in $m$; this bound keeps its size separate and counts endpoint tests. -/
theorem instance_spec (e : Proposition (Bool × Fin m)) (x y : Fin m → Bool) :
    (∀ r, holds (instanceFor e x y) r ↔ ReflTransGen (fun u v => edge e u v = true) x y) ∧
      treeSize (instanceFor e x y) ≤ treeSize (.leaf e) + 35 * m ^ 2 + 34 * m + 12 := by
  constructor
  · intro r
    simp only [instanceFor,bank_sem,Bool.false_eq_true,↓reduceIte,holds,val,Bool.and_eq_true,
      pin_eval,List.mem_finRange,forall_const,reachability_correct]
    have get (u v : Word m) (i : Fin m) : writeBank (writeBank r 0 u) 1 v (0,i) = u i := by
      simp [writeBank]
    have get' (u v : Word m) (i : Fin m) : writeBank (writeBank r 0 u) 1 v (1,i) = v i := by
      simp [writeBank]
    simp only [get,get',← funext_iff]; constructor
    · intro h; exact h x y ⟨rfl,rfl⟩
    · rintro path _ _ ⟨rfl,rfl⟩; exact path
  · have hx := pin_nodes 0 x (List.finRange m); have hy := pin_nodes 1 y (List.finRange m)
    simp only [List.length_finRange] at hx hy
    simp only [instanceFor,bound_nodes,treeSize,nodes,vars,List.length_map,List.length_finRange,
      compile_size]; nlinarith

/-! ### Translation into quantified propositional formulas -/

/-- **Truth of a quantified propositional formula.**
Given Boolean values $s$ for the $n$ free variables, a variable is true when its value is true,
falsum is false, and implication, conjunction and disjunction are read classically. A universal
(existential) quantifier holds when its body holds for both values (some value) of the new
variable at index zero, the older variables keeping their values.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.3, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This Boolean semantics for the
de Bruijn syntax is defined here. -/
def evalQBF : {n : ℕ} → Cslib.Logic.QuantifiedPL.Formula n → (Fin n → Bool) → Prop
  | _, .var i, s => s i = true
  | _, .falsum, _ => False
  | _, .imp A B, s => evalQBF A s → evalQBF B s
  | _, .and A B, s => evalQBF A s ∧ evalQBF B s
  | _, .or A B, s => evalQBF A s ∨ evalQBF B s
  | _, .all A, s => ∀ b, evalQBF A (Fin.cons b s)
  | _, .ex A, s => ∃ b, evalQBF A (Fin.cons b s)

/-- **Node count of a quantified propositional formula.**
Every variable and falsum counts one node; every implication, conjunction, disjunction and
quantifier counts one node plus the nodes of its subformulas, with no sharing.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.3, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This node count is defined here. -/
def sizeQBF : {n : ℕ} → Cslib.Logic.QuantifiedPL.Formula n → ℕ
  | _, .var _ | _, .falsum => 1
  | _, .imp A B | _, .and A B | _, .or A B => sizeQBF A + sizeQBF B + 1
  | _, .all A | _, .ex A => sizeQBF A + 1

private def propQBF {V : Type} {n : ℕ} (ρ : V → Option (Fin n)) :
    Proposition V → Cslib.Logic.QuantifiedPL.Formula n
  | .atom x => (ρ x).elim .falsum .var
  | .falsum => .falsum
  | .and p q => .and (propQBF ρ p) (propQBF ρ q)
  | .or p q => .or (propQBF ρ p) (propQBF ρ q)
  | .imp p q => .imp (propQBF ρ p) (propQBF ρ q)

/-- **Translation of named bit formulas into de Bruijn quantified formulas.**
Given $\rho$ sending each name to a free variable index or to `none`, a propositional leaf is
translated connective by connective, with an atom becoming its variable, or falsum when $\rho$
sends it to `none`. A guard becomes an implication. A binder for the name $v$ becomes an
existential quantifier for true and a universal one for false, and its body is translated with
$v$ sent to the new index zero and every other name sent to its old index shifted by one, so no
name is captured.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.3, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This translation is defined here. -/
@[no_expose] def toQBF {V : Type} [DecidableEq V] :
    {n : ℕ} → (V → Option (Fin n)) → Formula V → Cslib.Logic.QuantifiedPL.Formula n
  | _, ρ, .leaf p => propQBF ρ p
  | _, ρ, .guard p f => .imp (propQBF ρ p) (toQBF ρ f)
  | _, ρ, .bind ex v f =>
    let body := toQBF (Function.update (fun x => (ρ x).map Fin.succ) v (some 0)) f
    if ex then .ex body else .all body

private theorem prop_eval {V : Type} {n : ℕ} (ρ : V → Option (Fin n)) (s : Fin n → Bool)
    (r : V → Bool) (h : ∀ x, r x = (ρ x).elim false s) (p : Proposition V) :
    evalQBF (propQBF ρ p) s ↔ val r p = true := by
  induction p with
  | atom x => simp only [propQBF, val, h x]; cases ρ x <;> simp [evalQBF]
  | falsum => simp [propQBF, evalQBF, val]
  | and p q ihp ihq => simp [propQBF, evalQBF, val, ihp, ihq]
  | or p q ihp ihq => simp [propQBF, evalQBF, val, ihp, ihq]
  | imp p q ihp ihq =>
    simp only [propQBF, evalQBF, val, ihp, ihq]; cases val r p <;> cases val r q <;> simp

private theorem prop_size {V : Type} {n : ℕ} (ρ : V → Option (Fin n)) (p : Proposition V) :
    sizeQBF (propQBF ρ p) = nodes p := by
  induction p with
  | atom x => simp only [propQBF, nodes]; cases ρ x <;> rfl
  | falsum => rfl
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
    simp only [propQBF, sizeQBF, nodes, ihp, ihq]

private theorem toQBF_eval {V : Type} [DecidableEq V] (f : Formula V) {n : ℕ}
    (ρ : V → Option (Fin n)) (s : Fin n → Bool) (r : V → Bool)
    (h : ∀ x, r x = (ρ x).elim false s) : evalQBF (toQBF ρ f) s ↔ holds f r := by
  induction f generalizing n ρ s r with
  | leaf p => simp only [toQBF, holds]; exact prop_eval ρ s r h p
  | guard p f ih => simp only [toQBF, evalQBF, holds, prop_eval ρ s r h p, ih ρ s r h]
  | bind ex v f ih =>
    have step (b : Bool) : evalQBF (toQBF (Function.update (fun x => (ρ x).map Fin.succ) v
        (some 0)) f) (Fin.cons b s) ↔ holds f (Function.update r v b) := by
      refine ih _ _ _ fun x => ?_
      by_cases hx : x = v
      · subst hx; simp
      · rw [Function.update_of_ne hx, Function.update_of_ne hx, h x]; cases ρ x <;> simp
    cases ex <;> simp only [toQBF, holds, Bool.false_eq_true, ↓reduceIte, evalQBF, step]

private theorem toQBF_size {V : Type} [DecidableEq V] (f : Formula V) {n : ℕ}
    (ρ : V → Option (Fin n)) : sizeQBF (toQBF ρ f) = treeSize f := by
  induction f generalizing n ρ with
  | leaf p => simp only [toQBF, treeSize]; exact prop_size ρ p
  | guard p f ih => simp only [toQBF, sizeQBF, treeSize, prop_size, ih]
  | bind ex v f ih => cases ex <;> simp only [toQBF, Bool.false_eq_true, ↓reduceIte, sizeQBF,
      treeSize, ih]

/-- **Free-variable indices for the two endpoint banks.**
Bit $i$ of bank zero is sent to index $i$ and bit $i$ of bank one to index $m+i$ among $m+m$
free variables; every other bank is sent to `none`.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.3, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This indexing is defined here. -/
def endpointIndex (key : ℕ × Fin m) : Option (Fin (m + m)) :=
  if key.1 = 0 then some (Fin.castAdd m key.2)
  else if key.1 = 1 then some (Fin.natAdd m key.2) else none

/-- **The depth-$d$ formula as a quantified propositional formula.**
For an adjacency formula on two $m$-bit banks and a depth $d$, translate the depth-$d$ formula
with `endpointIndex`, giving a formula with $m+m$ free variables. Under every assignment $s$ of
these variables it holds exactly when the word $(s_0,\dots,s_{m-1})$ reaches the word
$(s_m,\dots,s_{2m-1})$ in at most $2^d$ edges, and its node count equals that of the
depth-$d$ formula.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.3, proof of Theorem 4.11, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This translation of the construction
is proved here. -/
theorem compile_toQBF (e : Proposition (Bool × Fin m)) (d : ℕ) (s : Fin (m + m) → Bool) :
    (evalQBF (toQBF endpointIndex (compile e d)) s ↔
      RelatesWithinSteps (fun x y => edge e x y = true) (fun i => s (Fin.castAdd m i))
        (fun i => s (Fin.natAdd m i)) (2 ^ d)) ∧
      sizeQBF (toQBF endpointIndex (compile e d)) = treeSize (compile e d) := by
  refine ⟨?_, toQBF_size _ _⟩
  rw [toQBF_eval (compile e d) endpointIndex s (fun key => (endpointIndex key).elim false s)
    fun _ => rfl, bounded_correct]
  simp [endpointIndex]

/-- **The endpoint-specific formula as a closed quantified propositional formula.**
For an adjacency formula on two $m$-bit banks and words $x,y$, translating the
endpoint-specific formula with every name sent to `none` gives a formula with no free
variables. It holds exactly when there is a directed walk from $x$ to $y$, and its node count
equals that of the endpoint-specific formula.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.3, proof of Theorem 4.11, pp. 81–82,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This translation of the construction
is proved here. -/
theorem instanceFor_toQBF (e : Proposition (Bool × Fin m)) (x y : Fin m → Bool) :
    (evalQBF (toQBF (fun _ => none) (instanceFor e x y) : Cslib.Logic.QuantifiedPL.Formula 0)
      Fin.elim0 ↔ ReflTransGen (fun u v => edge e u v = true) x y) ∧
      sizeQBF (toQBF (fun _ => none) (instanceFor e x y) : Cslib.Logic.QuantifiedPL.Formula 0) =
        treeSize (instanceFor e x y) :=
  ⟨(toQBF_eval _ _ _ (fun _ => false) fun _ => rfl).trans ((instance_spec e x y).1 _),
    toQBF_size _ _⟩

end Cslib.Complexity.QuantifiedReach
