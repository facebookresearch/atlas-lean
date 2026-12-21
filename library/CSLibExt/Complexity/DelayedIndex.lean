/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.ByContra

/-! # The self-referential exponent in delayed padding

The delimiter is the last zero. A short test word therefore refers only to the exponent at a
strictly shorter payload. Construct the exponent table without a fixed-point assumption, then
identify its entries with the least clocked machine that passes all the short tests.
-/

@[expose] public section
namespace Cslib.Complexity.DelayedIndex
private abbrev Word := List Bool

/-- **An indexed candidate's local binary tape program.**
Each control state and scanned symbol (none for blank) either returns a verdict or specifies a
new state, replacement symbol and direction. False moves left and true moves right. The program
indexing is a parameter, so no property of a particular universal encoding is assumed.

Source: Arora and Barak, 8 January 2007 joint draft, §3.4, proof of Theorem 3.4, pp. 68–69,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source defines the padding exponent by testing indexed machines on short words. The local
tape representation is defined here. -/
structure Program where
  states : ℕ
  start : Fin states
  step : Fin states → Option Bool → Bool ⊕ (Fin states × Option Bool × Bool)
private def takeRun (P : Program) (fuel : ℕ) (q : Fin P.states) (l r : List (Option Bool)) :
    Option Bool := match P.step q (r.head?.join) with
  | .inl b => some b
  | .inr (q',s,dir) => match fuel with
    | 0 => none
    | k+1 => if dir then takeRun P k q' (s::l) r.tail
             else takeRun P k q' l.tail (l.head?.join :: s :: r.tail)

/-- **Test an indexed machine at the candidate's own clock.**
On a word of length $t$, index $i$ may make $it^i$ moves. A halt at the deadline is observed;
a live state at that point yields none, not a rejecting verdict. The tape extends in both
directions and starts with exactly the given word on an otherwise blank tape.

Source: Arora and Barak, 8 January 2007 joint draft, §3.4, proof of Theorem 3.4, pp. 68–69,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source defines the padding exponent by testing indexed machines on short words. Here the
machine is run for the indexed transition budget. -/
@[no_expose] def candidate (program : ℕ → Program) (i : ℕ) (x : List Bool) : Option Bool :=
  let P := program i
  takeRun P (i*x.length^i) P.start [] (x.map some)
private def cut : Word → Option (Word × ℕ)
  | [] => none
  | b::x => match cut x with
    | some (p,k) => some (b::p,k)
    | none => if b then none else some ([],x.length)
private theorem cut_nil (n : ℕ) : cut (List.replicate n true) = none := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ,cut,ih]
private theorem cut_none (x : Word) (h : cut x = none) : x = List.replicate x.length true := by
  induction x with
  | nil => rfl
  | cons b x ih => cases e : cut x with
    | none =>
      cases b
      · simp [cut,e] at h
      · rw [List.length_cons,List.replicate_succ]; exact congrArg (true::·) (ih e)
    | some p => obtain ⟨u,v⟩ := p; simp [cut,e] at h
private theorem cut_ok (p : Word) (k : ℕ) :
    cut (p ++ false :: List.replicate k true) = some (p,k) := by
  induction p with
  | nil => simp [cut,cut_nil]
  | cons b p ih => simp [cut,ih]
private theorem cut_inv (x p : Word) (k : ℕ) (eq : cut x = some (p, k)) :
    x = p ++ false :: List.replicate k true := by
  induction x generalizing p k with
  | nil => simp [cut] at eq
  | cons b x ih => cases e : cut x with
    | none => cases b <;> simp [cut,e] at eq
              obtain ⟨rfl,rfl⟩ := eq.symm; exact congrArg (false::·) (cut_none x e)
    | some z =>
      obtain ⟨u,v⟩ := z; simp only [cut,e,Option.some.injEq,Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq; simp [ih u v e]
private def padWith (base : Word → Bool) (exponent : ℕ → ℕ) (x : Word) : Bool := match cut x with
  | none => false | some (p,k) => base p && (k == p.length^(exponent p.length))
private def samples : ℕ → List Word
  | 0 => [[]]
  | k+1 => let ws := samples k; [] :: (ws.map (false::·) ++ ws.map (true::·))
private theorem mem_samples (k : ℕ) (x : Word) : x ∈ samples k ↔ x.length ≤ k := by
  induction k generalizing x with
  | zero => simp [samples]
  | succ k ih => cases x with
    | nil => simp [samples]
    | cons b x => cases b <;> simp [samples,List.mem_map,ih]
private theorem sample_count (k : ℕ) : (samples k).length+1 = 2^(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [samples,List.length_cons,List.length_append,List.length_map]
                 rw [Nat.pow_succ,←ih]; omega
private def first (ok : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => let j := first ok k; if j < k then j else if ok k then k else k+1
private theorem first_spec (ok : ℕ → Bool) (k : ℕ) : let j := first ok k
    j ≤ k ∧ (j < k → ok j = true) ∧ ∀ i < j, ok i = false := by
  induction k with
  | zero => simp [first]
  | succ k ih =>
    dsimp only at ih ⊢; obtain ⟨le,good,least⟩ := ih
    by_cases eq : first ok k < k
    · simp only [first,ite_eq_left eq]; exact ⟨by omega,fun _ => good eq,least⟩
    · have same : first ok k = k := by omega
      by_cases o : ok k = true <;>
        simp only [first,ite_eq_right eq,o,ite_true,Bool.false_eq_true,ite_false]
      · exact ⟨by omega,fun _ => trivial,by simpa [same] using least⟩
      · have no : ok k = false := by cases e : ok k <;> simp_all
        exact ⟨le_rfl,by omega,fun i hi => if h : i = k then h ▸ no else least i (by omega)⟩
private def limit (n : ℕ) := n.log2.log2
private def agrees (P : ℕ → Program) (base : Word → Bool) (e : ℕ → ℕ) (n i : ℕ) :=
  (samples n.log2).all fun w => candidate P i w == some (padWith base e w)
private def stage (P : ℕ → Program) (base : Word → Bool) (n : ℕ) (history : List ℕ) :=
  first (agrees P base (fun j => history[j]?.getD 0) n) (limit n)
private def history (P : ℕ → Program) (base : Word → Bool) : ℕ → List ℕ
  | 0 => [] | n+1 => let h := history P base n; h ++ [stage P base n h]

/-- **The delayed padding index, built from earlier table entries only.**
At length $n$, use the integer floors of the two binary logarithms and select the first
passing index below that cap, or the cap if there is none. Test every word through the first
logarithm in length. To answer its padding query, consult only a previously computed exponent.
The supplied Boolean predicate decides the unpadded payload (satisfiability in the source).

Source: Arora–Barak, joint 8 January 2007 draft, §3.4, displayed definition of the padding
exponent in Theorem 3.4's proof, p. 69, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The executable table fixes floors and small inputs; no cubic runtime is asserted. -/
@[no_expose] def index (P : ℕ → Program) (base : List Bool → Bool) (n : ℕ) : ℕ :=
  stage P base n (history P base n)

/-- **Membership in the resulting padded language.**
Parse a binary description at its last zero. Accept just when the payload belongs to the
supplied base language and the trailing run of ones has the length prescribed by its own
padding index. Words without a delimiter are not members.

Source: Arora and Barak, 8 January 2007 joint draft, §3.4, proof of Theorem 3.4, pp. 68–69,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source defines the padding exponent by testing indexed machines on short words. The binary
representation and its membership test are given here. -/
@[no_expose] def padded (P : ℕ → Program) (base : List Bool → Bool) (x : List Bool) : Bool :=
  padWith base (index P base) x

/-- **The parser recognizes exactly the self-indexed padded words.**
A word passes exactly when it consists of an accepted payload, the delimiter zero, and the
specified power-length suffix of ones. Internal zeros in the payload cause no ambiguity.

Source: Arora and Barak, 8 January 2007 joint draft, §3.4, proof of Theorem 3.4, pp. 68–69,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source defines the padding exponent by testing indexed machines on short words. The
equivalence for this last-zero parser is proved here. -/
theorem padded_iff (P : ℕ → Program) (base : List Bool → Bool) (x : List Bool) :
    padded P base x = true ↔ ∃ p : List Bool, base p = true ∧
      x = p ++ false :: List.replicate (p.length^(index P base p.length)) true := by
  constructor
  · intro h; unfold padded padWith at h; cases eq : cut x with
    | none => simp [eq] at h
    | some u => rcases u with ⟨p,k⟩; simp only [eq,Bool.and_eq_true,beq_iff_eq] at h
                exact ⟨p,h.1,(h.2 ▸ cut_inv x p k eq)⟩
  · rintro ⟨p,h,rfl⟩; simp [padded,padWith,cut_ok,h]
private theorem history_len (P : ℕ → Program) (base : Word → Bool) (n : ℕ) :
    (history P base n).length = n := by induction n <;> simp_all [history]
private theorem lookup (P : ℕ → Program) (base : Word → Bool) (n k : ℕ) (h : k < n) :
    (history P base n)[k]? = some (index P base k) := by
  induction n with
  | zero => omega
  | succ n ih => by_cases e : k < n
                 · simpa only [history,List.getElem?_append_left (history_len P base n ▸ e)]
                     using ih e
                 · have eq : k = n := by omega
                   subst k; simp [history,index,history_len]
private theorem agrees_iff (P : ℕ → Program) (base : Word → Bool) (n i : ℕ) :
    agrees P base (fun j => (history P base n)[j]?.getD 0) n i = true ↔
      ∀ x : Word, x.length ≤ n.log2 → candidate P i x = some (padded P base x) := by
  simp only [agrees,List.all_eq_true,mem_samples,beq_iff_eq]
  apply forall_congr'; intro x; apply forall_congr'; intro hx
  unfold padded padWith; cases e : cut x with
  | none => rfl
  | some z => obtain ⟨p,k⟩ := z; have len := congrArg List.length (cut_inv x p k e)
              simp only [List.length_append,List.length_cons,List.length_replicate] at len
              have lower : p.length < n := by have := Nat.log2_le_self n; omega
              simp [lookup P base n _ lower]

/-- **Least passing clock and first counterexample characterization.**
The selected index is at most the double-log cap. Below the cap it answers every short test
correctly, and each smaller candidate times out or answers wrongly on a particular short word.
This equation uses the finished padded language even though construction only used a prefix
of the exponent table. At cap zero the correctness clause is vacuous.

Source: Arora and Barak, 8 January 2007 joint draft, §3.4, proof of Theorem 3.4, pp. 68–69,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source defines the padding exponent by testing indexed machines on short words. The tests
and counterexamples below the cap are formalized here. -/
theorem index_spec (P : ℕ → Program) (base : List Bool → Bool) (n : ℕ) :
    let j := index P base n
    j ≤ n.log2.log2 ∧ (j < n.log2.log2 → ∀ x : List Bool, x.length ≤ n.log2 →
      candidate P j x = some (padded P base x)) ∧ ∀ i < j, ∃ x : List Bool,
        x.length ≤ n.log2 ∧ candidate P i x ≠ some (padded P base x) := by
  obtain ⟨le,good,least⟩ := first_spec
    (agrees P base (fun j => (history P base n)[j]?.getD 0) n) (limit n)
  refine ⟨le,fun h => (agrees_iff ..).mp (good h),?_⟩
  intro i hi; by_contra! no; have pass := (agrees_iff P base n i).mpr no
  have fail := least i hi; simp [pass] at fail

/-- **Boundedness versus escape of the self-referential exponent.**
A globally correct clocked index bounds every exponent. Conversely, if each candidate fails
somewhere, the exponents eventually exceed every fixed bound. The proof uses finitely many
counterexamples at a time and grows both the short-input window and the search cap; it does
not presume that the value at the cap itself has passed its tests.

Source: the two index arguments in Arora–Barak, joint 8 January 2007 draft, §3.4, proof of
Theorem 3.4, p. 69, <https://theory.cs.princeton.edu/complexity/book.pdf>. The conclusions
concern the clocked family, not hardness reductions or a separation of canonical classes. -/
theorem index_alternative (P : ℕ → Program) (base : List Bool → Bool) :
    (∀ i, (∀ x, candidate P i x = some (padded P base x)) → ∀ n, index P base n ≤ i) ∧
    ((∀ i, ∃ x, candidate P i x ≠ some (padded P base x)) ↔
      ∀ K, ∃ N, ∀ n ≥ N, K < index P base n) := by
  have bounded (i : ℕ) (pass : ∀ x, candidate P i x = some (padded P base x)) (n : ℕ) :
      index P base n ≤ i := by
    by_contra! lt; obtain ⟨x,_,bad⟩ := (index_spec P base n).2.2 i lt; exact bad (pass x)
  refine ⟨bounded,?_,?_⟩
  · intro fails K
    have finite (k : ℕ) : ∃ L, ∀ i ≤ k, ∃ x : Word,
        x.length ≤ L ∧ candidate P i x ≠ some (padded P base x) := by
      induction k with
      | zero =>
        obtain ⟨w,h⟩ := fails 0; refine ⟨w.length,fun i hi => ?_⟩
        obtain rfl : i = 0 := by omega
        exact ⟨w,le_rfl,h⟩
      | succ k ih => obtain ⟨L,hl⟩ := ih; obtain ⟨w,h⟩ := fails (k+1)
                     refine ⟨max L w.length,fun i hi => ?_⟩; by_cases e : i = k+1
                     · exact ⟨w,Nat.le_max_right ..,e ▸ h⟩
                     · obtain ⟨z,sz,bad⟩ := hl i (by omega)
                       exact ⟨z,sz.trans (Nat.le_max_left ..),bad⟩
    obtain ⟨L,hl⟩ := finite K
    refine ⟨2^(max L (2^(K+1))),fun n hn => ?_⟩
    have hn0 : n ≠ 0 := by have := Nat.two_pow_pos (max L (2^(K+1))); omega
    have log := (Nat.le_log2 hn0).mpr hn
    have window : L ≤ n.log2 := (Nat.le_max_left ..).trans log
    have ll : 2^(K+1) ≤ n.log2 := (Nat.le_max_right ..).trans log
    have cap := (Nat.le_log2 (by have := Nat.two_pow_pos (K+1); omega : n.log2 ≠ 0)).mpr ll
    by_contra! small
    obtain ⟨x,sz,bad⟩ := hl _ small
    exact bad ((index_spec P base n).2.1 (by omega) x (sz.trans window))
  · intro escape i; by_contra! pass
    obtain ⟨N,h⟩ := escape i; have := h N le_rfl; have := bounded i pass N; omega

/-- **Increasing the input length cannot decrease the selected index.**
All candidates strictly below the earlier index have short failures. These words remain in
any larger test window. Once the cap rises above an index, that index can be selected only by
actually passing. This includes lengths where the old index was merely the fallback cap.

Source: Arora and Barak, 8 January 2007 joint draft, §3.4, proof of Theorem 3.4, pp. 68–69,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source defines the padding exponent by testing indexed machines on short words. Here
monotonicity is proved using nested finite test sets. -/
theorem index_mono (P : ℕ → Program) (base : List Bool → Bool) {a b : ℕ} (ab : a ≤ b) :
    index P base a ≤ index P base b := by
  have lg {x y : ℕ} (h : x ≤ y) : x.log2 ≤ y.log2 := by
    by_cases z : x = 0
    · simp [z]
    · exact (Nat.le_log2 (by omega)).mpr (((Nat.le_log2 z).mp le_rfl).trans h)
  by_contra! rev
  obtain ⟨x,sz,bad⟩ := (index_spec P base a).2.2 _ rev
  have cap := (index_spec P base a).1.trans (lg (lg ab))
  exact bad ((index_spec P base b).2.1 (by omega) x (sz.trans (lg ab)))

private def unary : Word → Option (ℕ × Word)
  | [] => none | false::s => some (0,s) | true::s => (unary s).map fun (k,t) => (k+1,t)
private def execute (assignment : Word) : ℕ → Word → List Bool → Option Bool
  | _,[],[b] => some b
  | k+1,false::false::p,a::b::stack => execute assignment k p ((!(a && b))::stack)
  | k+1,false::true::p,stack => execute assignment k p (false::stack)
  | k+1,true::p,stack => do
    let (j,r) ← unary p
    execute assignment k r ((assignment[j]?.getD false)::stack)
  | _,_,_ => none

/-- **Evaluate a binary postfix Boolean formula.**
An opcode 00 applies NAND, 01 pushes false, and 1 followed by a zero-terminated unary index
pushes a variable. Return none on malformed code, including a non-singleton final stack.
A variable index is bounded by the code length. Short assignments are filled with zeros.

Source: concrete satisfiability predicate for Arora–Barak, joint 8 January 2007 web draft,
§3.4, Theorem 3.4 proof, pp. 68–69, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source does not prescribe this binary formula syntax. -/
@[no_expose] def formulaValue (formula assignment : List Bool) : Option Bool :=
  execute assignment formula.length formula []

/-- **Satisfiability of a binary postfix NAND formula, by enumerating assignments.**
The predicate is true exactly when some assignment of length at most the code length of the
formula makes `formulaValue` return `some true`. This is the unpadded base predicate.

Source: the satisfiability language that is padded in Arora–Barak, joint 8 January 2007 draft,
§3.4, proof of Theorem 3.4, p. 68, <https://theory.cs.princeton.edu/complexity/book.pdf>.
Assignment enumeration here is an explicit decider for short payloads, not polynomial-time SAT. -/
@[no_expose] def satBase (formula : List Bool) : Bool :=
  (samples formula.length).any fun a => formulaValue formula a == some true

/-- **The padded SAT language consists exactly of padded satisfiable formulas.**
For the concrete base predicate, padded membership means there is a well-formed accepting
formula assignment, of length at most the formula's code length, and precisely the suffix
required by the exponent for that formula. The formula code, satisfying row and padding
delimiter must all agree with the same payload. The same base predicate is used for the
payload and inside the exponent, through `index P satBase`.

Source: Arora and Barak, 8 January 2007 joint draft, §3.4, proof of Theorem 3.4, pp. 68–69,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source defines the padding exponent by testing indexed machines on short words. This
instance uses the binary postfix encoding defined here. -/
theorem padded_sat (P : ℕ → Program) (word : List Bool) :
    padded P satBase word = true ↔ ∃ p a : List Bool, a.length ≤ p.length ∧
      formulaValue p a = some true ∧
      word = p ++ false :: List.replicate (p.length^(index P satBase p.length)) true := by
  rw [padded_iff]; simp only [satBase,List.any_eq_true,mem_samples,beq_iff_eq]; grind

end Cslib.Complexity.DelayedIndex
