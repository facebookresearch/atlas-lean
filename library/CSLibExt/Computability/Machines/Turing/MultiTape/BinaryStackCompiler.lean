/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.TuringMachine.Computable
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import MathlibExt.Computability.TuringMachine.Program
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2MultiTapeFinite
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import MathlibExt.Computability.TuringMachine.ExactStackEmbedding

/-!
# Binary stack simulation for bitstring deciders

A polynomial-time multi-stack decider with separate Boolean input and output stacks gives a
finite-state binary multi-tape decider with constant simulation overhead per step and linear I/O.
-/

namespace Cslib.Turing.MultiTapeTM.BinaryStackCompiler

open _root_.Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.TM2Recursive

/-- **Statements of a binary multi-stack machine.** For a type $K$ of stacks and a type $L$ of
labels, the statements of a multi-stack machine whose stacks are indexed by $K$ and all have the
Boolean alphabet, whose labels are the elements of $L$ and whose internal state is a Boolean. -/
public abbrev Bin (K L : Type) := TM2.Stmt (fun _ : K => Bool) L Bool

section Primitive
variable {K L : Type} (k : K)

private def putWord : List Bool → Bin K L → Bin K L
  | [], q => q
  | b :: bs, q => putWord bs (.push k (fun _ => b) q)

private def getWord : ℕ → (List Bool → Bin K L) → Bin K L
  | 0, f => .load (fun _ => false) (f [])
  | n + 1, f => .pop k (fun _ b => b.getD false) <| .branch id
      (getWord n (fun bs => f (true :: bs))) (getWord n (fun bs => f (false :: bs)))

variable [DecidableEq K]

private theorem putWord_aux (w : List Bool) (q : Bin K L) (v : Bool) (S : K → List Bool) :
    TM2.stepAux (putWord k w q) v S = TM2.stepAux q v (update S k (w ++ S k)) := by
  induction w generalizing q with
  | nil => simp [putWord]
  | cons b bs ih => simp [putWord, ih, update_self, update_idem]

private theorem getWord_aux (w rest : List Bool) (f : List Bool → Bin K L) (v : Bool)
    (S : K → List Bool) (h : S k = w ++ rest) : TM2.stepAux (getWord k w.length f) v S =
      TM2.stepAux (f w) false (update S k rest) := by
  induction w generalizing v f S with
  | nil => simp only [List.nil_append] at h; simp [getWord, ← h]
  | cons b bs ih =>
    simp only [List.length_cons, getWord, TM2.stepAux, h, List.cons_append, List.head?_cons,
      Option.getD_some, List.tail_cons, id_eq]
    cases b <;> simpa [update_idem] using ih (f := fun r => f (_ :: r))
      (v := _) (S := update S k (bs ++ rest)) (by simp)

end Primitive

/-- **Fixed-width binary codes.** A fixed-width binary code of a type $A$ of symbols consists of a
positive width, a map which sends each symbol to a bitstring of this width, its code word, and a
partial map from bitstrings to symbols, the decoding. The decoding is not required to invert the
coding. -/
public structure WordCode (A : Type) where
  /-- The common length of all code words. -/
  width : ℕ
  /-- The width is positive. -/
  pos : 0 < width
  /-- The code word of a symbol. -/
  put : A → List Bool
  /-- The symbol to which a bitstring decodes, if there is one. -/
  get : List Bool → Option A
  /-- Every code word has the length `width`. -/
  length_put : ∀ a, (put a).length = width

/-- **One-bit code.** For a bijection $e$ from a type $A$ of symbols to the Booleans, the code of
width $1$ in which the code word of $a$ is the single bit $e(a)$. A nonempty bitstring with first
bit $b$ decodes to $e^{-1}(b)$, and the empty bitstring does not decode. -/
@[expose] public def bitCode {A : Type} (e : A ≃ Bool) : WordCode A :=
  ⟨1, Nat.zero_lt_one, fun a => [e a], fun w => w.head?.map e.symm, fun _ => rfl⟩

/-- **Flags of a symbol in a list.** For a list $x_1, \dots, x_n$ of symbols and a symbol $a$, the
bitstring of length $n + 1$ whose first bit is $1$ and whose next bits say, for $i = 1, \dots, n$ in
order, whether $a = x_i$. -/
@[expose] public noncomputable def flags {A : Type} (xs : List A) (a : A) : List Bool := by
  classical
  exact true :: xs.map fun b => decide (a = b)

/-- **Code from a list of symbols.** For a list $x_1, \dots, x_n$ of symbols, the code of width
$n + 1$ in which the code word of $a$ is the bit $1$ followed by the $n$ bits which say whether
$a = x_i$. A bitstring decodes to some entry of the list, fixed by choice, whose code word it is,
and does not decode if there is no such entry. -/
@[expose] public noncomputable def finiteCode {A : Type} (xs : List A) : WordCode A := by
  classical
  exact ⟨xs.length + 1, Nat.zero_lt_succ _, flags xs,
    fun w => if h : ∃ a ∈ xs, flags xs a = w then some h.choose else none,
    fun a => by simp [flags]⟩

private theorem finiteCode_ok {A : Type} {xs : List A} {a : A} (ha : a ∈ xs) :
    (finiteCode xs).get ((finiteCode xs).put a) = some a := by
  classical
  have h : ∃ b ∈ xs, flags xs b = flags xs a := ⟨_, ha, rfl⟩
  simp only [finiteCode, dite_eq_left h, Option.some.injEq]
  have eq := List.map_inj_left.mp (List.cons.inj h.choose_spec.2).2 a ha
  simpa using eq

/-- **Codes of the stacks of a machine.** Let $M$ be a finite multi-stack machine with input stack
$k_0$ and output stack $k_1$, and let one bijection from the symbols of $k_0$ to the Booleans and
one from those of $k_1$ be given. The code of the symbols of a stack $k$ is the one-bit code of the
first bijection if $k = k_0$, the one-bit code of the second one if $k = k_1 \ne k_0$, and otherwise
the code from the chosen list of the relevant symbols of stack $k$. -/
@[expose] public noncomputable def stackCode (tm : FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool)
    (eout : tm.Γ tm.k₁ ≃ Bool) (k : tm.K) : WordCode (tm.Γ k) :=
  if hi : k = tm.k₀ then hi ▸ bitCode ein
  else if ho : k = tm.k₁ then ho ▸ bitCode eout
  else finiteCode (symList tm k)

/-- **The codes of the stacks can be decoded.** Let $M$ be a finite multi-stack machine, with
bijections from the symbols of its input stack and from those of its output stack to the Booleans.
For every stack $k$ and every relevant symbol $x$ of stack $k$, the code word of $x$ in the code of
stack $k$ decodes to $x$. -/
public theorem stackCode_ok (tm : FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool)
    {k : tm.K} {x : tm.Γ k} (hx : x ∈ relevant tm k) :
    (stackCode tm ein eout k).get ((stackCode tm ein eout k).put x) = some x := by
  by_cases hi : k = tm.k₀
  · subst k; simp [stackCode, bitCode]
  by_cases ho : k = tm.k₁
  · subst k; simp [stackCode, hi, bitCode]
  rw [stackCode, dite_eq_right hi, dite_eq_right ho]
  exact finiteCode_ok (by simpa [symList] using hx)

section Top
variable {K L A : Type} (k : K) (C : WordCode A)

private def topWord (keep : Bool) (f : Option A → Bin K L) : Bin K L :=
  .peek k (fun _ t => t.isSome) <| .branch id
    (getWord k C.width fun w => if keep then putWord k w (f (C.get w)) else f (C.get w))
    (.load (fun _ => false) (f none))

variable [DecidableEq K]

private theorem topWord_aux (xs : List A) (keep : Bool) (f : Option A → Bin K L) (v : Bool)
    (S : K → List Bool) (h : S k = xs.flatMap C.put)
    (hcode : ∀ a ∈ xs, C.get (C.put a) = some a) :
    TM2.stepAux (topWord k C keep f) v S = TM2.stepAux (f xs.head?) false
      (if keep then S else update S k (xs.tail.flatMap C.put)) := by
  cases xs with
  | nil =>
    change S k = [] at h
    have hu : update S k [] = S := h ▸ update_eq_self k S
    cases keep <;> simp [topWord, h, hu]
  | cons a xs =>
    have hpos := C.pos
    have hw := C.length_put a
    have hn : C.put a ≠ [] := by intro he; simp [he] at hw; omega
    have ht : (S k).head?.isSome = true := by simp [h, hn]
    have hs := getWord_aux k (C.put a) (xs.flatMap C.put)
      (fun w => if keep then putWord k w (f (C.get w)) else f (C.get w)) true S h
    rw [hw] at hs
    simp only [topWord, TM2.stepAux, ht, id_eq, Bool.cond_true, hs, hcode a List.mem_cons_self,
      List.head?_cons, List.tail_cons]
    cases keep
    · rfl
    · change S k = C.put a ++ xs.flatMap C.put at h
      simp [putWord_aux, update_idem, ← h]

end Top

section Compile
variable (tm : FinTM2) (C : ∀ k, WordCode (tm.Γ k))

private def binStmt : tm.Stmt → tm.σ → Bin tm.K (tm.Λ × tm.σ)
  | .push k f q, v => putWord k ((C k).put (f v)) (binStmt q v)
  | .peek k f q, v => topWord k (C k) true (fun o => binStmt q (f v o))
  | .pop k f q, v => topWord k (C k) false (fun o => binStmt q (f v o))
  | .load f q, v => binStmt q (f v)
  | .branch f q q', v => if f v then binStmt q v else binStmt q' v
  | .goto f, v => .load (fun _ => false) (.goto (fun _ => (f v, v)))
  | .halt, _ => .load (fun _ => false) .halt

/-- **The binary program of a multi-stack machine.** Let $M$ be a finite multi-stack machine and let
$C_k$ be a fixed-width binary code of the symbols of each stack $k$. The binary program has the same
stacks as $M$, with the Boolean alphabet, a Boolean internal state, and the pairs $(l, v)$ of a
label and an internal state of $M$ as labels. Its statement at $(l, v)$ is the statement of $M$ at
$l$ for the entry state $v$, in which a push onto stack $k$ writes the code word of the symbol, a
peek or a pop on a nonempty stack $k$ reads a word of the width of $C_k$ and decodes it, and a jump
to $l'$ in internal state $v'$ becomes a jump to $(l', v')$. -/
public def binProgram (lv : tm.Λ × tm.σ) := binStmt tm C (tm.m lv.1) lv.2

/-- **Stacks in binary.** For a finite multi-stack machine with a fixed-width binary code $C_k$ of
the symbols of each stack $k$, the family of bitstrings which has on stack $k$ the code words in
$C_k$ of the symbols of $S_k$, in order, where $S$ is a family of stacks of the machine. -/
@[expose] public def pack (S : ∀ k, List (tm.Γ k)) : tm.K → List Bool :=
  fun k => (S k).flatMap (C k).put

/-- **Configurations in binary.** Let $M$ be a finite multi-stack machine with a fixed-width binary
code of the symbols of each stack. A configuration of $M$ with label $l$, internal state $v$ and
stacks $S$ is sent to the configuration with label $(l, v)$, internal state false and the stacks $S$
in binary; a halted configuration, which has no label, is sent to a halted one. -/
@[expose] public def packCfg (s : tm.Cfg) : TM2.Cfg (fun _ : tm.K => Bool) (tm.Λ × tm.σ) Bool :=
  ⟨s.l.map (fun l => (l, s.var)), false, pack tm C s.stk⟩

private theorem pack_update (S : ∀ k, List (tm.Γ k)) (k : tm.K) (xs : List (tm.Γ k)) :
    pack tm C (update S k xs) = update (pack tm C S) k (xs.flatMap (C k).put) := by
  funext j
  by_cases h : j = k
  · subst j; simp [pack]
  · simp [pack, update_of_ne h]

variable (hC : ∀ k (a : tm.Γ k), a ∈ relevant tm k → (C k).get ((C k).put a) = some a)

include hC in
private theorem binStmt_aux (q : tm.Stmt) (v : tm.σ) (S : ∀ k, List (tm.Γ k))
    (hq : ∀ k, pushes tm k q ⊆ relevant tm k) (hS : Relevant tm S) :
    TM2.stepAux (binStmt tm C q v) false (pack tm C S) = packCfg tm C (TM2.stepAux q v S) := by
  induction q generalizing S v with
  | push k f q ih =>
    have hq' := fun k' => (Set.subset_union_right (s := _) (t := pushes tm k' q)).trans (hq k')
    have ha : f v ∈ relevant tm k := hq k <| Set.mem_union_left _ (by simp)
    have hS' := relevant_update tm hS (k := k) (l := f v :: S k) (fun a h =>
      (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hS k a))
    rw [binStmt, putWord_aux]
    simpa only [TM2.stepAux, pack_update, List.flatMap_cons, pack] using ih v _ hq' hS'
  | peek k f q ih =>
    rw [binStmt, topWord_aux k (C k) (S k) true _ false (pack tm C S) rfl
      (fun a h => hC k a (hS k a h))]
    exact ih _ S hq hS
  | pop k f q ih =>
    rw [binStmt, topWord_aux k (C k) (S k) false _ false (pack tm C S) rfl
      (fun a h => hC k a (hS k a h))]
    have hS' := relevant_update tm hS (k := k) (l := (S k).tail) fun a h =>
      hS k a (List.mem_of_mem_tail h)
    simpa only [Bool.false_eq_true, ite_false, TM2.stepAux, pack_update] using ih _ _ hq hS'
  | load f q ih => exact ih _ S hq hS
  | branch f q r ih₁ ih₂ =>
    cases h : f v
    · simpa only [binStmt, TM2.stepAux, h, Bool.cond_false, Bool.false_eq_true, ite_false]
        using ih₂ v S (fun k => Set.subset_union_right.trans (hq k)) hS
    · simpa only [binStmt, TM2.stepAux, h, Bool.cond_true, ite_true]
        using ih₁ v S (fun k => Set.subset_union_left.trans (hq k)) hS
  | goto => rfl
  | halt => rfl

include hC in
/-- **The binary program simulates the machine step by step.** Let $M$ be a finite multi-stack
machine and let $C_k$ be a fixed-width binary code of the symbols of each stack $k$ such that the
code word of every relevant symbol of stack $k$ decodes to this symbol. If $s$ is a configuration of
$M$ whose stacks hold only relevant symbols and $M$ runs from $s$ to a configuration $t$ in exactly
$n$ steps, then the binary program of $M$ runs from $s$ in binary to $t$ in binary in exactly $n$
steps. -/
public theorem binRun {n : ℕ} {s t : tm.Cfg} (hs : Relevant tm s.stk) (h : Run tm.m n s t) :
    Run (binProgram tm C) n (packCfg tm C s) (packCfg tm C t) := by
  induction n generalizing s with
  | zero =>
    have he : s = t := Option.some.inj h
    exact he ▸ Run.zero _
  | succ n ih =>
    unfold Run at h
    rw [iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := s
    cases l with
    | none =>
      change (flip bind (TM2.step tm.m))^[n] none = some t at h
      rw [MetaMathlibExt.TM2Program.iter_none (TM2.step tm.m) n] at h
      cases h
    | some l =>
      have hq (k) : pushes tm k (tm.m l) ⊆ relevant tm k :=
        (Set.subset_iUnion (fun l => pushes tm k (tm.m l)) l).trans Set.subset_union_left
      have hnext := (stepAuxC_enc tm _ hq v hs).2
      apply Run.head _ (ih hnext h)
      exact congrArg some (binStmt_aux tm C hC (tm.m l) v S hq hs)

end Compile

section IO
variable (tm : FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool)

/-- **The initial stacks in binary.** Let $M$ be a finite multi-stack machine, with bijections from
the symbols of its input stack $k_0$ and from those of its output stack to the Booleans. For a
bitstring $x$, take the initial stacks of $M$ on the input whose symbols correspond to the bits of
$x$ under the first bijection. In the codes of the stacks of $M$, these stacks are $x$ on stack
$k_0$ and the empty bitstring on every other stack. -/
public theorem pack_start (x : List Bool) :
    pack tm (stackCode tm ein eout) (initList tm (x.map ein.symm)).stk =
      update (fun _ => []) tm.k₀ x := by
  funext k
  by_cases h : k = tm.k₀
  · subst k
    simp [pack, stackCode, initList, bitCode, List.flatMap_map]
  · simp [pack, initList, h]

private theorem pack_end (hne : tm.k₁ ≠ tm.k₀) (b : Bool) :
    pack tm (stackCode tm ein eout) (haltList tm [eout.symm b]).stk tm.k₁ = [b] := by
  simp [pack, stackCode, haltList, hne, bitCode]

end IO

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

-- The existing binary-stack simulator loads the raw word and flushes the singleton answer.
/-- A deterministic multi-tape machine for a raw Boolean decider with distinct input and output
stacks. The result carries its tape count, state count, simulation coefficient, and a time bound
including the cost of loading the input and flushing the output bit. -/
public noncomputable def compileBitDecider {f : List Bool → Bool}
    (m : TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) f)
    (hne : m.tm.k₁ ≠ m.tm.k₀) :
    (k : ℕ) × (N : ℕ) × (A : ℕ) × {T : MultiTapeTM k Bool (Fin N) // ∀ w,
      T.Computes w [f w] ∧ T.RunsInTime w (A * m.time.eval w.length + 2 * (w.length + 1) + 4)} :=
  Classical.choice (show Nonempty _ from by
    let e := Fintype.equivFin m.tm.K
    let E : SEmb (fun _ : m.tm.K => Bool) (fun _ : Fin (Fintype.card m.tm.K) => Bool) :=
      ⟨e, e.injective, fun _ => Equiv.refl _⟩
    let C := stackCode m.tm m.inputAlphabet m.outputAlphabet
    let M := binProgram m.tm C
    let M' := fun l => mapS E id (M l)
    let i := e m.tm.k₀
    let o := e m.tm.k₁
    obtain ⟨N, A, T, ht⟩ := Cslib.Complexity.TM2ToMultiTape.exists_finMachine M'
      (m.tm.main, m.tm.initialState) false i o
    refine ⟨⟨_, N, A, T, fun w => ?_⟩⟩
    let h := m.outputsFun w
    let S := initList m.tm (w.map m.inputAlphabet.symm)
    let U := haltList m.tm [m.outputAlphabet.symm (f w)]
    have hr : Run m.tm.m h.steps S U := h.evals_in_steps
    have hb := binRun m.tm C (fun _ _ hx => stackCode_ok m.tm m.inputAlphabet m.outputAlphabet hx)
      (relevant_initList m.tm _) hr
    have ha : Agree E (pack m.tm C S.stk) (Cslib.Complexity.TM2ToMultiTape.loaded i w) := by
      rw [show pack m.tm C S.stk = _ from pack_start m.tm m.inputAlphabet m.outputAlphabet w]
      intro k
      by_cases hk : k = m.tm.k₀
      · subst k; simp [E, Cslib.Complexity.TM2ToMultiTape.loaded, i]
      · have hn := e.injective.ne hk
        simp [E, Cslib.Complexity.TM2ToMultiTape.loaded, i, hk, hn]
    obtain ⟨W, hrun, hout, _⟩ := run_embed_exact E id (M' := M') (fun _ => rfl)
      (h := hb) ha
    let d : Cslib.Complexity.TM2ToMultiTape.StackCfg (Fintype.card m.tm.K) (m.tm.Λ × m.tm.σ) Bool :=
      ⟨none, false, W⟩
    have hw : d.stk o = [f w] := by
      have hW := hout m.tm.k₁
      change W o = List.map id ((pack m.tm C U.stk) m.tm.k₁) at hW
      simpa [d, U, C, pack_end m.tm m.inputAlphabet m.outputAlphabet hne] using hW
    have ht' := ht w (m.time.eval w.length) d ⟨h.steps, h.steps_le_m, hrun⟩ rfl
    simpa only [hw, Cslib.Complexity.TM2ToMultiTape.ioCost_eq, List.length_singleton, Nat.add_assoc]
      using ht'.symm)

end Cslib.Turing.MultiTapeTM.BinaryStackCompiler
