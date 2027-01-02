/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.QueueMachine
public import CSLibExt.Computability.OneTapeMachine
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Deciding queue-machine acceptance

A queue machine accepts an input word when its run from the word followed by the marker reaches
the empty queue (`Cslib.QueueMachine.Terminates`). This file says what it means for a Turing
machine to decide acceptance. The instances are pairs of a queue machine and an input word, written
as binary words, and a decider must answer correctly on every description of such a pair.

## Main definitions

* `Cslib.QueueMachine.description`: the binary description of a queue machine and an input word,
  for an indexing of the states and an indexing of the queue symbols.
* `Cslib.QueueMachine.DecidesAcceptance`: a one-tape Turing machine halts on every such
  description, in its accepting state exactly when the queue machine accepts the word.

## Main statements

* `Cslib.QueueMachine.terminates_iff_of_description_eq`: two pairs with the same description have
  the same answer.

## Implementation notes

* Descriptions use the library's bitstring encodings (`MetaMathlibExt.BitstringEncoding`), and
  `MetaMathlibExt.BitstringEncoding.bitDecode` reads them back.
* The deciders are the machines of `CSLibExt.Computability.OneTapeMachine`, which stop in an
  accepting or a rejecting state. The machines of `Cslib.Decidability.SingleTapeDecidable` have a
  single halting state and leave their answer on the tape.

## References

* [M. Bravetti, M. Carbone and G. Zavattaro, *Undecidability of Asynchronous Session Subtyping*
  (queue-machine overview, p. 4, and §3.2, p. 12)
  (not read; unverified)][bravetti2017undecidability]
-/

@[expose] public section

namespace Cslib.QueueMachine

open CSLibExt.Computability MetaMathlibExt.BitstringEncoding

variable {Q Γ : Type*} [Finite Q] [Finite Γ]

open Classical in
/-- **Binary description of a queue machine with an input word.** Let $M$ be a queue machine with
finite sets $Q$ of states and $\Gamma$ of queue symbols, input alphabet $\Sigma \subseteq \Gamma$,
marker $\# \in \Gamma \setminus \Sigma$, start state $s$ and total transition table
$\delta : Q \times \Gamma \to Q \times \Gamma^*$, and let $x$ be a finite word over $\Sigma$.
Index the states by $0, \dots, m - 1$ through a bijection and the queue symbols by
$0, \dots, k - 1$ through a bijection. The description of $(M, x)$ for these indexings is the
binary encoding of the tuple with the following entries, in this order:

* $m$ and $k$;
* the list of $k$ bits in which the bit at index $j$ is $1$ exactly when the symbol of index $j$ is
  in $\Sigma$;
* the index of $\#$ and the index of $s$;
* the transition table, a list over the states of lists over the queue symbols, both in the order
  of the indices, in which the entry for $(q, a)$ with $\delta(q, a) = (r, v)$ is the pair of the
  index of $r$ and the list of the indices of the letters of $v$;
* the list of the indices of the letters of $x$.

A bit is written as itself, and a natural number in binary with the least significant bit first, $0$
being the empty word. The encodings of the entries of a list or a tuple are written one after the
other, each entry of a list and each entry of a tuple except the last as a self-delimiting block: a
$1$ before each bit, and a $0$ at the end. So the tuple can be read back from its encoding.

Source: the format is chosen here, for the queue machines of [M. Bravetti, M. Carbone and
G. Zavattaro, *Undecidability of Asynchronous Session Subtyping* (queue-machine overview, p. 4, and
§3.2, p. 12) (not read; unverified)][bravetti2017undecidability]. -/
noncomputable def description (M : QueueMachine Q Γ) {m k : ℕ} (e : Q ≃ Fin m) (f : Γ ≃ Fin k)
    (x : List M.input) : List Bool :=
  bitEncode (m, k, List.ofFn fun j => decide (f.symm j ∈ M.input), (f M.marker).val,
    (e M.control.start).val,
    List.ofFn fun i => List.ofFn fun j =>
      ((e (M.control.step (e.symm i) (f.symm j)).1).val,
        (M.control.step (e.symm i) (f.symm j)).2.map fun a => (f a).val),
    x.map fun a => (f a).val)

/-- **The description determines acceptance.** Let $M$ and $M'$ be queue machines with finite sets
of states and of queue symbols, let the states and the queue symbols of each be indexed, and let
$x$ and $x'$ be finite words over the input alphabets of $M$ and $M'$. If the binary descriptions of
$(M, x)$ and $(M', x')$ for these indexings are the same word, then the run of $M$ on $x$ reaches
the empty queue if and only if the run of $M'$ on $x'$ does. -/
theorem terminates_iff_of_description_eq {Q' Γ' : Type*} [Finite Q'] [Finite Γ']
    {M : QueueMachine Q Γ} {M' : QueueMachine Q' Γ'} {m k m' k' : ℕ} {e : Q ≃ Fin m}
    {f : Γ ≃ Fin k} {e' : Q' ≃ Fin m'} {f' : Γ' ≃ Fin k'} {x : List M.input}
    {x' : List M'.input} (h : M.description e f x = M'.description e' f' x') :
    M.Terminates x ↔ M'.Terminates x' := by
  have h := Option.some.inj ((bitDecode_bitEncode _).symm.trans
    ((congrArg bitDecode h).trans (bitDecode_bitEncode _)))
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, -, hmarker, hstart, htable, hword⟩ := h
  -- Renaming states and symbols through their indices turns the steps of `M` into those of `M'`.
  let tr : Q × List Γ → Q' × List Γ' := fun c =>
    (e'.symm (e c.1), c.2.map fun a => f'.symm (f a))
  have hmap {l : List Γ} {l' : List Γ'}
      (hl : l.map (fun a => (f a).val) = l'.map fun a => (f' a).val) :
      l.map (fun a => f'.symm (f a)) = l' :=
    List.map_injective_iff.2 (Fin.val_injective.comp f'.injective) (by
      simpa [Function.comp_def] using hl)
  have hstep (c : Q × List Γ) : M'.step (tr c) = (M.step c).map tr := by
    rcases c with ⟨q, _ | ⟨a, u⟩⟩
    · rfl
    · have hentry := congrFun (List.ofFn_injective
        (congrFun (List.ofFn_injective htable) (e q))) (f a)
      simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at hentry
      have hr : e'.symm (e (M.control.step q a).1) =
          (M'.control.step (e'.symm (e q)) (f'.symm (f a))).1 :=
        e'.symm_apply_eq.2 (Fin.ext hentry.1)
      simp [tr, step, hr, hmap hentry.2]
  have hinit : tr (M.control.start, x.map Subtype.val ++ [M.marker]) =
      (M'.control.start, x'.map Subtype.val ++ [M'.marker]) := by
    have hs : e'.symm (e M.control.start) = M'.control.start :=
      e'.symm_apply_eq.2 (Fin.ext hstart)
    have hm : f'.symm (f M.marker) = M'.marker := f'.symm_apply_eq.2 (Fin.ext hmarker)
    have hx := hmap (l := x.map Subtype.val) (l' := x'.map Subtype.val) (by
      simpa [Function.comp_def] using hword)
    simp only [tr, List.map_append, hs, hx, List.map_cons, List.map_nil, hm]
  rw [terminates_iff_eval_dom, terminates_iff_eval_dom, ← hinit]
  refine (StateTransition.tr_eval_dom (tr := fun c c' => tr c = c')
    (StateTransition.fun_respects.2 fun c => ?_) rfl).symm
  cases hc : M.step c with
  | none => exact (hstep c).trans (by rw [hc]; rfl)
  | some d => exact .single ((hstep c).trans (by rw [hc]; rfl))

open OneTapeMachine (run Halted) in
/-- **Deciding queue-machine acceptance.** A queue machine $M$ with marker $\#$ accepts a finite
word $x$ over its input alphabet if, started in its start state with the queue $x\#$, it reaches
the empty queue in some state after finitely many steps. A deterministic Turing machine $T$ decides
queue-machine acceptance if, for every queue machine $M$ with finite sets of states and of queue
symbols, every indexing of its states by $0, \dots, m - 1$ and of its queue symbols by
$0, \dots, k - 1$ and every finite word $x$ over its input alphabet, $T$ halts on the binary
description of $(M, x)$ for these indexings, in its accepting state if $M$ accepts $x$ and in its
rejecting state if not. Nothing is required of $T$ on binary words that are not such a description.

The machine $T$ has one tape, with cells indexed by the integers. Its finite tape alphabet contains
the input symbols $0$ and $1$ and a blank different from both, and its finite set of states contains
an initial, an accepting and a rejecting state, which are distinct. It starts in the initial state
with its head on cell $0$, the input on the cells $0, 1, 2, \dots$ and every other cell blank. In a
state other than the accepting and the rejecting one, its table gives, for the state and the scanned
symbol, a symbol to write on the scanned cell, a next state, and a move of the head by one cell to
the left or to the right or not at all. It halts when it is in the accepting or the rejecting state.

Source: the decision convention is fixed here, for the acceptance of queue machines of
[M. Bravetti, M. Carbone and G. Zavattaro, *Undecidability of Asynchronous Session Subtyping*
(queue-machine overview, p. 4, and §3.2, p. 12) (not read;
unverified)][bravetti2017undecidability]. -/
def DecidesAcceptance (T : OneTapeMachine.Machine) : Prop :=
  ∀ {Q Γ : Type} [Finite Q] [Finite Γ] (M : QueueMachine Q Γ) {m k : ℕ} (e : Q ≃ Fin m)
    (f : Γ ≃ Fin k) (x : List M.input), ∃ t, Halted (run T (M.description e f x) t) ∧
      ((run T (M.description e f x) t).state = 1 ↔ M.Terminates x)

end Cslib.QueueMachine
