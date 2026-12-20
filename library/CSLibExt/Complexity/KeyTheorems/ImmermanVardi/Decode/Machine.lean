/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Decode.Spec
public import MathlibExt.Computability.TuringMachine.BitOps

/-!
# Immerman-Vardi: a multi-stack machine for the unary layout

A `TM2` component, for the reduction host `Cslib.Complexity.Host.isPolyTime_reduction`, that
computes `layoutOf`. The input lies on the stack `X`, top first; the answer is built on `O`.

* Parse the number block (`blk`, `blkB`): its bits go to `R`, so that the most significant bit
  ends on top. A cut-off block jumps to `done` with `O` empty.
* Parse the edge table (`tab`, `tabB`, `tabC`): triples `(true, b, false)`; the bits go to `T`
  (last on top) and one unit per triple to the counter `Mc`.
* Evaluate the block (`hInit`, then the loop `hCap`, `hLoop`, `dA`, `dB`, `dC`, `hInc`) as a
  unary counter on `V`, most significant bit first, doubling and adding each bit. Before each
  bit the value is compared with the table length `m` (`hCap`); a value above `m` jumps to
  `done`, since then `n > m` and `n * n ≠ m`. So the counter never exceeds `2 m + 1`.
* Square the value (`cp1`, `cp2`, `mHead`, `mBody`, `mL2`, `mRest`) onto `P` and compare it
  with `m` (`fCmp`).
* Emit (`eT`, `eF`, `eN`): move `T` onto `O`, push a zero and then `n` ones.

This file has the machine, the stack contents `Stk` and the two parsing phases (`blk_run`,
`tab_run`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.LayoutDecoder

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding

/-! ### The machine -/

/-- **Stacks of the layout decoder.** The multi-stack machine that computes the unary layout has
eleven stacks: the input $X$, the output $O$, the stack $R$ of the bits of the number block, the
stack $T$ of the bits of the edge table, the counter $M_c$ of the length $m$ of the table, the
counter $V$ of the value of the block, two scratch stacks $W_1$ and $W_2$, a copy $N_2$ of the
value, the loop index $A_d$ of the squaring, and the counter $P$ of the square. -/
inductive K | X | O | R | T | Mc | V | W1 | W2 | N2 | Ad | P
  deriving DecidableEq

/-- The eleven stacks, listed. -/
instance K.instFintypeEnum : Fintype K where
  elems := ⟨↑[K.X, .O, .R, .T, .Mc, .V, .W1, .W2, .N2, .Ad, .P], by decide⟩
  complete := fun x => by cases x <;> decide

/-- **Stack alphabets of the layout decoder.** Every stack of the layout decoder holds
booleans: bits on the input, output, block and table stacks, and the unit $\mathrm{true}$ on the
counters. -/
@[reducible] def Γ : K → Type := fun _ => Bool

/-- Every stack alphabet is finite. -/
instance instFintypeΓ (k : K) : Fintype (Γ k) := inferInstanceAs (Fintype Bool)

/-- **Labels of the layout decoder.** The labels of the multi-stack machine computing the unary
layout: $\mathsf{blk}$, $\mathsf{blkB}$ (parse the number block); $\mathsf{tab}$,
$\mathsf{tabB}$, $\mathsf{tabC}$ (parse the edge table); $\mathsf{hInit}$ (the leading bit of
the block); $\mathsf{hCap}$, $\mathsf{hR}(o)$, $\mathsf{hRB}(o)$ (compare the value with the
table length, for each ordering $o$); $\mathsf{hLoop}$ (read the next bit); $\mathsf{dA}(b)$,
$\mathsf{dB}(b)$, $\mathsf{dC}(b)$ (double the value, remembering the bit $b$) and
$\mathsf{hInc}$ (add one); $\mathsf{cp1}$, $\mathsf{cp2}$ (copy the value); $\mathsf{mHead}$,
$\mathsf{mBody}$, $\mathsf{mL2}$, $\mathsf{mRest}$ (square it); $\mathsf{fCmp}$,
$\mathsf{fR}(o)$, $\mathsf{fRB}(o)$ (compare the square with the table length);
$\mathsf{eT}$, $\mathsf{eF}$, $\mathsf{eN}$ (emit the layout); and $\mathsf{done}$ (halt). -/
inductive Lab
  | blk | blkB | tab | tabB | tabC | hInit | hCap | hR (o : Ordering) | hRB (o : Ordering)
  | hLoop | dA (b : Bool) | dB (b : Bool) | dC (b : Bool) | hInc | cp1 | cp2 | mHead | mBody
  | mL2 | mRest | fCmp | fR (o : Ordering) | fRB (o : Ordering) | eT | eF | eN | done
  deriving DecidableEq

/-- The labels, listed. -/
instance Lab.instFintypeEnum : Fintype Lab where
  elems := ⟨↑[Lab.blk, .blkB, .tab, .tabB, .tabC, .hInit, .hCap, .hR .lt, .hR .eq, .hR .gt,
    .hRB .lt, .hRB .eq, .hRB .gt, .hLoop, .dA false, .dA true, .dB false, .dB true, .dC false,
    .dC true, .hInc, .cp1, .cp2, .mHead, .mBody, .mL2, .mRest, .fCmp, .fR .lt, .fR .eq, .fR .gt,
    .fRB .lt, .fRB .eq, .fRB .gt, .eT, .eF, .eN, .done], by decide⟩
  complete := fun x => by
    cases x with
    | hR o => cases o <;> decide
    | hRB o => cases o <;> decide
    | dA b => cases b <;> decide
    | dB b => cases b <;> decide
    | dC b => cases b <;> decide
    | fR o => cases o <;> decide
    | fRB o => cases o <;> decide
    | _ => decide

/-- **Reading one bit off the input.** For a statement $q$ and a label $\ell$, the statement
that goes to $\ell$ if the input stack $X$ is empty, and otherwise pops the top bit of $X$ into
the internal state and continues with $q$. -/
def readX (ifEmpty : Lab) (q : TM2.Stmt Γ Lab Bool) : TM2.Stmt Γ Lab Bool :=
  .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => ifEmpty) <|
    .pop .X (fun _ o => o.getD false) q

/-- **The layout decoder.** The multi-stack machine program, with Boolean internal state, that
computes the unary layout of its input. At $\mathsf{blk}$ it reads a bit off $X$: a zero ends
the number block (go to $\mathsf{tab}$) and a one is followed, at $\mathsf{blkB}$, by a payload
bit, pushed on $R$. At $\mathsf{tab}$ it stops (go to $\mathsf{hInit}$) when $X$ is empty and
otherwise reads a triple: a one, a payload bit pushed on $T$ (at $\mathsf{tabB}$), and a zero
(at $\mathsf{tabC}$), counting the triple on $M_c$. At $\mathsf{hInit}$, with $R$ empty, it goes
to $\mathsf{cp1}$; otherwise it pops the top bit $c$ of $R$ and sets $V$ to $1$ if $c$ is true
and to $2$ if it is false. At $\mathsf{hCap}$ it compares $V$ with $M_c$, keeping both, and
goes to $\mathsf{done}$ when $V$ is larger and to $\mathsf{hLoop}$ otherwise. At
$\mathsf{hLoop}$, with $R$ empty, it goes to $\mathsf{cp1}$; otherwise it pops a bit $b$ of $R$,
doubles $V$ through $W_1$ and $W_2$, adds $b$ and goes back to $\mathsf{hCap}$. From
$\mathsf{cp1}$ it copies $V$ onto $N_2$, adds $V \cdot N_2$ onto $P$ (with loop index $A_d$),
and compares $P$ with $M_c$: when they differ it goes to $\mathsf{done}$, and when they agree it
moves $T$ onto $O$, pushes a zero on $O$, moves $V$ onto $O$ as ones, and goes to
$\mathsf{done}$, where it halts. Any malformed input leads to $\mathsf{done}$ with $O$
empty. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .blk => readX .done <| .branch id (.goto fun _ => .blkB) (.goto fun _ => .tab)
  | .blkB => readX .done <| .push .R id <| .goto fun _ => .blk
  | .tab => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .hInit) <|
      .pop .X (fun _ o => o.getD false) <| .branch id (.goto fun _ => .tabB) (.goto fun _ => .done)
  | .tabB => readX .done <| .push .T id <| .goto fun _ => .tabC
  | .tabC => readX .done <| .branch id (.goto fun _ => .done) <|
      .push .Mc (fun _ => true) <| .goto fun _ => .tab
  | .hInit => .peek .R (fun _ o => o.isNone) <| .branch id (.goto fun _ => .cp1) <|
      .pop .R (fun _ o => o.getD false) <| .push .V (fun _ => true) <|
        .branch id (.goto fun _ => .hCap) (.push .V (fun _ => true) <| .goto fun _ => .hCap)
  | .hCap => cmpStep .V .Mc .W1 .W2 true true .hCap (.hR .lt) (.hR .eq) (.hR .gt)
  | .hR o => xfer .W1 [⟨.V, true⟩] (.hR o) (.hRB o)
  | .hRB o => xfer .W2 [⟨.Mc, true⟩] (.hRB o) (if o = .gt then .done else .hLoop)
  | .hLoop => .peek .R (fun _ o => o.isNone) <| .branch id (.goto fun _ => .cp1) <|
      .pop .R (fun _ o => o.getD false) <| .goto fun b => .dA b
  | .dA b => xfer .V [⟨.W1, true⟩, ⟨.W2, true⟩] (.dA b) (.dB b)
  | .dB b => xfer .W1 [⟨.V, true⟩] (.dB b) (.dC b)
  | .dC b => xfer .W2 [⟨.V, true⟩] (.dC b) (if b then .hInc else .hCap)
  | .hInc => incr .V true .hCap
  | .cp1 => xfer .V [⟨.N2, true⟩, ⟨.W1, true⟩] .cp1 .cp2
  | .cp2 => xfer .W1 [⟨.V, true⟩] .cp2 .mHead
  | .mHead => forHead .V .Ad true .mBody .mRest
  | .mBody => xfer .N2 [⟨.P, true⟩, ⟨.W1, true⟩] .mBody .mL2
  | .mL2 => xfer .W1 [⟨.N2, true⟩] .mL2 .mHead
  | .mRest => xfer .Ad [⟨.V, true⟩] .mRest .fCmp
  | .fCmp => cmpStep .P .Mc .W1 .W2 true true .fCmp (.fR .lt) (.fR .eq) (.fR .gt)
  | .fR o => xfer .W1 [⟨.P, true⟩] (.fR o) (.fRB o)
  | .fRB o => xfer .W2 [⟨.Mc, true⟩] (.fRB o) (if o = .eq then .eT else .done)
  | .eT => moveB .T .O some id .eT .eF
  | .eF => .push .O (fun _ => false) <| .goto fun _ => .eN
  | .eN => xfer .V [⟨.O, true⟩] .eN .done
  | .done => .halt

/-! ### Stack contents -/

/-- **Stack contents of the layout decoder.** The contents of the eleven stacks of the layout
decoder, one list of booleans per stack, each read from the top down. -/
@[ext] structure Stk where
  /-- The input. -/
  x : List Bool
  /-- The output. -/
  o : List Bool
  /-- The bits of the number block. -/
  r : List Bool
  /-- The bits of the edge table. -/
  t : List Bool
  /-- The counter of the table length. -/
  mc : List Bool
  /-- The counter of the value. -/
  v : List Bool
  /-- The first scratch stack. -/
  w1 : List Bool
  /-- The second scratch stack. -/
  w2 : List Bool
  /-- The copy of the value. -/
  n2 : List Bool
  /-- The loop index of the squaring. -/
  ad : List Bool
  /-- The counter of the square. -/
  p : List Bool

/-- **Stacks as a function.** The assignment that sends each stack $k$ of the layout decoder to
the contents of $k$ recorded in the given stack contents. -/
def Stk.get (s : Stk) : ∀ k : K, List (Γ k)
  | .X => s.x | .O => s.o | .R => s.r | .T => s.t | .Mc => s.mc | .V => s.v | .W1 => s.w1
  | .W2 => s.w2 | .N2 => s.n2 | .Ad => s.ad | .P => s.p

/-- **Replacing the contents of one stack.** For stack contents $s$, a stack $k$ and a list $l$,
the stack contents that agree with $s$ except that stack $k$ holds $l$. -/
def Stk.set (s : Stk) : K → List Bool → Stk
  | .X, l => { s with x := l } | .O, l => { s with o := l } | .R, l => { s with r := l }
  | .T, l => { s with t := l } | .Mc, l => { s with mc := l } | .V, l => { s with v := l }
  | .W1, l => { s with w1 := l } | .W2, l => { s with w2 := l } | .N2, l => { s with n2 := l }
  | .Ad, l => { s with ad := l } | .P, l => { s with p := l }

theorem Stk.update_get (s : Stk) (k : K) (l : List Bool) :
    update s.get k l = (s.set k l).get := by
  funext j
  cases k <;> cases j <;> rfl

theorem addU_one {k : K} (u : Γ k) (n : ℕ) (S : ∀ k, List (Γ k)) :
    addU [⟨k, u⟩] n S = update S k (cnt u n ++ S k) := by
  funext j
  by_cases h : j = k
  · subst h; rw [addU_single_self, update_self]
  · rw [addU_single_ne _ _ _ h, update_of_ne h]

theorem addU_two {j k : K} (h : j ≠ k) (u : Γ j) (w : Γ k) (n : ℕ) (S : ∀ k, List (Γ k)) :
    addU [⟨j, u⟩, ⟨k, w⟩] n S = update (update S j (cnt u n ++ S j)) k (cnt w n ++ S k) := by
  funext i
  by_cases hk : i = k
  · subst hk; rw [addU_pair_snd _ _ _ _ (Ne.symm h), update_self]
  · rw [update_of_ne hk]
    by_cases hj : i = j
    · subst hj; rw [addU_pair_fst, update_self]
    · rw [addU_pair_ne _ _ _ _ hj hk, update_of_ne hj]

/-! ### Parsing the number block -/

theorem blk_run : ∀ (x : List Bool) (v : Bool) (s : Stk), s.x = x →
    ∃ v' S, RunLe prog (x.length + 1) ⟨some .blk, v, s.get⟩
      ⟨some (if (undelimit x).isSome then .tab else .done), v', S⟩ ∧ S .O = s.o ∧
      ∀ b rest, undelimit x = some (b, rest) →
        S = { s with x := rest, r := b.reverse ++ s.r }.get
  | [], v, s, hx => ⟨true, s.get,
      (Run.single (by simp [prog, readX, TM2.stepAux, Stk.get, hx, undelimit])).le (by simp),
      rfl, fun _ _ h => by simp [undelimit] at h⟩
  | false :: r, v, s, hx => ⟨false, { s with x := r }.get,
      (Run.single (by simp [prog, readX, TM2.stepAux, Stk.get, Stk.update_get, Stk.set, hx,
        undelimit])).le (by simp), rfl, fun b rest h => by
          simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp⟩
  | [true], v, s, hx => by
      have r₁ : Run prog 1 ⟨some .blk, v, s.get⟩ ⟨some .blkB, true, { s with x := [] }.get⟩ :=
        Run.single (by simp [prog, readX, TM2.stepAux, Stk.get, Stk.update_get, Stk.set, hx])
      have r₂ : Run prog 1 ⟨some .blkB, true, { s with x := [] }.get⟩
          ⟨some .done, true, { s with x := [] }.get⟩ :=
        Run.single (by simp [prog, readX, TM2.stepAux, Stk.get])
      exact ⟨true, _, (r₁.trans r₂).le (by simp), rfl, fun _ _ h => by simp [undelimit] at h⟩
  | true :: b :: input, v, s, hx => by
      have r₁ : Run prog 1 ⟨some .blk, v, s.get⟩
          ⟨some .blkB, true, { s with x := b :: input }.get⟩ :=
        Run.single (by simp [prog, readX, TM2.stepAux, Stk.get, Stk.update_get, Stk.set, hx])
      have r₂ : Run prog 1 ⟨some .blkB, true, { s with x := b :: input }.get⟩
          ⟨some .blk, b, { s with x := input, r := b :: s.r }.get⟩ :=
        Run.single (by simp [prog, readX, TM2.stepAux, Stk.get, Stk.update_get, Stk.set])
      obtain ⟨v', S, r₃, hO, hS⟩ := blk_run input b { s with x := input, r := b :: s.r } rfl
      have hsome : (undelimit (true :: b :: input)).isSome = (undelimit input).isSome := by
        simp [undelimit]
      refine ⟨v', S, ?_, hO, fun bb rest h => ?_⟩
      · rw [hsome]
        refine ((r₁.trans r₂).le le_rfl).trans r₃ |>.mono ?_
        simp only [List.length_cons]
        omega
      · simp only [undelimit, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
        obtain ⟨b', r', h', rfl, rfl⟩ := h
        rw [hS b' r' h']
        simp

/-! ### Parsing the edge table -/

theorem tab_run : ∀ (r : List Bool) (v : Bool) (s : Stk), s.x = r →
    ∃ v' S, RunLe prog (r.length + 1) ⟨some .tab, v, s.get⟩
      ⟨some (if (parseTab r).isSome then .hInit else .done), v', S⟩ ∧ S .O = s.o ∧
      ∀ t, parseTab r = some t →
        S = { s with x := [], t := t.reverse ++ s.t, mc := cnt true t.length ++ s.mc }.get
  | [], v, s, hx => ⟨true, s.get,
      (Run.single (by simp [prog, TM2.stepAux, Stk.get, hx, parseTab])).le (by simp), rfl,
      fun t h => by
        simp only [parseTab, Option.some.injEq] at h
        subst h
        congr 1
        exact Stk.ext hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  | false :: r, v, s, hx => ⟨false, { s with x := r }.get,
      (Run.single (by simp [prog, TM2.stepAux, Stk.get, Stk.update_get, Stk.set, hx,
        parseTab])).le (by simp), rfl, fun _ h => by simp [parseTab] at h⟩
  | [true], v, s, hx => by
      have r₁ : Run prog 1 ⟨some .tab, v, s.get⟩ ⟨some .tabB, true, { s with x := [] }.get⟩ :=
        Run.single (by simp [prog, TM2.stepAux, Stk.get, Stk.update_get, Stk.set, hx])
      have r₂ : Run prog 1 ⟨some .tabB, true, { s with x := [] }.get⟩
          ⟨some .done, true, { s with x := [] }.get⟩ :=
        Run.single (by simp [prog, readX, TM2.stepAux, Stk.get])
      exact ⟨true, _, (r₁.trans r₂).le (by simp), rfl, fun _ h => by simp [parseTab] at h⟩
  | [true, b], v, s, hx => by
      have r₁ : Run prog 1 ⟨some .tab, v, s.get⟩ ⟨some .tabB, true, { s with x := [b] }.get⟩ :=
        Run.single (by simp [prog, TM2.stepAux, Stk.get, Stk.update_get, Stk.set, hx])
      have r₂ : Run prog 1 ⟨some .tabB, true, { s with x := [b] }.get⟩
          ⟨some .tabC, b, { s with x := [], t := b :: s.t }.get⟩ :=
        Run.single (by simp [prog, readX, TM2.stepAux, Stk.get, Stk.update_get, Stk.set])
      have r₃ : Run prog 1 ⟨some .tabC, b, { s with x := [], t := b :: s.t }.get⟩
          ⟨some .done, true, { s with x := [], t := b :: s.t }.get⟩ :=
        Run.single (by simp [prog, readX, TM2.stepAux, Stk.get])
      exact ⟨true, _, ((r₁.trans r₂).trans r₃).le (by simp), rfl,
        fun _ h => by simp [parseTab] at h⟩
  | true :: b :: true :: r, v, s, hx => by
      have r₁ : Run prog 1 ⟨some .tab, v, s.get⟩
          ⟨some .tabB, true, { s with x := b :: true :: r }.get⟩ :=
        Run.single (by simp [prog, TM2.stepAux, Stk.get, Stk.update_get, Stk.set, hx])
      have r₂ : Run prog 1 ⟨some .tabB, true, { s with x := b :: true :: r }.get⟩
          ⟨some .tabC, b, { s with x := true :: r, t := b :: s.t }.get⟩ :=
        Run.single (by simp [prog, readX, TM2.stepAux, Stk.get, Stk.update_get, Stk.set])
      have r₃ : Run prog 1 ⟨some .tabC, b, { s with x := true :: r, t := b :: s.t }.get⟩
          ⟨some .done, true, { s with x := r, t := b :: s.t }.get⟩ :=
        Run.single (by simp [prog, readX, TM2.stepAux, Stk.get, Stk.update_get, Stk.set])
      exact ⟨true, _, ((r₁.trans r₂).trans r₃).le (by simp), rfl,
        fun _ h => by simp [parseTab] at h⟩
  | true :: b :: false :: r, v, s, hx => by
      have r₁ : Run prog 1 ⟨some .tab, v, s.get⟩
          ⟨some .tabB, true, { s with x := b :: false :: r }.get⟩ :=
        Run.single (by simp [prog, TM2.stepAux, Stk.get, Stk.update_get, Stk.set, hx])
      have r₂ : Run prog 1 ⟨some .tabB, true, { s with x := b :: false :: r }.get⟩
          ⟨some .tabC, b, { s with x := false :: r, t := b :: s.t }.get⟩ :=
        Run.single (by simp [prog, readX, TM2.stepAux, Stk.get, Stk.update_get, Stk.set])
      have r₃ : Run prog 1 ⟨some .tabC, b, { s with x := false :: r, t := b :: s.t }.get⟩
          ⟨some .tab, false, { s with x := r, t := b :: s.t, mc := true :: s.mc }.get⟩ :=
        Run.single (by simp [prog, readX, TM2.stepAux, Stk.get, Stk.update_get, Stk.set])
      obtain ⟨v', S, r₄, hO, hS⟩ :=
        tab_run r false { s with x := r, t := b :: s.t, mc := true :: s.mc } rfl
      have hsome : (parseTab (true :: b :: false :: r)).isSome = (parseTab r).isSome := by
        simp [parseTab]
      refine ⟨v', S, ?_, hO, fun t h => ?_⟩
      · rw [hsome]
        refine (((r₁.trans r₂).trans r₃).le le_rfl).trans r₄ |>.mono ?_
        simp only [List.length_cons]
        omega
      · simp only [parseTab, Option.map_eq_some_iff] at h
        obtain ⟨t', h', rfl⟩ := h
        rw [hS t' h']
        simp [cnt, List.replicate_succ']

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.LayoutDecoder
