/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.RegProg
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.PairEncodingConverter
public import CSLibExt.Computability.Complexity.PSPACEL.Internal.UniversalSim.Machine
public import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost
import Mathlib.Tactic.Ring

/-!
# A library of register-program routines

Routines over registers holding bitstrings, each with its exact effect under the bounded
semantics `Exec`: moving and copying registers, self-delimiting blocks (`delimit`-style) on a
register used as a stack of records, unary and fixed-width binary arithmetic. Every routine
leaves its scratch registers empty, and every intermediate state of a routine is bounded by its
initial and final states, except for the partial values of Horner's rule (`hornerC`), which can
exceed both: for the coefficients `11, 0` at `0` the accumulator starts at `0`, reaches `11` and
ends at `0`. So a routine runs within a bound `B` as soon as its initial and final states, and the
partial values of `hornerC`, fit in `B` (`Bd`) and the depth leaves room for its nesting.
-/

@[expose] public section

namespace Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

open Function MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.DenseSAT.Converter (encSnd)

variable {R J P : Type} [DecidableEq R]

-- **Bounded registers.** `Bd B s` says that every register of $s$ has length at most $B$.
def Bd (B : ℕ) (s : Regs R) : Prop := ∀ r, (s r).length ≤ B

/-- **Sequencing.** `c ;; d` is `Cmd.seq c d`. -/
scoped infixr:30 " ;; " => Cmd.seq

-- Closes an equation between register states built by `update`.
scoped macro "regs_eq" : tactic =>
  `(tactic| (funext r; simp only [Function.update_apply]; split_ifs <;> simp_all))

variable {body : P → Cmd R J P} {Ret : J → List Bool → List Bool → Prop} {B : ℕ}

-- **Bounds after an update.** If every register of $s$ has length at most $B$ and $|l| \le B$, then
-- every register of $s[r \mapsto l]$ has length at most $B$.
theorem Bd.update {s : Regs R} (h : Bd B s) (r : R) {l : List Bool} (hl : l.length ≤ B) :
    Bd B (update s r l) := fun r' => by
  by_cases h' : r' = r
  · subst h'; simpa using hl
  · rw [update_of_ne h']; exact h r'

omit [DecidableEq R] in
-- **Bounds are monotone.** If every register of $s$ has length at most $L$ and $L \le B$, then
-- every register of $s$ has length at most $B$.
theorem Bd.mono {L : ℕ} {s : Regs R} (h : Bd L s) (hL : L ≤ B) : Bd B s :=
  fun r => le_trans (h r) hL

-- **Rewriting the final state.** If `Exec body Ret B n c s s'` and $s' = t$, then `Exec body Ret B
-- n c s t`.
theorem Exec.cast {n : ℕ} {c : Cmd R J P} {s s' t : Regs R} (h : Exec body Ret B n c s s')
    (e : s' = t) : Exec body Ret B n c s t := e ▸ h

-- **Effect of `skip`.** If $n \le B$ and every register of $s$ has length at most $B$, then `skip`
-- runs from $s$ to $s$ at depth $n$.
theorem exec_skip {n : ℕ} {s : Regs R} (hn : n ≤ B) (hs : Bd B s) :
    Exec body Ret B n .skip s s := .skip ⟨hn, hs⟩

-- **Effect of `push`.** If $n \le B$ and every register of $s[r \mapsto b :: s(r)]$ has length at
-- most $B$, then `push r b` runs from $s$ to $s[r \mapsto b :: s(r)]$ at depth $n$.
theorem exec_push {n : ℕ} {s : Regs R} (r : R) (b : Bool) (hn : n ≤ B)
    (hs : Bd B (update s r (b :: s r))) :
    Exec body Ret B n (.push r b) s (update s r (b :: s r)) := .push ⟨hn, hs⟩

-- **Effect of `pop`.** If $n \le B$ and every register of $s$ has length at most $B$, then `pop r`
-- runs from $s$ to $s[r \mapsto \mathrm{tail}(s(r))]$ at depth $n$.
theorem exec_pop {n : ℕ} {s : Regs R} (r : R) (hn : n ≤ B) (hs : Bd B s) :
    Exec body Ret B n (.pop r) s (update s r (s r).tail) := .pop ⟨hn, hs⟩

private theorem update_comm' {s : Regs R} {a b : R} (h : a ≠ b) (x y : List Bool) :
    update (update s a x) b y = update (update s b y) a x := update_comm h x y s

/-! ### Pushing constants and popped bits -/

-- **Pushing a list of bits.** For a list $ps$ of pairs of a register and an optional bit and a bit
-- $c$, `pushes ps c` pushes, in order, for each pair $(t, o)$ the bit $o$ (or $c$ if $o$ is `none`)
-- onto $t$.
def pushes : List (R × Option Bool) → Bool → Cmd R J P
  | [], _ => .skip
  | (t, ob) :: ps, c => .push t (ob.getD c) ;; pushes ps c

/-- **Effect of `pushes`.** `pushRes [] c s = s` and
`pushRes ((t, o) :: ps) c s = pushRes ps c (update s t (o.getD c :: s t))`. -/
private def pushRes : List (R × Option Bool) → Bool → Regs R → Regs R
  | [], _, s => s
  | (t, ob) :: ps, c, s => pushRes ps c (update s t (ob.getD c :: s t))

/-- **Bits pushed onto one register.** The bits that `pushes ps c` pushes onto $t$, in order:
the list of $o.\mathrm{getD}\ c$ over the pairs $(t, o)$ of $ps$. -/
private def pushedOn (ps : List (R × Option Bool)) (t : R) (c : Bool) : List Bool :=
  (ps.filter fun p => p.1 = t).map fun p => p.2.getD c

private theorem pushRes_apply (c : Bool) :
    ∀ (ps : List (R × Option Bool)) (s : Regs R) (t : R),
      pushRes ps c s t = (pushedOn ps t c).reverse ++ s t
  | [], s, t => by simp [pushRes, pushedOn]
  | (t', ob) :: ps, s, t => by
    rw [pushRes, pushRes_apply c ps]
    by_cases h : t' = t
    · subst h; simp [pushedOn]
    · simp [pushedOn, h, update_of_ne (Ne.symm h)]

private theorem pushedOn_nil {ps : List (R × Option Bool)} {t : R} (h : ∀ p ∈ ps, p.1 ≠ t)
    (c : Bool) :
    pushedOn ps t c = [] := by
  simp only [pushedOn, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  exact h

private theorem pushedOn_nil' (t : R) : pushedOn ([] : List (R × Option Bool)) t = fun _ =>
    [] := rfl

private theorem pushedOn_cons_self (t : R) (ob : Option Bool) (ps : List (R × Option Bool)) :
    pushedOn ((t, ob) :: ps) t = fun c => ob.getD c :: pushedOn ps t c := by
  funext c; simp [pushedOn]

private theorem pushedOn_cons_ne {t t' : R} (h : t' ≠ t) (ob : Option Bool) (ps : List
    (R × Option Bool)) :
    pushedOn ((t', ob) :: ps) t = pushedOn ps t := by
  funext c; simp [pushedOn, h]

private theorem flatMap_nil_fun (l : List Bool) : l.flatMap (fun _ => ([] : List Bool)) = [] := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ih]

private theorem le_pushRes (c : Bool) (ps : List (R × Option Bool)) (s : Regs R) (t : R) :
    (s t).length ≤ (pushRes ps c s t).length := by
  rw [pushRes_apply]; simp

private theorem exec_pushes (c : Bool) {n : ℕ} (hn : n + 1 ≤ B) :
    ∀ (ps : List (R × Option Bool)) (s : Regs R), Bd B (pushRes ps c s) →
      Exec body Ret B n (pushes ps c) s (pushRes ps c s)
  | [], s, h => exec_skip (by omega) h
  | (t, ob) :: ps, s, h => by
    have h1 : Bd B (update s t (ob.getD c :: s t)) := fun r =>
      Nat.le_trans (le_pushRes c ps (update s t (ob.getD c :: s t)) r) (h r)
    exact .seq (exec_push t _ hn h1) (exec_pushes c hn ps _ h)

-- **Popping a bit and pushing.** `popPush a ps` pops the top bit $c$ of $a$, if any, and then runs
-- `pushes ps c`.
def popPush (a : R) (ps : List (R × Option Bool)) : Cmd R J P :=
  .ifh a .skip (.pop a ;; pushes ps false) (.pop a ;; pushes ps true)

private theorem exec_popPush {n : ℕ} {s : Regs R} {a : R} (ps : List (R × Option Bool)) {c : Bool}
    {l : List Bool} (ha : s a = c :: l) (hn : n + 2 ≤ B) (hs : Bd B s)
    (hs' : Bd B (pushRes ps c (update s a l))) :
    Exec body Ret B n (popPush a ps) s (pushRes ps c (update s a l)) := by
  have h1 : Exec body Ret B (n + 1) (.pop a) s (update s a l) := by
    have := exec_pop (body := body) (Ret := Ret) a (show n + 1 ≤ B by omega) hs
    rwa [ha] at this
  have h2 := exec_pushes (body := body) (Ret := Ret) c (n := n) (by omega) ps _ hs'
  refine .ifh ?_
  rw [ha]
  cases c
  · exact .seq h1 h2
  · exact .seq h1 h2

/-! ### Loops -/

/-- **Result of a pop-and-push loop.** `ppl a ps l s` is the state after `whl a true true
(popPush a ps)` has consumed the bits $l$ of $a$: $a$ is empty and every other register $t$ is
$\mathrm{rev}(\mathrm{flatMap}(\mathrm{pushedOn}\ ps\ t)\ l) \mathbin{+\!\!+} s(t)$. -/
private def ppl (a : R) (ps : List (R × Option Bool)) (l : List Bool) (s : Regs R) : Regs R :=
  fun t => if t = a then [] else (l.flatMap (pushedOn ps t)).reverse ++ s t

private theorem exec_ppLoop {a : R} {ps : List (R × Option Bool)} (ha : ∀ p ∈ ps, p.1 ≠ a) {n : ℕ}
    (hn : n + 3 ≤ B) :
    ∀ (l : List Bool) (s : Regs R), s a = l → Bd B s → Bd B (ppl a ps l s) →
      Exec body Ret B n (.whl a true true (popPush a ps)) s (ppl a ps l s) := by
  intro l
  induction l with
  | nil =>
    intro s hs hb _
    refine (Exec.whlF (by rw [hs]; rfl) ⟨by omega, hb⟩).cast ?_
    funext t
    by_cases h : t = a
    · subst h; simp [ppl, hs]
    · simp [ppl, h]
  | cons c l ih =>
    intro s hs hb hb'
    set s₁ := pushRes ps c (update s a l) with hs₁
    have hs₁a : s₁ a = l := by
      rw [hs₁, pushRes_apply, pushedOn_nil ha]; simp
    have e : ppl a ps l s₁ = ppl a ps (c :: l) s := by
      funext t
      by_cases h : t = a
      · simp [ppl, h]
      · simp [ppl, h, hs₁, pushRes_apply]
    have hb₁ : Bd B s₁ := by
      intro t
      by_cases h : t = a
      · subst h
        rw [hs₁a]
        have := hb t
        rw [hs] at this
        simp at this
        omega
      · have := hb' t
        simp only [ppl, h, ite_false, List.length_append, List.length_reverse,
          List.flatMap_cons] at this
        rw [hs₁, pushRes_apply, update_of_ne h]
        simp only [List.length_append, List.length_reverse]
        omega
    have h1 := exec_popPush (body := body) (Ret := Ret) (n := n + 1) ps hs (by omega) hb hb₁
    have h2 := ih s₁ hs₁a hb₁ (by rw [e]; exact hb')
    rw [e] at h2
    exact .whlT (by rw [hs]; cases c <;> rfl) h1 h2

private theorem exec_whl_items {α : Type} {a : R} {onF onT : Bool} {c : Cmd R J P} {n : ℕ}
    (code : List α → List Bool) (hcond : ∀ es, loopOn onF onT (code es).head? = !es.isEmpty)
    (F : α → Regs R → Regs R) (Inv : Regs R → Prop)
    (hbody : ∀ e es s, s a = code (e :: es) → Inv s →
      Exec body Ret B (n + 1) c s (F e s) ∧ (F e s) a = code es ∧ Inv (F e s))
    (hend : ∀ s, s a = code [] → Inv s → Fits B n s) :
    ∀ es s, s a = code es → Inv s →
      Exec body Ret B n (.whl a onF onT c) s (es.foldl (fun s e => F e s) s)
  | [], s, hs, hi => .whlF (by rw [hs, hcond]; rfl) (hend s hs hi)
  | e :: es, s, hs, hi => by
    obtain ⟨h1, h2, h3⟩ := hbody e es s hs hi
    exact .whlT (by rw [hs, hcond]; rfl) h1 (exec_whl_items code hcond F Inv hbody hend es _ h2 h3)

/-! ### Moving and copying registers -/

private theorem flatMap_single (l : List Bool) : l.flatMap (fun c => [c]) = l := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ih]

-- **Moving a register.** `mv a b` moves the contents of $a$, reversed, onto $b$: $b \leftarrow
-- \mathrm{rev}(a) \mathbin{+\!\!+} b$ and $a \leftarrow []$.
def mv (a b : R) : Cmd R J P := .whl a true true (popPush a [(b, none)])

-- **Effect of `mv`.** If $a \ne b$, $n + 3 \le B$, and every register of $s$ and of the final state
-- has length at most $B$, then `mv a b` runs from $s$ to $s[a \mapsto [\,], b \mapsto
-- \mathrm{rev}(s(a)) ++ s(b)]$ at depth $n$.
theorem exec_mv {n : ℕ} {s : Regs R} {a b : R} (hab : a ≠ b) (hn : n + 3 ≤ B) (hs : Bd B s)
    (hs' : Bd B (update (update s a []) b ((s a).reverse ++ s b))) :
    Exec body Ret B n (mv a b) s (update (update s a []) b ((s a).reverse ++ s b)) := by
  have e : ppl a [(b, none)] (s a) s = update (update s a []) b ((s a).reverse ++ s b) := by
    funext t
    by_cases h : t = a
    · subst h; simp [ppl, update_of_ne hab]
    · by_cases h' : t = b
      · subst h'; simp [ppl, h, pushedOn_cons_self, pushedOn_nil']
      · simp [ppl, h, h', pushedOn_cons_ne (Ne.symm h'), pushedOn_nil', flatMap_nil_fun]
  rw [← e] at hs' ⊢
  exact exec_ppLoop (by simpa using Ne.symm hab) hn _ s rfl hs hs'

-- **Moving a register onto two.** `mv2 a b d` moves the contents of $a$, reversed, onto both $b$
-- and $d$: $b \leftarrow \mathrm{rev}(a) \mathbin{+\!\!+} b$, $d \leftarrow \mathrm{rev}(a)
-- \mathbin{+\!\!+} d$ and $a \leftarrow []$.
def mv2 (a b d : R) : Cmd R J P := .whl a true true (popPush a [(b, none), (d, none)])

private theorem exec_mv2 {n : ℕ} {s : Regs R} {a b d : R} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hn : n + 3 ≤ B) (hs : Bd B s)
    (hs' : Bd B (update (update (update s a []) b ((s a).reverse ++ s b)) d
      ((s a).reverse ++ s d))) :
    Exec body Ret B n (mv2 a b d) s
      (update (update (update s a []) b ((s a).reverse ++ s b)) d ((s a).reverse ++ s d)) := by
  have e : ppl a [(b, none), (d, none)] (s a) s =
      update (update (update s a []) b ((s a).reverse ++ s b)) d ((s a).reverse ++ s d) := by
    funext t
    by_cases h : t = a
    · subst h; simp [ppl, update_of_ne hab, update_of_ne had]
    · by_cases h' : t = b
      · subst h'
        simp [ppl, h, pushedOn_cons_self, pushedOn_cons_ne (Ne.symm hbd), pushedOn_nil', hbd]
      · by_cases h'' : t = d
        · subst h''
          simp [ppl, h, pushedOn_cons_self, pushedOn_cons_ne hbd, pushedOn_nil']
        · simp [ppl, h, h', h'', pushedOn_cons_ne (Ne.symm h'), pushedOn_cons_ne (Ne.symm h''),
            pushedOn_nil', flatMap_nil_fun]
  rw [← e] at hs' ⊢
  exact exec_ppLoop (by simp [Ne.symm hab, Ne.symm had]) hn _ s rfl hs hs'

-- **Clearing a register.** `clr a` pops $a$ until it is empty: $a \leftarrow []$.
def clr (a : R) : Cmd R J P := .whl a true true (popPush a [])

-- **Effect of `clr`.** If $n + 3 \le B$ and every register of $s$ has length at most $B$, then `clr
-- a` runs from $s$ to $s[a \mapsto [\,]]$ at depth $n$.
theorem exec_clr {n : ℕ} {s : Regs R} (a : R) (hn : n + 3 ≤ B) (hs : Bd B s) :
    Exec body Ret B n (clr a) s (update s a []) := by
  have e : ppl a [] (s a) s = update s a [] := by
    funext t
    by_cases h : t = a
    · subst h; simp [ppl]
    · simp [ppl, h, pushedOn_nil', flatMap_nil_fun]
  have hs' : Bd B (update s a []) := hs.update a (by simp)
  rw [← e] at hs' ⊢
  exact exec_ppLoop (by simp) hn _ s rfl hs hs'

-- **Copying a register.** `cp a b y` appends a copy of $a$ in front of $b$, with $y$ as an empty
-- scratch register: $b \leftarrow a \mathbin{+\!\!+} b$.
def cp (a b y : R) : Cmd R J P := mv a y ;; mv2 y a b

-- **Effect of `cp`.** If $a, b, y$ are distinct, $s(y) = [\,]$, $n + 4 \le B$, and every register
-- of $s$ and of the final state has length at most $B$, then `cp a b y` runs from $s$ to $s[b
-- \mapsto s(a) ++ s(b)]$ at depth $n$.
theorem exec_cp {n : ℕ} {s : Regs R} {a b y : R} (hab : a ≠ b) (hay : a ≠ y) (hby : b ≠ y)
    (hy : s y = []) (hn : n + 4 ≤ B) (hs : Bd B s) (hs' : Bd B (update s b (s a ++ s b))) :
    Exec body Ret B n (cp a b y) s (update s b (s a ++ s b)) := by
  set s₁ := update (update s a []) y ((s a).reverse ++ s y) with hs₁
  have hb₁ : Bd B s₁ := (hs.update a (by simp)).update y
    (by rw [hy, List.append_nil, List.length_reverse]; exact hs a)
  have h1 := exec_mv (body := body) (Ret := Ret) (n := n + 1) hay (by omega) hs hb₁
  have e : update (update (update s₁ y []) a ((s₁ y).reverse ++ s₁ a)) b
      ((s₁ y).reverse ++ s₁ b) = update s b (s a ++ s b) := by
    rw [hs₁, hy]
    regs_eq
  have h2 := exec_mv2 (body := body) (Ret := Ret) (n := n) (s := s₁) (Ne.symm hay) (Ne.symm hby)
    hab (by omega) hb₁ (by rw [e]; exact hs')
  rw [e] at h2
  exact .seq h1 h2

-- **Moving a register in order.** `mvo a b y` moves $a$ in front of $b$, keeping its order, with
-- $y$ as an empty scratch register: $b \leftarrow a \mathbin{+\!\!+} b$ and $a \leftarrow []$.
def mvo (a b y : R) : Cmd R J P := mv a y ;; mv y b

-- **Effect of `mvo`.** If $a, b, y$ are distinct, $s(y) = [\,]$, $n + 4 \le B$, and every register
-- of $s$ and of the final state has length at most $B$, then `mvo a b y` runs from $s$ to $s[a
-- \mapsto [\,], b \mapsto s(a) ++ s(b)]$ at depth $n$.
theorem exec_mvo {n : ℕ} {s : Regs R} {a b y : R} (hab : a ≠ b) (hay : a ≠ y) (hby : b ≠ y)
    (hy : s y = []) (hn : n + 4 ≤ B) (hs : Bd B s)
    (hs' : Bd B (update (update s a []) b (s a ++ s b))) :
    Exec body Ret B n (mvo a b y) s (update (update s a []) b (s a ++ s b)) := by
  set s₁ := update (update s a []) y ((s a).reverse ++ s y) with hs₁
  have hb₁ : Bd B s₁ := (hs.update a (by simp)).update y
    (by rw [hy, List.append_nil, List.length_reverse]; exact hs a)
  have h1 := exec_mv (body := body) (Ret := Ret) (n := n + 1) hay (by omega) hs hb₁
  have e : update (update s₁ y []) b ((s₁ y).reverse ++ s₁ b) =
      update (update s a []) b (s a ++ s b) := by
    rw [hs₁, hy]
    regs_eq
  have h2 := exec_mv (body := body) (Ret := Ret) (n := n) (s := s₁) (Ne.symm hby) (by omega) hb₁
    (by rw [e]; exact hs')
  rw [e] at h2
  exact .seq h1 h2

/-! ### Loop-free commands -/

-- **Loop-free commands.** Commands built from `skip`, `push`, `pop`, `seq` and `ifh` only.
def LoopFree : Cmd R J P → Prop
  | .skip | .push _ _ | .pop _ => True
  | .seq c d => LoopFree c ∧ LoopFree d
  | .ifh _ cn cf ct => LoopFree cn ∧ LoopFree cf ∧ LoopFree ct
  | _ => False

-- **Effect of a loop-free command.** `run1 c s` runs $c$ on $s$, reading `ifh` branches from the
-- current state; loops, procedure and oracle calls leave the state unchanged.
def run1 : Cmd R J P → Regs R → Regs R
  | .push r b, s => update s r (b :: s r)
  | .pop r, s => update s r (s r).tail
  | .seq c d, s => run1 d (run1 c s)
  | .ifh r cn cf ct, s =>
    match (s r).head? with
    | none => run1 cn s
    | some false => run1 cf s
    | some true => run1 ct s
  | _, s => s

-- **Nesting depth of a loop-free command.** `seq c d` has depth $\max(\mathrm{dep}(c) + 1,
-- \mathrm{dep}(d))$, `ifh` the largest depth of its branches, and the other commands depth $0$.
def dep : Cmd R J P → ℕ
  | .seq c d => max (dep c + 1) (dep d)
  | .ifh _ cn cf ct => max (dep cn) (max (dep cf) (dep ct))
  | _ => 0

-- **Number of pushes of a loop-free command.** `push` counts $1$, `seq c d` the sum of its parts,
-- `ifh` the largest count of its branches, and the other commands $0$.
def pc : Cmd R J P → ℕ
  | .push _ _ => 1
  | .seq c d => pc c + pc d
  | .ifh _ cn cf ct => max (pc cn) (max (pc cf) (pc ct))
  | _ => 0

private theorem length_run1_le : ∀ (c : Cmd R J P) (s : Regs R) (r : R),
    (run1 c s r).length ≤ (s r).length + pc c
  | .skip, s, r => by simp [run1, pc]
  | .push t b, s, r => by
    by_cases h : r = t
    · subst h; simp [run1, pc]
    · simp [run1, pc, update_of_ne h]
  | .pop t, s, r => by
    by_cases h : r = t
    · subst h; simp [run1, pc]
    · simp [run1, pc, update_of_ne h]
  | .seq c d, s, r => by
    have h1 := length_run1_le c s r
    have h2 := length_run1_le d (run1 c s) r
    simp only [run1, pc]
    omega
  | .ifh t cn cf ct, s, r => by
    have h1 := length_run1_le cn s r
    have h2 := length_run1_le cf s r
    have h3 := length_run1_le ct s r
    simp only [run1, pc]
    rcases (s t).head? with _ | _ | _ <;> simp only <;> omega
  | .whl _ _ _ _, s, r => by simp [run1, pc]
  | .proc _, s, r => by simp [run1, pc]
  | .call _ _ _, s, r => by simp [run1, pc]

-- **Loop-free commands.** If $c$ is loop-free, $n + \mathrm{dep}(c) \le B$ and $|s(r)| +
-- \mathrm{pc}(c) \le B$ for every register $r$, then $c$ runs from $s$ to `run1 c s` at depth $n$.
theorem exec_run1 : ∀ (c : Cmd R J P) {n : ℕ} {s : Regs R}, LoopFree c → n + dep c ≤ B →
    (∀ r, (s r).length + pc c ≤ B) → Exec body Ret B n c s (run1 c s)
  | .skip, n, s, _, hn, hs =>
    exec_skip (by simpa [dep] using hn) (fun r => by simpa [pc] using hs r)
  | .push t b, n, s, _, hn, hs => by
    refine exec_push t b (by simpa [dep] using hn) fun r => ?_
    have := hs r
    by_cases h : r = t
    · subst h; simp only [pc] at this; simp; omega
    · simp only [pc] at this; rw [update_of_ne h]; omega
  | .pop t, n, s, _, hn, hs =>
    exec_pop t (by simpa [dep] using hn) (fun r => by simpa [pc] using hs r)
  | .seq c d, n, s, hl, hn, hs => by
    simp only [dep] at hn
    refine .seq (exec_run1 c hl.1 (by omega) fun r => ?_) (exec_run1 d hl.2 (by omega) fun r => ?_)
    · have := hs r; simp only [pc] at this; omega
    · have := hs r; have := length_run1_le c s r; simp only [pc] at *; omega
  | .ifh t cn cf ct, n, s, hl, hn, hs => by
    simp only [dep] at hn
    refine .ifh ?_
    simp only [run1]
    rcases h : (s t).head? with _ | _ | _
    · exact exec_run1 cn hl.1 (by omega) fun r => by have := hs r; simp only [pc] at this; omega
    · exact exec_run1 cf hl.2.1 (by omega) fun r => by have := hs r; simp only [pc] at this; omega
    · exact exec_run1 ct hl.2.2 (by omega) fun r => by have := hs r; simp only [pc] at this; omega

omit [DecidableEq R] in
private theorem lf_pushes (c : Bool) :
    ∀ ps : List (R × Option Bool), LoopFree (pushes (J := J) (P := P) ps c)
  | [] => trivial
  | (_, _) :: ps => ⟨trivial, lf_pushes c ps⟩

omit [DecidableEq R] in
private theorem lf_popPush (a : R) (ps : List (R × Option Bool)) :
    LoopFree (popPush (J := J) (P := P) a ps) :=
  ⟨trivial, ⟨trivial, lf_pushes false ps⟩, ⟨trivial, lf_pushes true ps⟩⟩

private theorem exec_whl_lf {α : Type} {a : R} {onF onT : Bool} {c : Cmd R J P} (hc : LoopFree c)
    {n L : ℕ} (hn : n + 1 + dep c ≤ B) (hL : L + pc c ≤ B)
    (code : List α → List Bool) (hcond : ∀ es, loopOn onF onT (code es).head? = !es.isEmpty)
    (Inv : Regs R → Prop) (hInv : ∀ u, Inv u → Bd L u)
    (hstep : ∀ e es u, u a = code (e :: es) → Inv u → (run1 c u) a = code es ∧ Inv (run1 c u)) :
    ∀ es s, s a = code es → Inv s →
      Exec body Ret B n (.whl a onF onT c) s (es.foldl (fun s _ => run1 c s) s) :=
  exec_whl_items code hcond (fun _ u => run1 c u) Inv
    (fun e es u hu hi => ⟨exec_run1 c hc (by omega) (fun r => by have := hInv u hi r; omega),
      hstep e es u hu hi⟩)
    (fun u _ hi => ⟨by omega, fun r => by have := hInv u hi r; omega⟩)

/-! ### Self-delimiting blocks -/

private theorem delimit_eq (l : List Bool) : delimit l = l.flatMap (fun c => [true, c]) ++
    [false] := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [delimit, ih]

private theorem rev_flatMap_rev {f : Bool → List Bool} (l : List Bool) :
    (l.reverse.flatMap f).reverse = l.flatMap fun c => (f c).reverse := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ih]

-- **Pushing a block.** `pushBlk a t y` moves $a$ onto $t$ as a self-delimiting block, with $y$ as
-- an empty scratch register: $t \leftarrow \mathrm{delimit}(a) \mathbin{+\!\!+} t$ and $a
-- \leftarrow []$.
def pushBlk (a t y : R) : Cmd R J P :=
  mv a y ;; .push t false ;; .whl y true true (popPush y [(t, none), (t, some true)])

-- **Effect of `pushBlk`.** If $a, t, y$ are distinct, $s(y) = [\,]$, $n + 5 \le B$, and every
-- register of $s$ and of the final state has length at most $B$, then `pushBlk a t y` runs from $s$
-- to $s[a \mapsto [\,], t \mapsto \mathrm{delimit}(s(a)) ++ s(t)]$ at depth $n$.
theorem exec_pushBlk {n : ℕ} {s : Regs R} {a t y : R} (hat : a ≠ t) (hay : a ≠ y) (hty : t ≠ y)
    (hy : s y = []) (hn : n + 5 ≤ B) (hs : Bd B s)
    (hs' : Bd B (update (update s a []) t (delimit (s a) ++ s t))) :
    Exec body Ret B n (pushBlk a t y) s (update (update s a []) t (delimit (s a) ++ s t)) := by
  set s₁ := update (update s a []) y ((s a).reverse ++ s y) with hs₁
  have hb₁ : Bd B s₁ := (hs.update a (by simp)).update y
    (by rw [hy, List.append_nil, List.length_reverse]; exact hs a)
  have h1 := exec_mv (body := body) (Ret := Ret) (n := n + 1) hay (by omega) hs hb₁
  have hs₁t : s₁ t = s t := by rw [hs₁, update_of_ne hty, update_of_ne (Ne.symm hat)]
  have ht : (false :: s t).length ≤ B := by
    have := hs' t; simp [delimit_eq] at this; simp; omega
  have hb₂ : Bd B (update s₁ t (false :: s₁ t)) := hb₁.update t (by rw [hs₁t]; exact ht)
  have h2 := exec_push (body := body) (Ret := Ret) (n := n + 1) (s := s₁) t false (by omega) hb₂
  have e : ppl y [(t, none), (t, some true)] (s a).reverse (update s₁ t (false :: s₁ t)) =
      update (update s a []) t (delimit (s a) ++ s t) := by
    funext r
    by_cases hr : r = y
    · subst hr; simp [ppl, hy, Ne.symm hay, Ne.symm hty]
    · by_cases hr' : r = t
      · subst hr'
        simp only [ppl, hr, ite_false, pushedOn_cons_self, pushedOn_nil', Option.getD_none,
          Option.getD_some, update_self, hs₁t, rev_flatMap_rev, List.reverse_cons,
          List.reverse_nil, List.nil_append, delimit_eq, List.append_assoc]
        simp
      · simp [ppl, hr, hr', pushedOn_cons_ne (Ne.symm hr'), pushedOn_nil', flatMap_nil_fun, hs₁
]
  have h3 := exec_ppLoop (body := body) (Ret := Ret) (n := n) (a := y)
    (ps := [(t, none), (t, some true)]) (by simp [hty]) (by omega) (s a).reverse
    (update s₁ t (false :: s₁ t)) (by rw [update_of_ne (Ne.symm hty), hs₁]; simp [hy]) hb₂
    (by rw [e]; exact hs')
  rw [e] at h3
  exact .seq h1 (.seq h2 h3)

-- **Copying a block.** `cpBlk a t y` pushes a copy of $a$ onto $t$ as a self-delimiting block, with
-- $y$ as an empty scratch register: $t \leftarrow \mathrm{delimit}(a) \mathbin{+\!\!+} t$.
def cpBlk (a t y : R) : Cmd R J P :=
  mv a y ;; .push t false ;; .whl y true true (popPush y [(t, none), (t, some true), (a, none)])

-- **Effect of `cpBlk`.** If $a, t, y$ are distinct, $s(y) = [\,]$, $n + 5 \le B$, and every
-- register of $s$ and of the final state has length at most $B$, then `cpBlk a t y` runs from $s$
-- to $s[t \mapsto \mathrm{delimit}(s(a)) ++ s(t)]$ at depth $n$.
theorem exec_cpBlk {n : ℕ} {s : Regs R} {a t y : R} (hat : a ≠ t) (hay : a ≠ y) (hty : t ≠ y)
    (hy : s y = []) (hn : n + 5 ≤ B) (hs : Bd B s)
    (hs' : Bd B (update s t (delimit (s a) ++ s t))) :
    Exec body Ret B n (cpBlk a t y) s (update s t (delimit (s a) ++ s t)) := by
  set s₁ := update (update s a []) y ((s a).reverse ++ s y) with hs₁
  have hb₁ : Bd B s₁ := (hs.update a (by simp)).update y
    (by rw [hy, List.append_nil, List.length_reverse]; exact hs a)
  have h1 := exec_mv (body := body) (Ret := Ret) (n := n + 1) hay (by omega) hs hb₁
  have hs₁t : s₁ t = s t := by rw [hs₁, update_of_ne hty, update_of_ne (Ne.symm hat)]
  have ht : (false :: s t).length ≤ B := by
    have := hs' t; simp [delimit_eq] at this; simp; omega
  have hb₂ : Bd B (update s₁ t (false :: s₁ t)) := hb₁.update t (by rw [hs₁t]; exact ht)
  have h2 := exec_push (body := body) (Ret := Ret) (n := n + 1) (s := s₁) t false (by omega) hb₂
  have e : ppl y [(t, none), (t, some true), (a, none)] (s a).reverse
      (update s₁ t (false :: s₁ t)) = update s t (delimit (s a) ++ s t) := by
    funext r
    by_cases hr : r = y
    · subst hr; simp [ppl, hy, Ne.symm hty]
    · by_cases hr' : r = t
      · subst hr'
        simp only [ppl, hr, ite_false, pushedOn_cons_self, pushedOn_cons_ne hat, pushedOn_nil',
          Option.getD_none, Option.getD_some, update_self, hs₁t, rev_flatMap_rev,
          List.reverse_cons, List.reverse_nil, List.nil_append, delimit_eq, List.append_assoc]
        simp
      · by_cases hr'' : r = a
        · subst hr''
          simp [ppl, hr, pushedOn, Ne.symm hat, hs₁, update_of_ne hr',
            rev_flatMap_rev]
        · simp [ppl, hr, hr', hr'', pushedOn_cons_ne (Ne.symm hr'), pushedOn_cons_ne (Ne.symm hr''),
            pushedOn_nil', flatMap_nil_fun, hs₁]
  have h3 := exec_ppLoop (body := body) (Ret := Ret) (n := n) (a := y)
    (ps := [(t, none), (t, some true), (a, none)]) (by simp [hty, hay]) (by omega)
    (s a).reverse (update s₁ t (false :: s₁ t))
    (by rw [update_of_ne (Ne.symm hty), hs₁]; simp [hy]) hb₂ (by rw [e]; exact hs')
  rw [e] at h3
  exact .seq h1 (.seq h2 h3)

/-- **Code of the bits of a block.** `blkCode rest l = flatMap (c ↦ [true, c]) l ++ false :: rest`,
so that `delimit l ++ rest = blkCode rest l`. -/
private def blkCode (rest : List Bool) (l : List Bool) : List Bool :=
  l.flatMap (fun c => [true, c]) ++ false :: rest

private theorem delimit_append (l rest : List Bool) : delimit l ++ rest = blkCode rest l := by
  simp [delimit_eq, blkCode]

private theorem loopOn_blkCode (rest : List Bool) (l : List Bool) :
    loopOn false true (blkCode rest l).head? = !l.isEmpty := by
  cases l <;> rfl

-- **Popping a block.** `popBlk t a y` pops the self-delimiting block on top of $t$ into $a$, with
-- $y$ as an empty scratch register: if $t = \mathrm{delimit}(l) \mathbin{+\!\!+} r$ then $t
-- \leftarrow r$ and $a \leftarrow l \mathbin{+\!\!+} a$.
def popBlk (t a y : R) : Cmd R J P :=
  .whl t false true (.pop t ;; popPush t [(y, none)]) ;; .pop t ;; mv y a

private theorem blkCode_cons (rest : List Bool) (e : Bool) (es : List Bool) :
    blkCode rest (e :: es) = true :: e :: blkCode rest es := by
  simp [blkCode]

-- **Effect of `popBlk`.** If $t, a, y$ are distinct, $s(t) = \mathrm{delimit}(l) ++ \mathit{rest}$,
-- $s(y) = [\,]$, $n + 6 \le B$, $L + 2 \le B$, and every register of $s$ and of the final state has
-- length at most $L$, then `popBlk t a y` runs from $s$ to $s[t \mapsto \mathit{rest}, a \mapsto l
-- ++ s(a)]$ at depth $n$.
theorem exec_popBlk {n L : ℕ} {s : Regs R} {t a y : R} (hta : t ≠ a) (hty : t ≠ y) (hay : a ≠ y)
    {l rest : List Bool} (ht : s t = delimit l ++ rest) (hy : s y = []) (hn : n + 6 ≤ B)
    (hL : L + 2 ≤ B) (hs : Bd L s) (hs' : Bd L (update (update s t rest) a (l ++ s a))) :
    Exec body Ret B n (popBlk t a y) s (update (update s t rest) a (l ++ s a)) := by
  let c : Cmd R J P := .pop t ;; popPush t [(y, none)]
  have hc : LoopFree c := ⟨trivial, lf_popPush t _⟩
  have hrun : ∀ (e : Bool) es u, u t = blkCode rest (e :: es) →
      run1 c u = update (update u t (blkCode rest es)) y (e :: u y) := by
    intro e es u hu
    rw [blkCode_cons] at hu
    simp only [c, run1, popPush, hu, List.tail_cons, update_self, List.head?_cons]
    cases e <;> simp [run1, pushes, update_idem, update_of_ne (Ne.symm hty)]
  have hfold : ∀ es u, u t = blkCode rest es →
      es.foldl (fun u _ => run1 c u) u =
        update (update u t (false :: rest)) y (es.reverse ++ u y) := by
    intro es
    induction es with
    | nil =>
      intro u hu
      have hu' : u t = false :: rest := by simpa [blkCode] using hu
      simp only [List.foldl_nil, List.reverse_nil, List.nil_append]
      regs_eq
    | cons e es ih =>
      intro u hu
      rw [List.foldl_cons, hrun e es u hu, ih _ (by rw [update_of_ne hty, update_self])]
      regs_eq
  let Inv : Regs R → Prop := fun u => Bd L u ∧ (u y).length + (u t).length ≤ L
  have hloop := exec_whl_lf (body := body) (Ret := Ret) (B := B) (n := n + 1) (L := L) (a := t) hc
    (by simp [c, dep, popPush, pushes]; omega) (by simp [c, pc, popPush, pushes]; omega)
    (blkCode rest) (loopOn_blkCode rest) Inv (fun u h => h.1)
    (fun e es u hu hi => by
      rw [hrun e es u hu]
      have h1 := hi.2
      rw [hu, blkCode_cons] at h1
      simp only [List.length_cons] at h1
      refine ⟨by rw [update_of_ne hty, update_self], fun r => ?_, ?_⟩
      · by_cases h : r = y
        · rw [h, update_self, List.length_cons]; omega
        · by_cases h' : r = t
          · rw [h', update_of_ne hty, update_self]; omega
          · rw [update_of_ne h, update_of_ne h']; exact hi.1 r
      · rw [update_self, update_of_ne hty, update_self, List.length_cons]; omega)
    l s (by rw [ht, delimit_append]) ⟨hs, by
      have := hs t; rw [hy]; simp only [List.length_nil, Nat.zero_add]; exact this⟩
  rw [hfold l s (by rw [ht, delimit_append])] at hloop
  have hlL : l.length ≤ L := by
    have := hs' a; rw [update_self] at this; simp only [List.length_append] at this; omega
  have hrL : rest.length ≤ L := by
    have := hs' t; rw [update_of_ne hta, update_self] at this; exact this
  set s₂ := update (update s t (false :: rest)) y (l.reverse ++ s y) with hs₂
  have hb₂ : Bd (L + 1) s₂ := by
    intro r
    by_cases h : r = y
    · rw [h, hs₂, update_self, hy]; simp; omega
    · by_cases h' : r = t
      · rw [h', hs₂, update_of_ne hty, update_self]; simp; omega
      · rw [hs₂, update_of_ne h, update_of_ne h']; have := hs r; omega
  have hpop := exec_pop (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := s₂) t (by omega)
    (fun r => by have := hb₂ r; omega)
  have e1 : update s₂ t (s₂ t).tail = update (update s t rest) y (l.reverse ++ s y) := by
    rw [hs₂]; regs_eq
  rw [e1] at hpop
  set s₃ := update (update s t rest) y (l.reverse ++ s y) with hs₃
  have hb₃ : Bd B s₃ := by
    intro r
    by_cases h : r = y
    · rw [h, hs₃, update_self, hy]; simp; omega
    · by_cases h' : r = t
      · rw [h', hs₃, update_of_ne hty, update_self]; omega
      · rw [hs₃, update_of_ne h, update_of_ne h']; have := hs r; omega
  have e2 : update (update s₃ y []) a ((s₃ y).reverse ++ s₃ a) =
      update (update s t rest) a (l ++ s a) := by
    rw [hs₃, hy]; regs_eq
  have hmv := exec_mv (body := body) (Ret := Ret) (n := n) (s := s₃) (Ne.symm hay) (by omega) hb₃
    (by rw [e2]; exact fun r => by have := hs' r; omega)
  rw [e2] at hmv
  exact .seq hloop (.seq hpop hmv)

-- **Dropping a block.** `dropBlk t` removes the self-delimiting block on top of $t$: if $t =
-- \mathrm{delimit}(l) \mathbin{+\!\!+} r$ then $t \leftarrow r$.
def dropBlk (t : R) : Cmd R J P := .whl t false true (.pop t ;; .pop t) ;; .pop t

-- **Effect of `dropBlk`.** If $s(t) = \mathrm{delimit}(l) ++ \mathit{rest}$, $n + 3 \le B$, $L \le
-- B$ and every register of $s$ has length at most $L$, then `dropBlk t` runs from $s$ to $s[t
-- \mapsto \mathit{rest}]$ at depth $n$.
theorem exec_dropBlk {n L : ℕ} {s : Regs R} {t : R} {l rest : List Bool}
    (ht : s t = delimit l ++ rest) (hn : n + 3 ≤ B) (hL : L ≤ B) (hs : Bd L s) :
    Exec body Ret B n (dropBlk t) s (update s t rest) := by
  let c : Cmd R J P := .pop t ;; .pop t
  have hrun : ∀ (e : Bool) es u, u t = blkCode rest (e :: es) →
      run1 c u = update u t (blkCode rest es) := by
    intro e es u hu
    rw [blkCode_cons] at hu
    simp [c, run1, hu, update_idem]
  have hfold : ∀ es u, u t = blkCode rest es →
      es.foldl (fun u _ => run1 c u) u = update u t (false :: rest) := by
    intro es
    induction es with
    | nil =>
      intro u hu
      have hu' : u t = false :: rest := by simpa [blkCode] using hu
      simp only [List.foldl_nil]
      rw [← hu', update_eq_self]
    | cons e es ih =>
      intro u hu
      rw [List.foldl_cons, hrun e es u hu, ih _ (by rw [update_self]), update_idem]
  have hloop := exec_whl_lf (body := body) (Ret := Ret) (B := B) (n := n + 1) (L := L) (a := t)
    (c := c) ⟨trivial, trivial⟩ (by simp [c, dep]; omega) (by simp [c, pc]; omega)
    (blkCode rest) (loopOn_blkCode rest) (Bd L) (fun u h => h)
    (fun e es u hu hi => by
      rw [hrun e es u hu]
      refine ⟨by rw [update_self], hi.update t ?_⟩
      have := hi t
      rw [hu, blkCode_cons] at this
      simp only [List.length_cons] at this
      omega)
    l s (by rw [ht, delimit_append]) hs
  rw [hfold l s (by rw [ht, delimit_append])] at hloop
  have hpop := exec_pop (body := body) (Ret := Ret) (B := B) (n := n)
    (s := update s t (false :: rest)) t (by omega) (fun r => by
      by_cases h : r = t
      · rw [h, update_self]
        have := hs t; rw [ht, delimit_eq] at this; simp at this ⊢; omega
      · rw [update_of_ne h]; have := hs r; omega)
  simp only [update_self, List.tail_cons, update_idem] at hpop
  exact .seq hloop hpop

private theorem delimit_encSnd (l : List Bool) :
    delimit (encSnd l) = l.flatMap (fun c => [true, true, true, c, true, false]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [show encSnd (c :: l) = true :: c :: false :: encSnd l from rfl]
    simp only [delimit, ih, List.flatMap_cons, List.cons_append, List.nil_append]

/-- **Prepending an encoded block.** `prepEnc a w y` pushes the self-delimiting form of the
encoding of $a$ onto $w$, with $y$ as an empty scratch register:
$w \leftarrow \mathrm{delimit}(\mathrm{encSnd}(a)) \mathbin{+\!\!+} w$. -/
private def prepEnc (a w y : R) : Cmd R J P :=
  mv a y ;; .push w false ;; .whl y true true (popPush y [(w, some false), (w, some true),
    (w, none), (w, some true), (w, some true), (w, some true), (a, none)])

private theorem exec_prepEnc {n : ℕ} {s : Regs R} {a w y : R} (haw : a ≠ w) (hay : a ≠ y)
    (hwy : w ≠ y)
    (hy : s y = []) (hn : n + 5 ≤ B) (hs : Bd B s)
    (hs' : Bd B (update s w (delimit (encSnd (s a)) ++ s w))) :
    Exec body Ret B n (prepEnc a w y) s (update s w (delimit (encSnd (s a)) ++ s w)) := by
  set s₁ := update (update s a []) y ((s a).reverse ++ s y) with hs₁
  have hb₁ : Bd B s₁ := (hs.update a (by simp)).update y
    (by rw [hy, List.append_nil, List.length_reverse]; exact hs a)
  have h1 := exec_mv (body := body) (Ret := Ret) (n := n + 1) hay (by omega) hs hb₁
  have hs₁w : s₁ w = s w := by rw [hs₁, update_of_ne hwy, update_of_ne (Ne.symm haw)]
  have hw : (false :: s w).length ≤ B := by
    have := hs' w; simp [delimit_encSnd] at this; simp; omega
  have hb₂ : Bd B (update s₁ w (false :: s₁ w)) := hb₁.update w (by rw [hs₁w]; exact hw)
  have h2 := exec_push (body := body) (Ret := Ret) (n := n + 1) (s := s₁) w false (by omega) hb₂
  have e : ppl y [(w, some false), (w, some true), (w, none), (w, some true), (w, some true),
      (w, some true), (a, none)] (s a).reverse (update s₁ w (false :: s₁ w)) =
      update s w (delimit (encSnd (s a)) ++ s w) := by
    funext r
    by_cases hr : r = y
    · subst hr; simp [ppl, hy, Ne.symm hwy]
    · by_cases hr' : r = w
      · subst hr'
        simp only [ppl, hr, ite_false, update_self, hs₁w, delimit_encSnd, List.append_assoc]
        simp [pushedOn, haw, rev_flatMap_rev]
      · by_cases hr'' : r = a
        · subst hr''
          simp [ppl, hr, pushedOn, Ne.symm haw, hs₁, update_of_ne hr',
            rev_flatMap_rev]
        · simp [ppl, hr, hr', hr'', pushedOn, Ne.symm hr', Ne.symm hr'', hs₁]
  have h3 := exec_ppLoop (body := body) (Ret := Ret) (n := n) (a := y)
    (ps := [(w, some false), (w, some true), (w, none), (w, some true), (w, some true),
      (w, some true), (a, none)]) (by simp [hwy, hay])
    (by omega) (s a).reverse (update s₁ w (false :: s₁ w))
    (by rw [update_of_ne (Ne.symm hwy), hs₁]; simp [hy]) hb₂ (by rw [e]; exact hs')
  rw [e] at h3
  exact .seq h1 (.seq h2 h3)

/-- **Code of a reversed encoding.** `d3Code es = flatMap (c ↦ [false, c, true]) es`, so that
`(encSnd v).reverse = d3Code v.reverse`. -/
private def d3Code (es : List Bool) : List Bool := es.flatMap fun c => [false, c, true]

private theorem d3Code_cons (e : Bool) (es : List Bool) :
    d3Code (e :: es) = false :: e :: true :: d3Code es := rfl

private theorem length_d3Code (es : List Bool) : (d3Code es).length = 3 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [d3Code_cons]; simp only [List.length_cons, ih]; omega

private theorem encSnd_reverse (v : List Bool) : (encSnd v).reverse = d3Code v.reverse := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    rw [show encSnd (c :: v) = [true, c, false] ++ encSnd v from rfl, List.reverse_append, ih]
    simp [d3Code]

-- **Decoding a reversed encoding.** `dec3 o m` pops a reversed encoding off $o$ and pushes the
-- decoded bits onto $m$: if $o = \mathrm{rev}(\mathrm{encSnd}(v))$ then $o \leftarrow []$ and $m
-- \leftarrow v \mathbin{+\!\!+} m$.
def dec3 (o m : R) : Cmd R J P := .whl o true true (.pop o ;; popPush o [(m, none)] ;; .pop o)

-- **Effect of `dec3`.** If $o \ne m$, $s(o) = \mathrm{rev}(\mathrm{encSnd}(v))$, $n + 5 \le B$, $L
-- + 3 \le B$, every register of $s$ has length at most $L$ and $|v ++ s(m)| \le L$, then `dec3 o m`
-- runs from $s$ to $s[o \mapsto [\,], m \mapsto v ++ s(m)]$ at depth $n$.
theorem exec_dec3 {n L : ℕ} {s : Regs R} {o m : R} (hom : o ≠ m) {v : List Bool}
    (ho : s o = (encSnd v).reverse) (hn : n + 5 ≤ B) (hL : L + 3 ≤ B) (hs : Bd L s)
    (hs' : (v ++ s m).length ≤ L) :
    Exec body Ret B n (dec3 o m) s (update (update s o []) m (v ++ s m)) := by
  let c : Cmd R J P := .pop o ;; popPush o [(m, none)] ;; .pop o
  have hrun : ∀ (e : Bool) es u, u o = d3Code (e :: es) →
      run1 c u = update (update u o (d3Code es)) m (e :: u m) := by
    intro e es u hu
    rw [d3Code_cons] at hu
    cases e <;> simp only [run1, popPush, pushes, Option.getD_none, hu, List.tail_cons, update_self,
        List.head?_cons, update_idem, update_of_ne (Ne.symm hom), update_of_ne hom, c] <;> regs_eq
  have hfold : ∀ es u, u o = d3Code es →
      es.foldl (fun u _ => run1 c u) u = update (update u o []) m (es.reverse ++ u m) := by
    intro es
    induction es with
    | nil =>
      intro u hu
      simp only [List.foldl_nil, List.reverse_nil, List.nil_append]
      have : u o = [] := hu
      regs_eq
    | cons e es ih =>
      intro u hu
      rw [List.foldl_cons, hrun e es u hu,
        ih _ (by rw [update_of_ne hom, update_self])]
      regs_eq
  let Inv : Regs R → Prop := fun u => Bd L u ∧ 3 * (u m).length + (u o).length ≤ 3 * L
  have hloop := exec_whl_lf (body := body) (Ret := Ret) (B := B) (n := n) (L := L) (a := o)
    (onF := true) (onT := true)
    (c := c) ⟨trivial, lf_popPush o _, trivial⟩ (by simp [c, dep, popPush, pushes]; omega)
    (by simp [c, pc, popPush, pushes]; omega) d3Code (fun es => by cases es <;> rfl) Inv
    (fun u h => h.1)
    (fun e es u hu hi => by
      rw [hrun e es u hu]
      have h1 := hi.2
      rw [hu, d3Code_cons] at h1
      simp only [List.length_cons] at h1
      refine ⟨by rw [update_of_ne hom, update_self], fun r => ?_, ?_⟩
      · by_cases h : r = m
        · rw [h, update_self, List.length_cons]; omega
        · by_cases h' : r = o
          · rw [h', update_of_ne hom, update_self]; have := hi.1 o; rw [hu, d3Code_cons] at this
            simp only [List.length_cons] at this; omega
          · rw [update_of_ne h, update_of_ne h']; exact hi.1 r
      · rw [update_self, update_of_ne hom, update_self, List.length_cons]; omega)
    v.reverse s (by rw [ho, encSnd_reverse]) ⟨hs, by
      have h1 : (s o).length = 3 * v.length := by
        rw [ho, encSnd_reverse, length_d3Code, List.length_reverse]
      simp only [List.length_append] at hs'
      omega⟩
  rw [hfold v.reverse s (by rw [ho, encSnd_reverse]), List.reverse_reverse] at hloop
  exact hloop

private theorem flatMap_const (b : Bool) (l : List Bool) :
    l.flatMap (fun _ => [b]) = List.replicate l.length b := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ih, List.replicate_succ]

-- **Filling with a constant.** `fill b wid z y` pushes $|wid|$ copies of the bit $b$ onto $z$, with
-- $y$ as an empty scratch register: $z \leftarrow b^{|wid|} \mathbin{+\!\!+} z$.
def fill (b : Bool) (wid z y : R) : Cmd R J P :=
  mv wid y ;; .whl y true true (popPush y [(wid, none), (z, some b)])

-- **Effect of `fill`.** If $\mathit{wid}, z, y$ are distinct, $s(y) = [\,]$, $n + 4 \le B$, and
-- every register of $s$ and of the final state has length at most $B$, then `fill b wid z y` runs
-- from $s$ to $s[z \mapsto b^{|s(\mathit{wid})|} ++ s(z)]$ at depth $n$.
theorem exec_fill {n : ℕ} {s : Regs R} (b : Bool) {wid z y : R} (hwz : wid ≠ z) (hwy : wid ≠ y)
    (hzy : z ≠ y) (hy : s y = []) (hn : n + 4 ≤ B) (hs : Bd B s)
    (hs' : Bd B (update s z (List.replicate (s wid).length b ++ s z))) :
    Exec body Ret B n (fill b wid z y) s (update s z (List.replicate (s wid).length b ++ s z)) := by
  set s₁ := update (update s wid []) y ((s wid).reverse ++ s y) with hs₁
  have hb₁ : Bd B s₁ := (hs.update wid (by simp)).update y
    (by rw [hy, List.append_nil, List.length_reverse]; exact hs wid)
  have h1 := exec_mv (body := body) (Ret := Ret) (n := n + 1) hwy (by omega) hs hb₁
  have e : ppl y [(wid, none), (z, some b)] (s wid).reverse s₁ =
      update s z (List.replicate (s wid).length b ++ s z) := by
    funext r
    by_cases hr : r = y
    · subst hr; simp [ppl, hy, Ne.symm hzy]
    · by_cases hr' : r = z
      · subst hr'
        simp [ppl, hr, pushedOn_cons_ne hwz, pushedOn_cons_self, pushedOn_nil', hs₁,
          flatMap_const, update_of_ne (Ne.symm hwz)]
      · by_cases hr'' : r = wid
        · subst hr''
          simp [ppl, hr, pushedOn_cons_self, pushedOn_cons_ne (Ne.symm hwz), pushedOn_nil', hs₁,
            update_of_ne hr']
        · simp [ppl, hr, hr', hr'', pushedOn_cons_ne (Ne.symm hr''),
            pushedOn_cons_ne (Ne.symm hr'), pushedOn_nil', flatMap_nil_fun, hs₁]
  have h2 := exec_ppLoop (body := body) (Ret := Ret) (n := n) (a := y)
    (ps := [(wid, none), (z, some b)]) (by simp [hwy, hzy])
    (by omega) (s wid).reverse s₁ (by rw [hs₁]; simp [hy]) hb₁ (by rw [e]; exact hs')
  rw [e] at h2
  exact .seq h1 h2

/-! ### Equality of registers -/

-- **Setting a flag to false.** `neR r` replaces the top bit of $r$ by `false`.
def neR (r : R) : Cmd R J P := .pop r ;; .push r false

-- **One step of the equality test.** Pops one bit of $a$ and one of $b$, and sets the flag $r$ to
-- `false` if they differ or $b$ is empty.
def eqBody (a b r : R) : Cmd R J P :=
  .ifh a .skip (.pop a ;; .ifh b (neR r) (.pop b) (.pop b ;; neR r))
    (.pop a ;; .ifh b (neR r) (.pop b ;; neR r) (.pop b))

-- **Equality test.** `eqR a b r` empties $a$ and $b$ and pushes onto $r$ the bit `decide (a = b)`.
def eqR (a b r : R) : Cmd R J P :=
  .push r true ;; .whl a true true (eqBody a b r) ;; .ifh b .skip (neR r) (neR r) ;; clr b

private theorem eq_iff_take_drop (x y : List Bool) :
    x = y ↔ x = y.take x.length ∧ y.drop x.length = [] := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2⟩
    rw [← List.take_append_drop x.length y, h2, List.append_nil, ← h1]

-- **Effect of `eqR`.** If $a, b, r$ are distinct, $s(r) = [\,]$, $n + 6 \le B$, $L + 3 \le B$, $1
-- \le L$ and every register of $s$ has length at most $L$, then `eqR a b r` runs from $s$ to $s[a
-- \mapsto [\,], b \mapsto [\,], r \mapsto [s(a) = s(b)]]$ at depth $n$.
theorem exec_eqR {n L : ℕ} {s : Regs R} {a b r : R} (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r)
    (hr : s r = []) (hn : n + 6 ≤ B) (hL : L + 3 ≤ B) (h1L : 1 ≤ L) (hs : Bd L s) :
    Exec body Ret B n (eqR a b r) s
      (update (update (update s a []) b []) r [decide (s a = s b)]) := by
  have hrun : ∀ (e : Bool) es u (f : Bool), u a = e :: es → u r = [f] →
      run1 (eqBody (J := J) (P := P) a b r) u = update (update (update u a es) b (u b).tail) r
        [f && decide (some e = (u b).head?)] := by
    intro e es u f hu hf
    cases e <;> rcases hb : u b with _ | ⟨_ | _, bs⟩ <;>
      simp only [eqBody, neR, run1, hu, List.head?_cons, List.tail_cons, update_of_ne (Ne.symm hab),
          hb, List.head?_nil, update_of_ne (Ne.symm har), hf, update_self, update_idem,
          List.tail_nil, reduceCtorEq, decide_false, Bool.and_false, decide_true, Bool.and_true,
          eq_update_self_iff, update_of_ne (Ne.symm hbr), Option.some.injEq, Bool.false_eq_true,
          Bool.true_eq_false] <;> regs_eq
  have hfold : ∀ es u (f : Bool), u a = es → u r = [f] →
      es.foldl (fun u _ => run1 (eqBody (J := J) (P := P) a b r) u) u =
        update (update (update u a []) b ((u b).drop es.length)) r
          [f && decide (es = (u b).take es.length)] := by
    intro es
    induction es with
    | nil =>
      intro u f hu hf
      simp only [List.foldl_nil, List.length_nil, List.drop_zero, List.take_zero,
        decide_true, Bool.and_true]
      regs_eq
    | cons e es ih =>
      intro u f hu hf
      rw [List.foldl_cons, hrun e es u f hu hf,
        ih _ _ (by rw [update_of_ne har, update_of_ne hab, update_self])
          (by rw [update_self])]
      rcases hb : u b with _ | ⟨d, bs⟩ <;> simp only [List.tail_nil, List.head?_nil, reduceCtorEq,
          decide_false, Bool.and_false, update_of_ne hbr, update_self, List.drop_nil, List.take_nil,
          Bool.false_and, List.length_cons, List.tail_cons, List.head?_cons, Option.some.injEq,
          Bool.and_assoc, List.drop_succ_cons, List.take_succ_cons, List.cons.injEq,
          Bool.decide_and] <;> regs_eq
  set s₁ := update s r (true :: s r) with hs₁
  have hb₁ : Bd L s₁ := hs.update r (by rw [hr]; simpa using h1L)
  have h1 := exec_push (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := s) r true
    (by omega) (fun x => le_trans (hb₁ x) (by omega))
  have hloop := exec_whl_lf (body := body) (Ret := Ret) (B := B) (n := n + 1) (L := L) (a := a)
    (onF := true) (onT := true) (c := eqBody a b r)
    (by simp [LoopFree, eqBody, neR])
    (by simp [eqBody, neR, dep]; omega) (by simp [eqBody, neR, pc]; omega) (fun es => es)
    (fun es => by rcases es with _ | ⟨_ | _, _⟩ <;> rfl)
    (fun u => Bd L u ∧ ∃ f, u r = [f]) (fun u h => h.1)
    (fun e es u hu hi => by
      obtain ⟨f, hf⟩ := hi.2
      rw [hrun e es u f hu hf]
      refine ⟨by rw [update_of_ne har, update_of_ne hab, update_self], fun x => ?_,
        ⟨_, update_self _ _ _⟩⟩
      by_cases h : x = r
      · rw [h, update_self]; simpa using h1L
      · rw [update_of_ne h]
        by_cases h' : x = b
        · rw [h', update_self]; have := hi.1 b; simp at this ⊢; omega
        · rw [update_of_ne h']
          by_cases h'' : x = a
          · rw [h'', update_self]; have := hi.1 a; rw [hu] at this; simp at this ⊢; omega
          · rw [update_of_ne h'']; exact hi.1 x)
    (s a) s₁ (by rw [hs₁, update_of_ne har]) ⟨hb₁, ⟨true, by rw [hs₁, update_self, hr]⟩⟩
  rw [hfold (s a) s₁ true (by rw [hs₁, update_of_ne har]) (by rw [hs₁, update_self, hr])] at hloop
  have hs₁b : s₁ b = s b := by rw [hs₁, update_of_ne hbr]
  rw [hs₁b] at hloop
  set s₂ := update (update (update s₁ a []) b ((s b).drop (s a).length)) r
    [true && decide (s a = (s b).take (s a).length)] with hs₂
  have hb₂ : Bd L s₂ := by
    intro x
    by_cases h : x = r
    · rw [h, hs₂, update_self]; simpa using h1L
    · rw [hs₂, update_of_ne h]
      by_cases h' : x = b
      · rw [h', update_self]; have := hs b; simp at this ⊢; omega
      · rw [update_of_ne h']
        by_cases h'' : x = a
        · rw [h'', update_self]; simp
        · rw [update_of_ne h'', hs₁, update_of_ne h]; exact hs x
  have h3 := exec_run1 (body := body) (Ret := Ret) (B := B)
    (.ifh b .skip (neR (J := J) (P := P) r) (neR r)) (n := n + 1) (s := s₂)
    (by simp [LoopFree, neR]) (by simp [dep, neR]; omega)
    (fun x => by have := hb₂ x; simp [pc, neR]; omega)
  set s₃ := run1 (.ifh b .skip (neR (J := J) (P := P) r) (neR r)) s₂ with hs₃
  have e3 : s₃ = update (update (update s a []) b ((s b).drop (s a).length)) r
      [decide (s a = s b)] := by
    have hdec : decide (s a = s b) = (decide (s a = (s b).take (s a).length) &&
        decide ((s b).drop (s a).length = [])) := by
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact eq_iff_take_drop (s a) (s b)
    rw [hs₃, hdec]
    rcases hd : (s b).drop (s a).length with _ | ⟨d, ds⟩
    · simp only [run1, hs₂, hs₁, hd, Bool.true_and, decide_true, Bool.and_true]; regs_eq
    · cases d <;> simp only [run1, hs₂, hs₁, hd, Bool.true_and, update_of_ne hbr, update_self,
        List.head?_cons, neR, List.tail_cons, update_idem, reduceCtorEq, decide_false,
        Bool.and_false] <;> regs_eq
  have h4 := exec_clr (body := body) (Ret := Ret) (B := B) (n := n) (s := s₃) b (by omega)
    (fun x => by
      rw [e3]
      by_cases h : x = r
      · rw [h, update_self]; simp; omega
      · rw [update_of_ne h]
        by_cases h' : x = b
        · rw [h', update_self]; have := hs b; simp; omega
        · rw [update_of_ne h']
          by_cases h'' : x = a
          · rw [h'', update_self]; simp
          · rw [update_of_ne h'']; have := hs x; omega)
  refine .seq h1 (.seq hloop (.seq h3 (h4.cast ?_)))
  rw [e3]
  regs_eq

/-! ### Fixed-width binary numbers -/

export Cslib.Complexity.PSPACEL.Internal.UniversalSim (bitsOfNat)

/-- **Fixed-width binary numerals.** `bin w v`, a notation for `bitsOfNat w v`, is the list of the
$w$ low-order bits of $v$, least significant first: `bin 0 v = []` and
`bin (w + 1) v = (v % 2 == 1) :: bin w (v / 2)`. -/
scoped notation "bin" => Cslib.Complexity.PSPACEL.Internal.UniversalSim.bitsOfNat

-- **Width of numerals.** `bin w v` has length $w$.
@[simp] theorem length_bin : ∀ w v, (bin w v).length = w :=
  Cslib.Complexity.PSPACEL.Internal.UniversalSim.length_bitsOfNat

-- **Sum bit.** `xor3 x y c = x ^^ (y ^^ c)`.
def xor3 (x y c : Bool) : Bool := x ^^ (y ^^ c)

-- **Carry bit.** `maj x y c = (x && y) || (x && c) || (y && c)`.
export CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost (maj)

-- **Ripple-carry addition.** `addAux c xs ys` adds the bits of `ys` (read as `false` once `ys` is
-- exhausted) to the bits of `xs` with carry-in $c$, keeping as many bits as `xs` has: `addAux c []
-- ys = []` and `addAux c (x :: xs) ys = xor3 x y c :: addAux (maj x y c) xs ys.tail` with `y =
-- ys.head?.getD false`.
def addAux : Bool → List Bool → List Bool → List Bool
  | _, [], _ => []
  | c, x :: xs, ys => xor3 x (ys.head?.getD false) c ::
      addAux (maj x (ys.head?.getD false) c) xs ys.tail

/-- **Carry out of ripple-carry addition.** `addC c [] ys = c` and
`addC c (x :: xs) ys = addC (maj x y c) xs ys.tail` with `y = ys.head?.getD false`. -/
private def addC : Bool → List Bool → List Bool → Bool
  | c, [], _ => c
  | c, x :: xs, ys => addC (maj x (ys.head?.getD false) c) xs ys.tail

private theorem length_addAux : ∀ (c : Bool) (xs ys : List Bool),
    (addAux c xs ys).length = xs.length
  | _, [], _ => rfl
  | c, x :: xs, ys => by simp [addAux, length_addAux _ xs]

-- **Ripple-carry addition is addition.** `addAux c (bin w a) (bin w b) = bin w (a + b + c)`, the
-- carry-in $c$ read as $0$ or $1$.
theorem addAux_bin : ∀ (w a b : ℕ) (c : Bool),
    addAux c (bin w a) (bin w b) = bin w (a + b + c.toNat)
  | 0, _, _, _ => rfl
  | w + 1, a, b, c => by
    simp only [bitsOfNat, addAux, List.head?_cons, Option.getD_some, List.tail_cons]
    rw [addAux_bin w]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> cases c <;>
    · simp only [ha, hb, xor3, maj, Bool.toNat]
      congr 1
      · simp; omega
      · congr 1; simp; omega

/-- **Carry register contents.** `cyOf c = [true]` if $c$ holds and `[]` otherwise. -/
private def cyOf (c : Bool) : List Bool := if c then [true] else []

@[simp] private theorem cyOf_false : cyOf false = [] := rfl

@[simp] private theorem cyOf_true : cyOf true = [true] := rfl

-- **One digit of the addition.** Pushes the sum bit of $x_1$, $x_2$ and the carry $c$ onto $z$ and
-- updates the carry register $cy$ from $c$ to the new carry.
def stC (z cy : R) (c x1 x2 : Bool) : Cmd R J P :=
  .push z (xor3 x1 x2 c) ;;
    bif c == maj x1 x2 c then .skip else bif maj x1 x2 c then .push cy true else .pop cy

-- **One digit of the addition, reading the carry.**
def stA (z cy : R) (x1 x2 : Bool) : Cmd R J P :=
  .ifh cy (stC z cy false x1 x2) (stC z cy false x1 x2) (stC z cy true x1 x2)

-- **One step of the addition.** Pops a bit of $a$ and one of $y$ and runs `stA`.
def addBody (a y z cy : R) : Cmd R J P :=
  .ifh a .skip
    (.pop a ;; .ifh y (stA z cy false false) (.pop y ;; stA z cy false false)
      (.pop y ;; stA z cy false true))
    (.pop a ;; .ifh y (stA z cy true false) (.pop y ;; stA z cy true false)
      (.pop y ;; stA z cy true true))

-- **Binary addition.** `addB a b cy y z` replaces $a$ by `addAux false a b`, with $cy$, $y$ and $z$
-- as empty scratch registers.
def addB (a b cy y z : R) : Cmd R J P :=
  cp b y z ;; .whl a true true (addBody a y z cy) ;; mv z a ;; clr cy

private theorem drop_tail' (l : List Bool) (k : ℕ) : l.tail.drop k = l.drop (k + 1) := by
  cases l <;> simp

-- **Effect of `addB`.** If $a, cy, y, z$ are distinct, $b \ne y$, $b \ne z$, $s(cy) = s(y) = s(z) =
-- [\,]$, $|s(a)| = |s(b)|$, $n + 8 \le B$, $L + 4 \le B$, $1 \le L$ and every register of $s$ has
-- length at most $L$, then `addB a b cy y z` runs from $s$ to $s[a \mapsto
-- \mathrm{addAux}(\mathrm{false}, s(a), s(b))]$ at depth $n$.
theorem exec_addB {n L : ℕ} {s : Regs R} {a b cy y z : R} (hac : a ≠ cy)
    (hay : a ≠ y) (haz : a ≠ z) (hby : b ≠ y) (hbz : b ≠ z) (hcy : cy ≠ y)
    (hcz : cy ≠ z) (hyz : y ≠ z) (hc : s cy = []) (hy : s y = []) (hz : s z = [])
    (hlen : (s a).length = (s b).length) (hn : n + 8 ≤ B) (hL : L + 4 ≤ B) (h1L : 1 ≤ L)
    (hs : Bd L s) :
    Exec body Ret B n (addB a b cy y z) s (update s a (addAux false (s a) (s b))) := by
  have hrun : ∀ (e : Bool) es u (cin : Bool), u a = e :: es → u cy = cyOf cin →
      run1 (addBody (J := J) (P := P) a y z cy) u =
        update (update (update (update u a es) y (u y).tail) z
          (xor3 e ((u y).head?.getD false) cin :: u z)) cy
          (cyOf (maj e ((u y).head?.getD false) cin)) := by
    intro e es u cin hu hcin
    cases e <;> cases cin <;> rcases hyy : u y with _ | ⟨_ | _, ys⟩ <;>
      simp only [addBody, stA, stC, xor3, bne_self_eq_false, maj, Bool.and_self, Bool.or_self,
          BEq.rfl, cond_eq_ite, Bool.false_eq_true, ↓reduceIte, Bool.bne_true, Bool.not_false,
          Bool.and_true, beq_false, Bool.not_true, Bool.bne_false, Bool.and_false, Bool.or_true,
          Bool.or_false, beq_true, run1, hu, List.head?_cons, List.tail_cons,
          update_of_ne (Ne.symm hay), hyy, List.head?_nil, update_of_ne (Ne.symm hac), hcin, cyOf,
          update_of_ne (Ne.symm haz), List.tail_nil, Option.getD_none, update_of_ne hcy,
          update_of_ne (Ne.symm hyz), Option.getD_some, eq_update_self_iff, update_of_ne hcz] <;>
        regs_eq
  have hfold : ∀ es u (cin : Bool), u a = es → u cy = cyOf cin →
      es.foldl (fun u _ => run1 (addBody (J := J) (P := P) a y z cy) u) u =
        update (update (update (update u a []) y ((u y).drop es.length)) z
          ((addAux cin es (u y)).reverse ++ u z)) cy (cyOf (addC cin es (u y))) := by
    intro es
    induction es with
    | nil =>
      intro u cin hu hcin
      simp only [List.foldl_nil, List.length_nil, List.drop_zero, addAux, addC,
        List.reverse_nil, List.nil_append]
      regs_eq
    | cons e es ih =>
      intro u cin hu hcin
      rw [List.foldl_cons, hrun e es u cin hu hcin,
        ih _ _ (by rw [update_of_ne hac, update_of_ne haz, update_of_ne hay, update_self])
          (by rw [update_self])]
      simp only [update_self, update_of_ne (Ne.symm hcz),
        addAux, addC, List.reverse_cons,
        List.append_assoc, List.singleton_append, List.length_cons]
      regs_eq
  have hb₁ : Bd L (update s y (s b)) := hs.update y (hs b)
  have h1 := exec_cp (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := s) hby hbz hyz hz
    (by omega) (fun x => le_trans (hs x) (by omega))
    (by rw [hy, List.append_nil]; exact fun x => le_trans (hb₁ x) (by omega))
  rw [hy, List.append_nil] at h1
  set s₁ := update s y (s b) with hs₁
  have hloop := exec_whl_lf (body := body) (Ret := Ret) (B := B) (n := n + 1) (L := L) (a := a)
    (onF := true) (onT := true) (c := addBody a y z cy)
    (by simp [LoopFree, addBody, stA, stC, maj, xor3])
    (by simp [addBody, stA, stC, dep, maj, xor3]; omega)
    (by simp [addBody, stA, stC, pc, maj, xor3]; omega)
    (fun es => es) (fun es => by rcases es with _ | ⟨_ | _, _⟩ <;> rfl)
    (fun u => Bd L u ∧ (u z).length + (u a).length ≤ L ∧ ∃ c, u cy = cyOf c) (fun u h => h.1)
    (fun e es u hu hi => by
      obtain ⟨cin, hcin⟩ := hi.2.2
      rw [hrun e es u cin hu hcin]
      have h2 := hi.2.1
      rw [hu] at h2
      simp only [List.length_cons] at h2
      refine ⟨by rw [update_of_ne hac, update_of_ne haz, update_of_ne hay, update_self],
        fun x => ?_, ?_, ⟨_, update_self _ _ _⟩⟩
      · by_cases hx1 : x = cy
        · rw [hx1, update_self]; unfold cyOf; split <;> simp; omega
        · rw [update_of_ne hx1]
          by_cases hx2 : x = z
          · rw [hx2, update_self, List.length_cons]; omega
          · rw [update_of_ne hx2]
            by_cases hx3 : x = y
            · rw [hx3, update_self]; have := hi.1 y; simp at this ⊢; omega
            · rw [update_of_ne hx3]
              by_cases hx4 : x = a
              · rw [hx4, update_self]; omega
              · rw [update_of_ne hx4]; exact hi.1 x
      · rw [update_of_ne (Ne.symm hcz), update_self, update_of_ne hac, update_of_ne haz,
          update_of_ne hay, update_self, List.length_cons]
        omega)
    (s a) s₁ (by rw [hs₁, update_of_ne hay]) ⟨hb₁,
      by simp only [hs₁, update_of_ne hay, update_of_ne (Ne.symm hyz), hz, List.length_nil,
        Nat.zero_add]; exact hs a,
      ⟨false, by rw [hs₁, update_of_ne hcy, hc]; rfl⟩⟩
  rw [hfold (s a) s₁ false (by rw [hs₁, update_of_ne hay])
    (by rw [hs₁, update_of_ne hcy, hc]; rfl)] at hloop
  have hs₁y : s₁ y = s b := by rw [hs₁, update_self]
  have hs₁z : s₁ z = [] := by rw [hs₁, update_of_ne (Ne.symm hyz), hz]
  have hdrop : (s b).drop (s a).length = [] := by rw [hlen]; simp
  rw [hs₁y, hs₁z, List.append_nil, hdrop] at hloop
  set s₂ := update (update (update (update s₁ a []) y []) z
    (addAux false (s a) (s b)).reverse) cy (cyOf (addC false (s a) (s b))) with hs₂
  have hlA := length_addAux false (s a) (s b)
  have hs₂z : s₂ z = (addAux false (s a) (s b)).reverse := by
    rw [hs₂, update_of_ne (Ne.symm hcz), update_self]
  have hs₂a : s₂ a = [] := by
    rw [hs₂, update_of_ne hac, update_of_ne haz, update_of_ne hay, update_self]
  have hb₂ : Bd L s₂ := by
    intro x
    by_cases hx1 : x = cy
    · rw [hx1, hs₂, update_self]; unfold cyOf; split <;> simp; omega
    · rw [hs₂, update_of_ne hx1]
      by_cases hx2 : x = z
      · rw [hx2, update_self, List.length_reverse, hlA]; exact hs a
      · rw [update_of_ne hx2]
        by_cases hx3 : x = y
        · rw [hx3, update_self]; simp
        · rw [update_of_ne hx3]
          by_cases hx4 : x = a
          · rw [hx4, update_self]; simp
          · rw [update_of_ne hx4, hs₁, update_of_ne hx3]; exact hs x
  have hb₃ : Bd L (update (update s₂ z []) a ((s₂ z).reverse ++ s₂ a)) := by
    intro x
    by_cases hx1 : x = a
    · rw [hx1, update_self, hs₂z, hs₂a]
      simp only [List.append_nil, List.length_reverse, hlA]; exact hs a
    · rw [update_of_ne hx1]
      by_cases hx2 : x = z
      · rw [hx2, update_self]; simp
      · rw [update_of_ne hx2]; exact hb₂ x
  have h3 := exec_mv (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := s₂) (Ne.symm haz)
    (by omega)
    (fun x => le_trans (hb₂ x) (by omega)) (fun x => le_trans (hb₃ x) (by omega))
  have h4 := exec_clr (body := body) (Ret := Ret) (B := B) (n := n)
    (s := update (update s₂ z []) a ((s₂ z).reverse ++ s₂ a)) cy (by omega)
    (fun x => le_trans (hb₃ x) (by omega))
  refine .seq h1 (.seq hloop (.seq h3 (h4.cast ?_)))
  rw [hs₂, hs₁]
  simp only [update_self, update_of_ne hac, update_of_ne haz, update_of_ne (Ne.symm hcz),
    List.reverse_reverse, List.append_nil, update_of_ne hay]
  regs_eq

/-! ### Comparison and maximum -/

-- **One step of the comparison.** `geStep f x none = f` and `geStep f x (some y) = if x = y then f
-- else x`: a differing bit decides the comparison.
def geStep (f x : Bool) : Option Bool → Bool
  | none => f
  | some y => bif x == y then f else x

-- **Comparison of bit lists.** `geAux f [] ys = f` and `geAux f (x :: xs) ys = geAux (geStep f x
-- ys.head?) xs ys.tail`: on numerals of equal width, least significant bit first, the most
-- significant differing bit decides.
def geAux : Bool → List Bool → List Bool → Bool
  | f, [], _ => f
  | f, x :: xs, ys => geAux (geStep f x ys.head?) xs ys.tail

-- **The comparison on numerals.** If $a, b < 2^w$, then `geAux f (bin w a) (bin w b)` is $f$ when
-- $a = b$ and `decide (b < a)` otherwise.
theorem geAux_bin : ∀ (w a b : ℕ) (f : Bool), a < 2 ^ w → b < 2 ^ w →
    geAux f (bin w a) (bin w b) = if a = b then f else decide (b < a)
  | 0, a, b, f, ha, hb => by
    have : a = 0 := by simpa using ha
    have : b = 0 := by simpa using hb
    subst_vars; rfl
  | w + 1, a, b, f, ha, hb => by
    have ha' : a / 2 < 2 ^ w := by rw [pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ w := by rw [pow_succ] at hb; omega
    simp only [bitsOfNat, geAux, List.head?_cons, List.tail_cons]
    rw [geAux_bin w _ _ _ ha' hb']
    rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;>
    simp only [h1, h2, geStep] <;> by_cases hq : a / 2 = b / 2 <;>
    simp only [hq, ite_true, ite_false] <;> split_ifs <;> simp_all <;> omega

-- **Setting a flag.** `setG g v` replaces the top bit of $g$ by $v$.
def setG (g : R) (v : Bool) : Cmd R J P := .pop g ;; .push g v

-- **One step of the comparison loop.**
def geBody (y1 y2 g : R) : Cmd R J P :=
  .ifh y1 .skip (.pop y1 ;; .ifh y2 .skip (.pop y2) (.pop y2 ;; setG g false))
    (.pop y1 ;; .ifh y2 .skip (.pop y2 ;; setG g true) (.pop y2))

-- **Comparison.** `geB a b g y1 y2 t` pushes onto $g$ the bit `geAux true a b`, with $y_1$, $y_2$
-- and $t$ as empty scratch registers.
def geB (a b g y1 y2 t : R) : Cmd R J P :=
  cp a y1 t ;; cp b y2 t ;; .push g true ;; .whl y1 true true (geBody y1 y2 g) ;; clr y2

-- **Effect of `geB`.** If $a, b, g, y_1, y_2, t$ satisfy the listed distinctness hypotheses, $s(g)
-- = s(y_1) = s(y_2) = s(t) = [\,]$, $n + 8 \le B$, $L + 4 \le B$, $1 \le L$ and every register of
-- $s$ has length at most $L$, then `geB a b g y1 y2 t` runs from $s$ to $s[g \mapsto
-- [\mathrm{geAux}(\mathrm{true}, s(a), s(b))]]$ at depth $n$.
theorem exec_geB {n L : ℕ} {s : Regs R} {a b g y1 y2 t : R} (_hag : a ≠ g) (ha1 : a ≠ y1)
    (_ha2 : a ≠ y2) (hat : a ≠ t) (_hbg : b ≠ g) (hb1 : b ≠ y1) (hb2 : b ≠ y2) (hbt : b ≠ t)
    (hg1 : g ≠ y1) (hg2 : g ≠ y2) (_hgt : g ≠ t) (h12 : y1 ≠ y2) (h1t : y1 ≠ t) (h2t : y2 ≠ t)
    (hg : s g = []) (hy1 : s y1 = []) (hy2 : s y2 = []) (ht : s t = [])
    (hn : n + 8 ≤ B) (hL : L + 4 ≤ B) (h1L : 1 ≤ L) (hs : Bd L s) :
    Exec body Ret B n (geB a b g y1 y2 t) s (update s g [geAux true (s a) (s b)]) := by
  have hrun : ∀ (e : Bool) es u (f : Bool), u y1 = e :: es → u g = [f] →
      run1 (geBody (J := J) (P := P) y1 y2 g) u =
        update (update (update u y1 es) y2 (u y2).tail) g [geStep f e (u y2).head?] := by
    intro e es u f hu hf
    cases e <;> rcases hb : u y2 with _ | ⟨_ | _, bs⟩ <;>
      simp only [geBody, setG, run1, hu, List.head?_cons, List.tail_cons,
          update_of_ne (Ne.symm h12), hb, List.head?_nil, List.tail_nil, geStep, BEq.rfl,
          cond_eq_ite, ↓reduceIte, eq_update_self_iff, update_of_ne hg2, update_of_ne hg1, hf,
          update_self, update_idem, beq_true, Bool.false_eq_true, beq_false, Bool.not_true] <;>
        regs_eq
  have hfold : ∀ es u (f : Bool), u y1 = es → u g = [f] →
      es.foldl (fun u _ => run1 (geBody (J := J) (P := P) y1 y2 g) u) u =
        update (update (update u y1 []) y2 ((u y2).drop es.length)) g [geAux f es (u y2)] := by
    intro es
    induction es with
    | nil =>
      intro u f hu hf
      simp only [List.foldl_nil, List.length_nil, List.drop_zero, geAux]
      regs_eq
    | cons e es ih =>
      intro u f hu hf
      rw [List.foldl_cons, hrun e es u f hu hf,
        ih _ _ (by rw [update_of_ne (Ne.symm hg1), update_of_ne h12, update_self])
          (by rw [update_self])]
      simp only [update_of_ne (Ne.symm hg2), update_self, drop_tail',
        geAux, List.length_cons]
      regs_eq
  -- the two copies and the flag
  set s₁ := update s y1 (s a) with hs₁
  have hb₁ : Bd L s₁ := hs.update y1 (hs a)
  have h1 := exec_cp (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := s) ha1 hat h1t ht
    (by omega) (fun x => le_trans (hs x) (by omega))
    (by rw [hy1, List.append_nil]; exact fun x => le_trans (hb₁ x) (by omega))
  rw [hy1, List.append_nil] at h1
  set s₂ := update s₁ y2 (s b) with hs₂
  have hb₂ : Bd L s₂ := hb₁.update y2 (hs b)
  have h2 := exec_cp (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := s₁) hb2 hbt h2t
    (by rw [hs₁, update_of_ne (Ne.symm h1t), ht]) (by omega) (fun x => le_trans (hb₁ x) (by omega))
    (by
      rw [hs₁, update_of_ne (Ne.symm h12), hy2, List.append_nil, update_of_ne hb1]
      exact fun x => le_trans (hb₂ x) (by omega))
  rw [hs₁, update_of_ne (Ne.symm h12), hy2, List.append_nil, update_of_ne hb1, ← hs₁] at h2
  set s₃ := update s₂ g [true] with hs₃
  have hb₃ : Bd L s₃ := hb₂.update g (by simpa using h1L)
  have h3 := exec_push (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := s₂) g true
    (by omega) (by
      rw [hs₂, update_of_ne hg2, hs₁, update_of_ne hg1, hg]
      exact fun x => le_trans (hb₃ x) (by omega))
  rw [hs₂, update_of_ne hg2, hs₁, update_of_ne hg1, hg, ← hs₁, ← hs₂] at h3
  have hs₃y1 : s₃ y1 = s a := by
    rw [hs₃, update_of_ne (Ne.symm hg1), hs₂, update_of_ne h12, hs₁, update_self]
  have hs₃y2 : s₃ y2 = s b := by rw [hs₃, update_of_ne (Ne.symm hg2), hs₂, update_self]
  have hs₃g : s₃ g = [true] := by rw [hs₃, update_self]
  have hloop := exec_whl_lf (body := body) (Ret := Ret) (B := B) (n := n + 1) (L := L) (a := y1)
    (onF := true) (onT := true) (c := geBody y1 y2 g)
    (by simp [LoopFree, geBody, setG]) (by simp [geBody, setG, dep]; omega)
    (by simp [geBody, setG, pc]; omega)
    (fun es => es) (fun es => by rcases es with _ | ⟨_ | _, _⟩ <;> rfl)
    (fun u => Bd L u ∧ ∃ f, u g = [f]) (fun u h => h.1)
    (fun e es u hu hi => by
      obtain ⟨f, hf⟩ := hi.2
      rw [hrun e es u f hu hf]
      refine ⟨by rw [update_of_ne (Ne.symm hg1), update_of_ne h12, update_self], fun x => ?_,
        ⟨_, update_self _ _ _⟩⟩
      by_cases hx1 : x = g
      · rw [hx1, update_self]; simpa using h1L
      · rw [update_of_ne hx1]
        by_cases hx2 : x = y2
        · rw [hx2, update_self]; have := hi.1 y2; simp at this ⊢; omega
        · rw [update_of_ne hx2]
          by_cases hx3 : x = y1
          · rw [hx3, update_self]; have := hi.1 y1; rw [hu] at this; simp at this ⊢; omega
          · rw [update_of_ne hx3]; exact hi.1 x)
    (s a) s₃ hs₃y1 ⟨hb₃, ⟨true, hs₃g⟩⟩
  rw [hfold (s a) s₃ true hs₃y1 hs₃g, hs₃y2] at hloop
  have hb₄ : Bd L (update (update (update s₃ y1 []) y2 ((s b).drop (s a).length)) g
      [geAux true (s a) (s b)]) := by
    intro x
    by_cases hx1 : x = g
    · rw [hx1, update_self]; simpa using h1L
    · rw [update_of_ne hx1]
      by_cases hx2 : x = y2
      · rw [hx2, update_self]; have := hs b; simp; omega
      · rw [update_of_ne hx2]
        by_cases hx3 : x = y1
        · rw [hx3, update_self]; simp
        · rw [update_of_ne hx3]; exact hb₃ x
  have h4 := exec_clr (body := body) (Ret := Ret) (B := B) (n := n) y2 (by omega)
    (fun x => le_trans (hb₄ x) (by omega))
  refine .seq h1 (.seq h2 (.seq h3 (.seq hloop (h4.cast ?_))))
  rw [hs₃, hs₂, hs₁]
  regs_eq

-- **Maximum.** `maxB a b g y1 y2 t` replaces $a$ by $b$ when `geAux true a b` fails, with $g$,
-- $y_1$, $y_2$ and $t$ as empty scratch registers.
def maxB (a b g y1 y2 t : R) : Cmd R J P :=
  geB a b g y1 y2 t ;; .ifh g .skip (clr a ;; cp b a t) .skip ;; clr g

-- **Effect of `maxB`.** If $a, b, g, y_1, y_2, t$ are distinct, $s(g) = s(y_1) = s(y_2) = s(t) =
-- [\,]$, $n + 10 \le B$, $L + 4 \le B$, $1 \le L$ and every register of $s$ has length at most $L$,
-- then `maxB a b g y1 y2 t` runs from $s$ to the state with $a$ replaced by $s(a)$ if `geAux true
-- (s a) (s b)` holds and by $s(b)$ otherwise, at depth $n$.
theorem exec_maxB {n L : ℕ} {s : Regs R} {a b g y1 y2 t : R} (hab : a ≠ b) (hag : a ≠ g)
    (ha1 : a ≠ y1) (ha2 : a ≠ y2) (hat : a ≠ t) (hbg : b ≠ g) (hb1 : b ≠ y1) (hb2 : b ≠ y2)
    (hbt : b ≠ t) (hg1 : g ≠ y1) (hg2 : g ≠ y2) (hgt : g ≠ t) (h12 : y1 ≠ y2) (h1t : y1 ≠ t)
    (h2t : y2 ≠ t) (hg : s g = []) (hy1 : s y1 = []) (hy2 : s y2 = []) (ht : s t = [])
    (hn : n + 10 ≤ B) (hL : L + 4 ≤ B) (h1L : 1 ≤ L) (hs : Bd L s) :
    Exec body Ret B n (maxB a b g y1 y2 t) s
      (update s a (bif geAux true (s a) (s b) then s a else s b)) := by
  have h1 := exec_geB (body := body) (Ret := Ret) (B := B) (n := n + 1) hag ha1 ha2 hat hbg hb1
    hb2 hbt hg1 hg2 hgt h12 h1t h2t hg hy1 hy2 ht (by omega) hL h1L hs
  have hb₁ : Bd L (update s g [geAux true (s a) (s b)]) := hs.update g (by simpa using h1L)
  have h2 : ∀ v : Bool, geAux true (s a) (s b) = v →
      Exec body Ret B (n + 1) (.ifh g .skip (clr a ;; cp b a t) .skip)
        (update s g [geAux true (s a) (s b)])
        (update (update s g [geAux true (s a) (s b)]) a (bif v then s a else s b)) := by
    intro v hv
    refine .ifh ?_
    have hh : ((update s g [geAux true (s a) (s b)]) g).head? = some v := by
      rw [update_self, hv]; rfl
    rw [hh]
    cases v
    · change Exec body Ret B (n + 1) (clr a ;; cp b a t) _ _
      have hc1 := exec_clr (body := body) (Ret := Ret) (B := B) (n := n + 2)
        (s := update s g [geAux true (s a) (s b)]) a (by omega)
        (fun x => le_trans (hb₁ x) (by omega))
      have hc2 := exec_cp (body := body) (Ret := Ret) (B := B) (n := n + 1)
        (s := update (update s g [geAux true (s a) (s b)]) a []) (Ne.symm hab) hbt hat
        (by rw [update_of_ne (Ne.symm hat), update_of_ne (Ne.symm hgt), ht]) (by omega)
        (fun x => le_trans ((hb₁.update a (by simp)) x) (by omega))
        (fun x => by
          rw [update_idem, update_of_ne (Ne.symm hab), update_of_ne hbg, update_self,
            List.append_nil]
          exact le_trans ((hb₁.update a (hs b)) x) (by omega))
      refine .seq hc1 (hc2.cast ?_)
      rw [update_idem, update_of_ne (Ne.symm hab), update_of_ne hbg, update_self,
        List.append_nil]
      rfl
    · change Exec body Ret B (n + 1) .skip _ _
      rw [show (bif true then s a else s b) = s a from rfl,
        (update_eq_self_iff (f := update s g [geAux true (s a) (s b)]) (a := a)
          (b := s a)).2 (by rw [update_of_ne hag])]
      exact exec_skip (body := body) (Ret := Ret) (B := B) (n := n + 1) (by omega)
        (fun x => le_trans (hb₁ x) (by omega))
  have h3 := exec_clr (body := body) (Ret := Ret) (B := B) (n := n)
    (s := update (update s g [geAux true (s a) (s b)]) a
      (bif geAux true (s a) (s b) then s a else s b)) g (by omega)
    (fun x => le_trans ((hb₁.update a (by cases geAux true (s a) (s b) <;> simp [hs a, hs b])) x)
      (by omega))
  refine .seq h1 (.seq (h2 _ rfl) (h3.cast ?_))
  regs_eq

/-! ### Unary arithmetic -/

-- **Unary multiplication.** `mulU b acc y z` replaces $acc$ by $|acc|$ copies of $b$ (for unary
-- $b$, the unary product), with $y$ and $z$ as empty scratch registers.
def mulU (b acc y z : R) : Cmd R J P := mv acc y ;; .whl y true true (.pop y ;; cp b acc z)

private theorem exec_mulU {n L k : ℕ} {s : Regs R} {b acc y z : R} (hba : b ≠ acc) (hby : b ≠ y)
    (hbz : b ≠ z) (hay : acc ≠ y) (haz : acc ≠ z) (hyz : y ≠ z) (hb : s b = List.replicate k true)
    (_hacc : ∀ x ∈ s acc, x = true) (hy : s y = []) (hz : s z = []) (hn : n + 8 ≤ B)
    (hL : L ≤ B) (hs : Bd L s) (hs' : (s acc).length * k ≤ L) :
    Exec body Ret B n (mulU b acc y z) s
      (update s acc (List.replicate ((s acc).length * k) true)) := by
  set s₁ := update (update s acc []) y ((s acc).reverse ++ s y) with hs₁
  have hb₁ : Bd L s₁ := (hs.update acc (by simp)).update y
    (by rw [hy, List.append_nil, List.length_reverse]; exact hs acc)
  have h1 := exec_mv (body := body) (Ret := Ret) (B := B) (n := n + 1) hay (by omega)
    (fun x => le_trans (hs x) (by omega)) (fun x => le_trans (hb₁ x) (by omega))
  let F : Bool → Regs R → Regs R := fun _ u => update (update u y (u y).tail) acc (u b ++ u acc)
  let Inv : Regs R → Prop := fun u => u b = s b ∧ u z = [] ∧ Bd L u ∧
    (u acc).length + (u y).length * k ≤ L ∧ ∃ j, u acc = List.replicate j true
  have hloop := exec_whl_items (body := body) (Ret := Ret) (B := B) (n := n) (a := y)
    (onF := true) (onT := true) (c := .pop y ;; cp b acc z) (fun es => es)
    (fun es => by rcases es with _ | ⟨_ | _, _⟩ <;> rfl) F Inv
    (fun e es u hu hi => by
      obtain ⟨hub, huz, hBd, hlen, j, hj⟩ := hi
      have hpop := exec_pop (body := body) (Ret := Ret) (B := B) (n := n + 2) (s := u) y
        (by omega) (fun x => le_trans (hBd x) (by omega))
      rw [hu, List.tail_cons] at hpop
      have hlen' : (u acc).length + k ≤ L := by
        rw [hu, List.length_cons, Nat.succ_mul] at hlen; omega
      have hcp := exec_cp (body := body) (Ret := Ret) (B := B) (n := n + 1)
        (s := update u y es) hba hbz haz (by rw [update_of_ne (Ne.symm hyz), huz]) (by omega)
        (fun x => le_trans ((hBd.update y (by have := hBd y; rw [hu] at this; simp at this; omega))
          x) (by omega))
        (fun x => by
          by_cases hx : x = acc
          · rw [hx, update_self, update_of_ne hby, update_of_ne hay, List.length_append, hub, hb,
              List.length_replicate]; omega
          · rw [update_of_ne hx]
            by_cases hx' : x = y
            · rw [hx', update_self]; have := hBd y; rw [hu] at this; simp at this; omega
            · rw [update_of_ne hx']; exact le_trans (hBd x) (by omega))
      refine ⟨.seq hpop (hcp.cast ?_), ?_, ?_⟩
      · simp only [F, hu, List.tail_cons, update_of_ne hay, update_of_ne hby]
      · simp only [F, update_of_ne (Ne.symm hay), update_self, hu, List.tail_cons]
      · refine ⟨by simp only [F, update_of_ne hba, update_of_ne hby, hub],
          by simp only [F, update_of_ne (Ne.symm haz), update_of_ne (Ne.symm hyz), huz],
          fun x => ?_, ?_, ⟨k + j, ?_⟩⟩
        · by_cases hx : x = acc
          · simp only [F, hx, update_self, List.length_append, hub, hb, List.length_replicate]
            omega
          · simp only [F, update_of_ne hx]
            by_cases hx' : x = y
            · rw [hx', update_self, hu]; have := hBd y; rw [hu] at this; simp at this ⊢; omega
            · rw [update_of_ne hx']; exact hBd x
        · simp only [F, update_self, update_of_ne (Ne.symm hay), hu, List.tail_cons,
            List.length_append, hub, hb, List.length_replicate]
          rw [hu, List.length_cons, Nat.succ_mul] at hlen; omega
        · simp only [F, update_self, hub, hb, hj, List.replicate_add])
    (fun u _ hi => ⟨by omega, fun x => le_trans (hi.2.2.1 x) hL⟩)
  have hfold : ∀ es u j, u y = es → u acc = List.replicate j true → u b = s b →
      es.foldl (fun u e => F e u) u =
        update (update u y []) acc (List.replicate (es.length * k + j) true) := by
    intro es
    induction es with
    | nil =>
      intro u j hu hj _
      simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.zero_add]
      rw [← hj]; regs_eq
    | cons e es ih =>
      intro u j hu hj hub
      rw [List.foldl_cons, ih _ (k + j) (by simp only [F, update_of_ne (Ne.symm hay), update_self,
        hu, List.tail_cons]) (by simp only [F, update_self, hub, hb, hj,
        List.replicate_add]) (by simp only [F, update_of_ne hba, update_of_ne hby, hub])]
      simp only [F, List.length_cons, Nat.succ_mul]
      have : es.length * k + k + j = es.length * k + (k + j) := by omega
      rw [this]
      regs_eq
  have hs₁y : s₁ y = (s acc).reverse := by rw [hs₁, update_self, hy, List.append_nil]
  have hs₁acc : s₁ acc = List.replicate 0 true := by
    rw [hs₁, update_of_ne hay, update_self]; rfl
  have hs₁b : s₁ b = s b := by rw [hs₁, update_of_ne hby, update_of_ne hba]
  have h2 := hloop (s acc).reverse s₁ hs₁y ⟨hs₁b, by rw [hs₁, update_of_ne (Ne.symm hyz),
    update_of_ne (Ne.symm haz), hz], hb₁, by
      rw [hs₁acc, hs₁y, List.length_replicate, List.length_reverse]; omega, ⟨0, hs₁acc⟩⟩
  rw [hfold _ s₁ 0 hs₁y hs₁acc hs₁b, List.length_reverse, Nat.add_zero] at h2
  refine .seq h1 (h2.cast ?_)
  rw [hs₁]
  regs_eq

-- **Pushing ones.** `pushN r c` pushes $c$ copies of `true` onto $r$.
def pushN (r : R) : ℕ → Cmd R J P
  | 0 => .skip
  | c + 1 => .push r true ;; pushN r c

private theorem exec_pushN {n : ℕ} (r : R) (hn : n + 1 ≤ B) : ∀ (c : ℕ) (s : Regs R),
    Bd B (update s r (List.replicate c true ++ s r)) →
      Exec body Ret B n (pushN r c) s (update s r (List.replicate c true ++ s r))
  | 0, s, h => by
    simp only [List.replicate_zero, List.nil_append, update_eq_self] at h ⊢
    exact exec_skip (by omega) h
  | c + 1, s, h => by
    have e : update (update s r (true :: s r)) r (List.replicate c true ++
        update s r (true :: s r) r) = update s r (List.replicate (c + 1) true ++ s r) := by
      rw [update_idem, update_self, List.replicate_succ', List.append_assoc]; rfl
    have h1 := exec_push (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := s) r true hn
      (fun x => by
        by_cases hx : x = r
        · rw [hx, update_self]; have := h r; simp at this ⊢; omega
        · rw [update_of_ne hx]; have := h x; rwa [update_of_ne hx] at this)
    have h2 := exec_pushN r hn c _ (by rw [e]; exact h)
    rw [e] at h2
    exact .seq h1 h2

-- **Horner evaluation in unary.** `hornerC nn acc y z cs` runs, for each coefficient $c$ of $cs$ in
-- order, $acc \leftarrow acc \cdot |nn| + c$ on unary registers, with $y$ and $z$ as empty scratch
-- registers.
def hornerC (nn acc y z : R) : List ℕ → Cmd R J P
  | [] => .skip
  | c :: cs => mulU nn acc y z ;; pushN acc c ;; hornerC nn acc y z cs

-- **Effect of `hornerC`.** If $nn, acc, y, z$ are distinct, $n + 10 \le B$, $L \le B$, $s(nn) =
-- 1^m$, $s(acc) = 1^v$, $s(y) = s(z) = [\,]$, every register of $s$ has length at most $L$ and $(v
-- + \sum cs) \cdot (m + 1)^{|cs|} \le L$, then `hornerC nn acc y z cs` runs from $s$ to $s[acc
-- \mapsto 1^{h}]$ at depth $n$, where $h$ folds $A \mapsto A \cdot m + a$ over $cs$ from $v$.
theorem exec_horner {n L m : ℕ} {nn acc y z : R} (hna : nn ≠ acc) (hny : nn ≠ y) (hnz : nn ≠ z)
    (hay : acc ≠ y) (haz : acc ≠ z) (hyz : y ≠ z) (hn : n + 10 ≤ B) (hL : L ≤ B) :
    ∀ (cs : List ℕ) (v : ℕ) (s : Regs R), s nn = List.replicate m true →
      s acc = List.replicate v true → s y = [] → s z = [] → Bd L s →
      (v + cs.sum) * (m + 1) ^ cs.length ≤ L →
      Exec body Ret B n (hornerC nn acc y z cs) s
        (update s acc (List.replicate (cs.foldl (fun A a => A * m + a) v) true))
  | [], v, s, _, hacc, _, _, hs, _ => by
    simp only [hornerC, List.foldl_nil]
    rw [← hacc, update_eq_self]
    exact exec_skip (by omega) (fun r => le_trans (hs r) hL)
  | c :: cs, v, s, hnn, hacc, hy, hz, hs, hb => by
    have hP : 1 ≤ (m + 1) ^ cs.length := Nat.one_le_pow _ _ (by omega)
    have h1 : v * m + c + cs.sum ≤ (v + (c + cs.sum)) * (m + 1) := by
      rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul]; omega
    have h2 : (v * m + c + cs.sum) * (m + 1) ^ cs.length ≤ L := by
      refine le_trans (Nat.mul_le_mul_right _ h1) (le_trans (le_of_eq ?_) hb)
      simp only [List.sum_cons, List.length_cons, pow_succ]; ring
    have h3 : v * m + c ≤ L := by
      have := Nat.le_mul_of_pos_right (v * m + c + cs.sum) hP; omega
    have hm1 := exec_mulU (body := body) (Ret := Ret) (B := B) (n := n + 1) (L := L) (k := m)
      hna hny hnz hay haz hyz hnn (by rw [hacc]; intro x hx; exact (List.mem_replicate.1 hx).2)
      hy hz (by omega) hL hs (by rw [hacc, List.length_replicate]; omega)
    rw [hacc, List.length_replicate] at hm1
    set s₁ := update s acc (List.replicate (v * m) true) with hs₁
    have hp := exec_pushN (body := body) (Ret := Ret) (B := B) (n := n + 1) acc (by omega) c s₁
      (fun r => by
        by_cases hr : r = acc
        · rw [hr, update_self, hs₁, update_self]; simp; omega
        · rw [update_of_ne hr, hs₁, update_of_ne hr]; exact le_trans (hs r) hL)
    have e : update s₁ acc (List.replicate c true ++ s₁ acc) =
        update s acc (List.replicate (v * m + c) true) := by
      rw [hs₁, update_self, update_idem, ← List.replicate_add, Nat.add_comm c]
    rw [e] at hp
    have ih := exec_horner hna hny hnz hay haz hyz hn hL cs (v * m + c)
      (update s acc (List.replicate (v * m + c) true)) (by rw [update_of_ne hna, hnn])
      (update_self _ _ _) (by rw [update_of_ne (Ne.symm hay), hy])
      (by rw [update_of_ne (Ne.symm haz), hz]) (hs.update acc (by simpa using h3)) h2
    rw [update_idem] at ih
    exact .seq hm1 (.seq hp ih)

-- **Pushing a reversed encoded block.** `pushEnc a w y` pushes onto $w$ the reverse of the
-- self-delimiting form of the encoding of $a$, with $y$ as an empty scratch register: $w \leftarrow
-- \mathrm{rev}(\mathrm{delimit}(\mathrm{encSnd}(a))) \mathbin{+\!\!+} w$.
def pushEnc (a w y : R) : Cmd R J P :=
  .whl a true true (popPush a [(w, some true), (w, some true), (w, some true), (w, none),
    (w, some true), (w, some false), (y, none)]) ;; .push w false ;; mv y a

-- **Effect of `pushEnc`.** If $a, w, y$ are distinct, $s(y) = [\,]$, $n + 5 \le B$, and every
-- register of $s$ and of the final state has length at most $B$, then `pushEnc a w y` runs from $s$
-- to $s[w \mapsto \mathrm{rev}(\mathrm{delimit}(\mathrm{encSnd}(s(a)))) ++ s(w)]$ at depth $n$.
theorem exec_pushEnc {n : ℕ} {s : Regs R} {a w y : R} (haw : a ≠ w) (hay : a ≠ y) (hwy : w ≠ y)
    (hy : s y = []) (hn : n + 5 ≤ B) (hs : Bd B s)
    (hs' : Bd B (update s w ((delimit (encSnd (s a))).reverse ++ s w))) :
    Exec body Ret B n (pushEnc a w y) s
      (update s w ((delimit (encSnd (s a))).reverse ++ s w)) := by
  have hwlen : ((delimit (encSnd (s a))).reverse ++ s w).length ≤ B := by
    have := hs' w; rwa [update_self] at this
  have e1 : ppl a [(w, some true), (w, some true), (w, some true), (w, none), (w, some true),
      (w, some false), (y, none)] (s a) s =
      update (update (update s a []) w (((s a).flatMap fun c =>
        [true, true, true, c, true, false]).reverse ++ s w)) y (s a).reverse := by
    funext r
    by_cases hr : r = a
    · subst hr; simp [ppl, update_of_ne hay, update_of_ne haw]
    · by_cases hr' : r = w
      · rw [hr']
        simp [ppl, Ne.symm haw, pushedOn_cons_self, pushedOn_cons_ne (Ne.symm hwy), pushedOn_nil',
          update_of_ne hwy]
      · by_cases hr'' : r = y
        · rw [hr'']
          simp [ppl, Ne.symm hay, pushedOn_cons_self, pushedOn_cons_ne hwy, pushedOn_nil', hy
]
        · simp [ppl, hr, hr', hr'', pushedOn_cons_ne (Ne.symm hr'), pushedOn_cons_ne (Ne.symm hr''),
            pushedOn_nil', flatMap_nil_fun]
  have hlenw : (((s a).flatMap fun c => [true, true, true, c, true, false]).reverse ++
      s w).length + 1 ≤ B := by
    rw [delimit_encSnd] at hwlen; simp at hwlen ⊢; omega
  have hb₁ : Bd B (update (update (update s a []) w (((s a).flatMap fun c =>
      [true, true, true, c, true, false]).reverse ++ s w)) y (s a).reverse) :=
    ((hs.update a (by simp)).update w (by omega)).update y (by simpa using hs a)
  have h1 := exec_ppLoop (body := body) (Ret := Ret) (B := B) (n := n + 1) (a := a)
    (ps := [(w, some true), (w, some true), (w, some true), (w, none), (w, some true),
      (w, some false), (y, none)]) (by simp [Ne.symm haw, Ne.symm hay]) (by omega) (s a) s rfl hs
    (by rw [e1]; exact hb₁)
  rw [e1] at h1
  set s₁ := update (update (update s a []) w (((s a).flatMap fun c =>
    [true, true, true, c, true, false]).reverse ++ s w)) y (s a).reverse with hs₁
  have hs₁w : s₁ w = ((s a).flatMap fun c => [true, true, true, c, true, false]).reverse ++ s w :=
    by rw [hs₁, update_of_ne hwy, update_self]
  have hb₂ : Bd B (update s₁ w (false :: s₁ w)) := hb₁.update w (by rw [hs₁w]; simpa using hlenw)
  have h2 := exec_push (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := s₁) w false
    (by omega) hb₂
  have e3 : update (update (update s₁ w (false :: s₁ w)) y [])
      a ((update s₁ w (false :: s₁ w) y).reverse ++ update s₁ w (false :: s₁ w) a) =
      update s w ((delimit (encSnd (s a))).reverse ++ s w) := by
    rw [hs₁, delimit_encSnd]
    simp only [update_self, update_of_ne hwy, update_of_ne (Ne.symm hwy), update_of_ne hay,
      update_of_ne haw, List.reverse_reverse, List.append_nil, List.reverse_append,
      List.reverse_singleton, List.cons_append]
    regs_eq
  have h3 := exec_mv (body := body) (Ret := Ret) (B := B) (n := n)
    (s := update s₁ w (false :: s₁ w))
    (Ne.symm hay) (by omega) hb₂ (by rw [e3]; exact hs')
  rw [e3] at h3
  exact .seq h1 (.seq h2 h3)

-- **Moving blocks.** `moveBlocks t t2 e y` moves the self-delimiting blocks of $t$ one by one onto
-- $t_2$, with $e$ and $y$ as empty scratch registers: if $t$ holds the blocks of $es$ then $t
-- \leftarrow []$ and $t_2$ receives the blocks of $\mathrm{rev}(es)$ in front.
def moveBlocks (t t2 e y : R) : Cmd R J P := .whl t true true (popBlk t e y ;; pushBlk e t2 y)

-- **Effect of `moveBlocks`.** If $t, t_2, e, y$ are distinct, $n + 8 \le B$, $L + 2 \le B$, $s(t)$
-- holds the blocks of $es$, $s(e) = s(y) = [\,]$, every register of $s$ has length at most $L$ and
-- $|s(t)| + |s(t_2)| \le L$, then `moveBlocks t t2 e y` runs from $s$ to $s[t \mapsto [\,], t_2
-- \mapsto \text{blocks of } \mathrm{rev}(es) ++ s(t_2)]$ at depth $n$.
theorem exec_moveBlocks {n L : ℕ} {t t2 e y : R} (ht2 : t ≠ t2) (hte : t ≠ e) (hty : t ≠ y)
    (h2e : t2 ≠ e) (h2y : t2 ≠ y) (hey : e ≠ y) (hn : n + 8 ≤ B) (hL : L + 2 ≤ B) :
    ∀ (es : List (List Bool)) (s : Regs R), s t = (es.map delimit).flatten → s e = [] →
      s y = [] → Bd L s → (s t).length + (s t2).length ≤ L →
      Exec body Ret B n (moveBlocks t t2 e y) s
        (update (update s t []) t2 ((es.reverse.map delimit).flatten ++ s t2))
  | [], s, hs, _, _, hb, _ => by
    refine (Exec.whlF (by rw [hs]; rfl) ⟨by omega, fun r => le_trans (hb r) (by omega)⟩).cast ?_
    simp only [List.reverse_nil, List.map_nil, List.flatten_nil, List.nil_append] at hs ⊢
    rw [← hs, update_eq_self, update_eq_self]
  | es0 :: es, s, hs, he, hy, hb, hlen => by
    have hs' : s t = delimit es0 ++ (es.map delimit).flatten := by simpa using hs
    have hd0 : es0.length ≤ (delimit es0).length := by simp; omega
    have hlen0 : (delimit es0).length + ((es.map delimit).flatten).length + (s t2).length ≤ L := by
      rw [hs'] at hlen; simpa using hlen
    set s₁ := update (update s t ((es.map delimit).flatten)) e es0 with hs₁
    have hb₁ : Bd L s₁ := (hb.update t (by omega)).update e (by omega)
    have hp := exec_popBlk (body := body) (Ret := Ret) (B := B) (n := n + 2) (L := L) hte hty hey
      hs' hy (by omega) hL hb (by rw [he, List.append_nil]; exact hb₁)
    rw [he, List.append_nil] at hp
    have hs₁e : s₁ e = es0 := by rw [hs₁, update_self]
    have hs₁t2 : s₁ t2 = s t2 := by rw [hs₁, update_of_ne h2e, update_of_ne (Ne.symm ht2)]
    have hs₁y : s₁ y = [] := by
      rw [hs₁, update_of_ne (Ne.symm hey), update_of_ne (Ne.symm hty), hy]
    set s₂ := update (update s₁ e []) t2 (delimit (s₁ e) ++ s₁ t2) with hs₂
    have hb₂ : Bd L s₂ := (hb₁.update e (by simp)).update t2
      (by rw [hs₁e, hs₁t2, List.length_append]; omega)
    have hpb := exec_pushBlk (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := s₁)
      (Ne.symm h2e) hey h2y hs₁y (by omega) (hb₁.mono (by omega)) (hb₂.mono (by omega))
    have hs₂t : s₂ t = (es.map delimit).flatten := by
      rw [hs₂, update_of_ne ht2, update_of_ne hte, hs₁, update_of_ne hte, update_self]
    have hs₂t2 : s₂ t2 = delimit es0 ++ s t2 := by rw [hs₂, update_self, hs₁e, hs₁t2]
    have ih := exec_moveBlocks ht2 hte hty h2e h2y hey hn hL es s₂ hs₂t
      (by rw [hs₂, update_of_ne (Ne.symm h2e), update_self])
      (by rw [hs₂, update_of_ne (Ne.symm h2y), update_of_ne (Ne.symm hey), hs₁y])
      hb₂
      (by rw [hs₂t, hs₂t2, List.length_append]; omega)
    refine .whlT (by rw [hs']; cases es0 <;> rfl) (.seq hp hpb) (ih.cast ?_)
    rw [hs₂, hs₁e, hs₁t2, hs₁]
    simp only [update_self,
      List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    regs_eq

end Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE
