/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.RegProg
public import CSLibExt.Computability.Machines.Turing.MultiTape.SimulateTM2
import MathlibExt.Computability.TuringMachine.Program
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Register programs run in polynomial space

A register program (`Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.Cmd`) whose oracles are
multi-stack machines (`Turing.FinTM2`) running in polynomial time is interpreted by one
multi-stack machine. The interpreter keeps each register on a stack of its own and the pending
continuations of `seq` and `whl` commands on a control stack; the current command is part of its
finite internal state. An oracle call copies the input register onto the oracle machine's input
stack, runs the oracle machine as a sub-machine and pops its output onto the output register.
Every phase of the interpreter between two command boundaries takes at most
`3 B + 8 + ∑ j, T j B` steps from stacks of height at most `B`, so a run of the program within
the bound `B` (`Exec`) keeps every stack below a polynomial in `B`. With a polynomial bound in
the input length, the simulation of multi-stack machines by multi-tape machines
(`MetaMathlibExt.TM2MultiTape.sim_decides_of_stackBounded`) gives a polynomial-space decider.

## Main definitions

- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.Oracle`: oracle machines with time bounds.
- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.Oracle.Ret`: the answers of an oracle.
- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.Prog`: procedures, main command, input and
  result registers.

## Main results

- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.mem_PSPACE_of_exec`: a language decided by
  a register program within a polynomial bound is in multi-tape `PSPACE`.
-/

namespace Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

open _root_.Turing Function MetaMathlibExt MetaMathlibExt.TM2Program

/-- **Oracle machines.** A family, indexed by $J$, of multi-stack machines $V_j$ together with an
encoding $\iota_j$ of bits as input symbols, an encoding $o_j$ of bits as output symbols, a
decoding $\bar o_j$ of output symbols with $\bar o_j(o_j(b)) = b$, and time bounds
$T_j \in \mathbb{N}[X]$. -/
public structure Oracle (J : Type) where
  /-- The machines. -/
  V : J → FinTM2
  /-- The encoding of bits as input symbols. -/
  ι : ∀ j, Bool → (V j).Γ (V j).k₀
  /-- The encoding of bits as output symbols. -/
  oI : ∀ j, Bool → (V j).Γ (V j).k₁
  /-- The decoding of output symbols. -/
  oV : ∀ j, (V j).Γ (V j).k₁ → Bool
  /-- Decoding inverts the output encoding. -/
  hoV : ∀ j b, oV j (oI j b) = b
  /-- The time bounds. -/
  T : J → Polynomial ℕ

/-- **Answers of an oracle.** `O.Ret j w out` holds when the machine $V_j$, started on the input
$\iota_j(w)$, halts within $T_j(|w|)$ steps with output $o_j(\mathit{out})$ and every other stack
empty. -/
@[expose] public def Oracle.Ret {J : Type} (O : Oracle J) (j : J) (w out : List Bool) : Prop :=
  ∃ N, N ≤ (O.T j).eval w.length ∧
    (flip bind (O.V j).step)^[N] (some (initList (O.V j) (w.map (O.ι j)))) =
      some (haltList (O.V j) (out.map (O.oI j)))

/-- **Register programs.** A program over registers $R$, oracles $J$ and procedures $P$ consists of
the procedure bodies, a main command, an input register (which starts with the input reversed,
every other register empty) and a result register (whose top bit is the answer). -/
public structure Prog (R J P : Type) where
  /-- The procedure bodies. -/
  body : P → Cmd R J P
  /-- The main command. -/
  main : Cmd R J P
  /-- The input register. -/
  inp : R
  /-- The result register. -/
  res : R

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin FinTM2.kDecidableEq

variable {R J P : Type} [DecidableEq R] [DecidableEq J] [Fintype P] [DecidableEq P]
  (pr : Prog R J P) (O : Oracle J)

/-! ### Subcommands -/

private def allSubs : Finset (Cmd R J P) :=
  (pr.main.subs ++ (Finset.univ : Finset P).toList.flatMap fun p => (pr.body p).subs).toFinset

private theorem main_mem : pr.main ∈ allSubs pr := by
  simp [allSubs, Cmd.mem_subs_self]

private theorem body_mem (p : P) : pr.body p ∈ allSubs pr := by
  simp only [allSubs, List.mem_toFinset, List.mem_append, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact Or.inr ⟨p, Cmd.mem_subs_self _⟩

private theorem sub_mem {c d : Cmd R J P} (hc : c ∈ allSubs pr) (hd : d ∈ c.subs) :
    d ∈ allSubs pr := by
  simp only [allSubs, List.mem_toFinset, List.mem_append, List.mem_flatMap] at hc ⊢
  rcases hc with hc | ⟨p, hp, hc⟩
  · exact Or.inl (Cmd.subs_trans hc hd)
  · exact Or.inr ⟨p, hp, Cmd.subs_trans hc hd⟩

private abbrev Sub := {c // c ∈ allSubs pr}

private def toSub (c : Cmd R J P) : Sub pr :=
  if h : c ∈ allSubs pr then ⟨c, h⟩ else ⟨pr.main, main_mem pr⟩

private theorem toSub_val {c : Cmd R J P} (h : c ∈ allSubs pr) : toSub pr c = ⟨c, h⟩ := by
  simp [toSub, h]

/-! ### Fields of commands -/

private def fstOf : Cmd R J P → Cmd R J P
  | .seq c _ => c
  | c => c

private def sndOf : Cmd R J P → Cmd R J P
  | .seq _ d => d
  | c => c

private def ifhOf (o : Option Bool) : Cmd R J P → Cmd R J P
  | .ifh _ cn cf ct => pick cn cf ct o
  | c => c

private def whlCond (o : Option Bool) : Cmd R J P → Bool
  | .whl _ onF onT _ => loopOn onF onT o
  | _ => false

private def whlBody : Cmd R J P → Cmd R J P
  | .whl _ _ _ c => c
  | c => c

private def procBody (body : P → Cmd R J P) : Cmd R J P → Cmd R J P
  | .proc p => body p
  | c => c

private def outOf (d : R) : Cmd R J P → R
  | .call _ _ o => o
  | _ => d

/-! ### The interpreter -/

private inductive Lab (R J : Type)
  | exec | ret | fin | seqL | procL
  | pushL (r : R) (b : Bool) | popL (r : R) | ifhL (r : R) | whlL (r : R)
  | cin1 (j : J) (i : R) | cin2 (j : J) (i : R) | cout (j : J) (o : R)
  deriving DecidableEq, Fintype

private def dispatch : Cmd R J P → Lab R J
  | .skip => .ret
  | .push r b => .pushL r b
  | .pop r => .popL r
  | .seq _ _ => .seqL
  | .ifh r _ _ _ => .ifhL r
  | .whl r _ _ _ => .whlL r
  | .proc _ => .procL
  | .call j i _ => .cin1 j i

private abbrev HK (R : Type) {J : Type} (O : Oracle J) := R ⊕ Bool ⊕ (Σ j, (O.V j).K)

private abbrev HΓ : HK R O → Type
  | .inl _ => Bool
  | .inr (.inl false) => Sub pr
  | .inr (.inl true) => Bool
  | .inr (.inr ⟨j, k⟩) => (O.V j).Γ k

private abbrev HΛ (R : Type) {J : Type} (O : Oracle J) := Lab R J ⊕ (Σ j, (O.V j).Λ)

private abbrev Hσ := Sub pr × Option Bool × (∀ j, (O.V j).σ)

private abbrev HSt := TM2.Stmt (HΓ pr O) (HΛ R O) (Hσ pr O)

private abbrev kC : HK R O := .inr (.inl false)

private abbrev kT : HK R O := .inr (.inl true)

private abbrev kV (j : J) (k : (O.V j).K) : HK R O := .inr (.inr ⟨j, k⟩)

private def gotoL (l : Lab R J) : HSt pr O := .goto fun _ => .inl l

/-- A statement of an oracle machine as a statement of the interpreter: the oracle's stacks,
labels and state are embedded, and its halt becomes a jump to the output copy. -/
private def liftS (j : J) : TM2.Stmt (O.V j).Γ (O.V j).Λ (O.V j).σ → HSt pr O
  | .push k f q => .push (kV O j k) (fun v => f (v.2.2 j)) (liftS j q)
  | .peek k f q => .peek (kV O j k) (fun v o => (v.1, v.2.1, update v.2.2 j (f (v.2.2 j) o)))
      (liftS j q)
  | .pop k f q => .pop (kV O j k) (fun v o => (v.1, v.2.1, update v.2.2 j (f (v.2.2 j) o)))
      (liftS j q)
  | .load a q => .load (fun v => (v.1, v.2.1, update v.2.2 j (a (v.2.2 j)))) (liftS j q)
  | .branch f q₁ q₂ => .branch (fun v => f (v.2.2 j)) (liftS j q₁) (liftS j q₂)
  | .goto f => .goto fun v => .inr ⟨j, f (v.2.2 j)⟩
  | .halt => .goto fun v => .inl (.cout j (outOf pr.res v.1.val))

private def hm : HΛ R O → HSt pr O
  | .inl .exec => .goto fun v => .inl (dispatch v.1.val)
  | .inl .ret => .pop (kC O) (fun v o => (o.getD v.1, o.map fun _ => true, v.2.2))
      (.branch (fun v => v.2.1.isSome) (gotoL pr O .exec) (gotoL pr O .fin))
  | .inl .fin => .peek (Sum.inl pr.res) (fun v o => (v.1, o, v.2.2)) .halt
  | .inl .seqL => .push (kC O) (fun v => toSub pr (sndOf v.1.val))
      (.load (fun v => (toSub pr (fstOf v.1.val), v.2)) (gotoL pr O .exec))
  | .inl .procL => .load (fun v => (toSub pr (procBody pr.body v.1.val), v.2)) (gotoL pr O .exec)
  | .inl (.pushL r b) => .push (Sum.inl r) (fun _ => b) (gotoL pr O .ret)
  | .inl (.popL r) => .pop (Sum.inl r) (fun v _ => v) (gotoL pr O .ret)
  | .inl (.ifhL r) => .peek (Sum.inl r) (fun v o => (toSub pr (ifhOf o v.1.val), v.2))
      (gotoL pr O .exec)
  | .inl (.whlL r) => .peek (Sum.inl r) (fun v o => (v.1, some (whlCond o v.1.val), v.2.2))
      (.branch (fun v => v.2.1 == some true)
        (.push (kC O) (fun v => v.1)
          (.load (fun v => (toSub pr (whlBody v.1.val), v.2)) (gotoL pr O .exec)))
        (gotoL pr O .ret))
  | .inl (.cin1 j i) => .pop (Sum.inl i) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.push (kT O) (fun v => v.2.1.getD false) (gotoL pr O (.cin1 j i)))
        (gotoL pr O (.cin2 j i)))
  | .inl (.cin2 j i) => .pop (kT O) (fun v o => (v.1, o, v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.push (Sum.inl i) (fun v => v.2.1.getD false)
          (.push (kV O j (O.V j).k₀) (fun v => O.ι j (v.2.1.getD false))
            (gotoL pr O (.cin2 j i))))
        (.goto fun _ => .inr ⟨j, (O.V j).main⟩))
  | .inl (.cout j o) => .pop (kV O j (O.V j).k₁) (fun v y => (v.1, y.map (O.oV j), v.2.2))
      (.branch (fun v => v.2.1.isSome)
        (.push (Sum.inl o) (fun v => v.2.1.getD false) (gotoL pr O (.cout j o)))
        (gotoL pr O .ret))
  | .inr ⟨j, l⟩ => liftS pr O j ((O.V j).m l)

private abbrev I : ∀ j, (O.V j).σ := fun j => (O.V j).initialState

/-! ### Stacks of the interpreter -/

private def mkS (s : Regs R) (κ : List (Sub pr)) (t : List Bool)
    (S : ∀ j k, List ((O.V j).Γ k)) : ∀ k : HK R O, List (HΓ pr O k)
  | .inl r => s r
  | .inr (.inl false) => κ
  | .inr (.inl true) => t
  | .inr (.inr ⟨j, k⟩) => S j k

private abbrev E : ∀ j k, List ((O.V j).Γ k) := fun _ _ => []

private def E1 (j : J) (k : (O.V j).K) (l : List ((O.V j).Γ k)) : ∀ j k, List ((O.V j).Γ k) :=
  update (E O) j (update (E O j) k l)

variable (s : Regs R) (κ : List (Sub pr)) (t : List Bool) (S : ∀ j k, List ((O.V j).Γ k))

private theorem mkS_R (r : R) : mkS pr O s κ t S (.inl r) = s r := rfl

private theorem mkS_C : mkS pr O s κ t S (kC O) = κ := rfl

private theorem mkS_T : mkS pr O s κ t S (kT O) = t := rfl

private theorem mkS_V (j : J) (k : (O.V j).K) : mkS pr O s κ t S (kV O j k) = S j k := rfl

private theorem upd_R (r : R) (l : List Bool) :
    update (mkS pr O s κ t S) (.inl r) l = mkS pr O (update s r l) κ t S := by
  funext k
  rcases k with r' | b | ⟨j', k'⟩
  · by_cases h : r' = r
    · subst h; simp [mkS]
    · rw [update_of_ne (by simpa using h)]; simp [mkS, update_of_ne h]
  · rw [update_of_ne (by simp)]; cases b <;> rfl
  · rw [update_of_ne (by simp)]; rfl

private theorem upd_C (l : List (Sub pr)) :
    update (mkS pr O s κ t S) (kC O) l = mkS pr O s l t S := by
  funext k
  rcases k with r' | b | ⟨j', k'⟩
  · rw [update_of_ne (by simp)]; rfl
  · cases b
    · simp [mkS]
    · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl

private theorem upd_T (l : List Bool) :
    update (mkS pr O s κ t S) (kT O) l = mkS pr O s κ l S := by
  funext k
  rcases k with r' | b | ⟨j', k'⟩
  · rw [update_of_ne (by simp)]; rfl
  · cases b
    · rw [update_of_ne (by simp)]; rfl
    · simp [mkS]
  · rw [update_of_ne (by simp)]; rfl

private theorem upd_V (j : J) (k : (O.V j).K) (l : List ((O.V j).Γ k)) :
    update (mkS pr O s κ t S) (kV O j k) l = mkS pr O s κ t (update S j (update (S j) k l)) := by
  funext k''
  rcases k'' with r' | b | ⟨j', k'⟩
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; cases b <;> rfl
  · by_cases hj : j' = j
    · subst hj
      by_cases hk : k' = k
      · subst hk; simp [mkS]
      · rw [update_of_ne (by simp [hk])]
        simp [mkS, update_of_ne hk]
    · rw [update_of_ne (by simp [hj])]
      simp [mkS, update_of_ne hj]

private theorem E1_app (j : J) (k : (O.V j).K) (l : List ((O.V j).Γ k)) :
    E1 O j k l j = update (E O j) k l := by
  simp [E1]

private theorem E1_upd (j : J) (k : (O.V j).K) (l l' : List ((O.V j).Γ k)) :
    update (E1 O j k l) j (update (E O j) k l') = E1 O j k l' := by
  simp [E1]

omit [DecidableEq J] in
private theorem E_upd_nil (j : J) (k : (O.V j).K) : update (E O j) k [] = E O j :=
  update_eq_self_iff.2 rfl

private theorem E_upd_E (j : J) : update (E O) j (E O j) = E O := update_eq_self _ _

private theorem E1_nil (j : J) (k : (O.V j).K) : E1 O j k [] = E O := by
  simp only [E1, E_upd_nil, E_upd_E]

variable {pr O s κ t S}

variable (pr O) in
private abbrev HCfg := TM2.Cfg (HΓ pr O) (HΛ R O) (Hσ pr O)

private abbrev cfg (s : Regs R) (κ : List (Sub pr)) (t : List Bool)
    (S : ∀ j k, List ((O.V j).Γ k)) (l : HΛ R O) (v : Hσ pr O) : HCfg pr O :=
  ⟨some l, v, mkS pr O s κ t S⟩

private theorem run_cast {n : ℕ} {c c' d d' : HCfg pr O} (h : Run (hm pr O) n c d) (hc : c = c')
    (hd : d = d') : Run (hm pr O) n c' d' := hc ▸ hd ▸ h

private theorem step_eq {l : HΛ R O} {v : Hσ pr O} {S' : ∀ k, List (HΓ pr O k)} :
    TM2.step (hm pr O) ⟨some l, v, S'⟩ = some (TM2.stepAux (hm pr O l) v S') := rfl

private theorem initList_eq_upd (M : FinTM2) (l : List (M.Γ M.k₀)) :
    initList M l = ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ l⟩ := by
  rw [TM2Composition.update_nil_eq_initList]
  rfl

private theorem haltList_eq_upd (M : FinTM2) (l : List (M.Γ M.k₁)) :
    haltList M l = ⟨none, M.initialState, update (fun _ => []) M.k₁ l⟩ := by
  simp only [haltList]
  congr 1
  funext k
  by_cases h : k = M.k₁
  · subst h; simp
  · simp [h]

/-! ### Loops of an oracle call -/

private theorem cin1_run (j : J) (i : R) (c : Sub pr) (κ : List (Sub pr)) :
    ∀ (w t : List Bool) (s : Regs R) (fl : Option Bool), s i = w →
      Run (hm pr O) (w.length + 1) (cfg s κ t (E O) (.inl (.cin1 j i)) (c, fl, I O))
        (cfg (update s i []) κ (w.reverse ++ t) (E O) (.inl (.cin2 j i)) (c, none, I O)) := by
  intro w
  induction w with
  | nil =>
    intro t s fl hs
    refine Run.single ?_
    simp [hm, gotoL, TM2.stepAux, mkS_R, hs, upd_R]
  | cons b w ih =>
    intro t s fl hs
    have h := ih (b :: t) (update s i w) (some b) (by simp)
    rw [update_idem] at h
    refine Run.head ?_ (run_cast h rfl (by simp))
    simp [hm, gotoL, TM2.stepAux, mkS_R, mkS_T, hs, upd_R, upd_T]

private theorem cin2_run (j : J) (i : R) (c : Sub pr) (κ : List (Sub pr)) :
    ∀ (t : List Bool) (s : Regs R) (S0 : List ((O.V j).Γ (O.V j).k₀)) (fl : Option Bool),
      Run (hm pr O) (t.length + 1) (cfg s κ t (E1 O j _ S0) (.inl (.cin2 j i)) (c, fl, I O))
        (cfg (update s i (t.reverse ++ s i)) κ [] (E1 O j _ (t.reverse.map (O.ι j) ++ S0))
          (.inr ⟨j, (O.V j).main⟩) (c, none, I O)) := by
  intro t
  induction t with
  | nil =>
    intro s S0 fl
    refine Run.single ?_
    simp [hm, TM2.stepAux, mkS_T, upd_T]
  | cons b t ih =>
    intro s S0 fl
    have h := ih (update s i (b :: s i)) (O.ι j b :: S0) (some b)
    refine Run.head ?_ (run_cast h rfl ?_)
    · simp [hm, gotoL, TM2.stepAux, mkS_T, mkS_R, mkS_V, upd_T, upd_R, upd_V, E1_app,
        E1_upd]
    · simp [update_idem, List.reverse_cons, List.map_append, List.append_assoc]

private def labOf (c : Sub pr) (j : J) : Option (O.V j).Λ → HΛ R O
  | none => .inl (.cout j (outOf pr.res c.val))
  | some l => .inr ⟨j, l⟩

private theorem stepAux_liftS (j : J) (q : TM2.Stmt (O.V j).Γ (O.V j).Λ (O.V j).σ) :
    ∀ (c : Sub pr) (fl : Option Bool) (W : ∀ j, (O.V j).σ) (s : Regs R) (κ : List (Sub pr))
      (t : List Bool) (S : ∀ j k, List ((O.V j).Γ k)),
      TM2.stepAux (liftS pr O j q) (c, fl, W) (mkS pr O s κ t S) =
        ⟨some (labOf c j (TM2.stepAux q (W j) (S j)).l),
          (c, fl, update W j (TM2.stepAux q (W j) (S j)).var),
          mkS pr O s κ t (update S j (TM2.stepAux q (W j) (S j)).stk)⟩ := by
  induction q with
  | push k f q ih =>
    intro c fl W s κ t S
    simp only [liftS, TM2.stepAux, mkS_V]
    rw [upd_V, ih]
    simp only [update_self, update_idem]
  | peek k f q ih =>
    intro c fl W s κ t S
    simp only [liftS, TM2.stepAux, mkS_V]
    rw [ih]
    simp only [update_self, update_idem]
  | pop k f q ih =>
    intro c fl W s κ t S
    simp only [liftS, TM2.stepAux, mkS_V]
    rw [upd_V, ih]
    simp only [update_self, update_idem]
  | load a q ih =>
    intro c fl W s κ t S
    simp only [liftS, TM2.stepAux]
    rw [ih]
    simp only [update_self, update_idem]
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro c fl W s κ t S
    simp only [liftS, TM2.stepAux]
    cases f (W j)
    · exact ih₂ c fl W s κ t S
    · exact ih₁ c fl W s κ t S
  | goto f =>
    intro c fl W s κ t S
    simp [liftS, TM2.stepAux, labOf]
  | halt =>
    intro c fl W s κ t S
    simp [liftS, TM2.stepAux, labOf]

private theorem run_lift (j : J) :
    ∀ (N : ℕ) (l : (O.V j).Λ) (u : (O.V j).σ) (S0 : ∀ k, List ((O.V j).Γ k)) (u' : (O.V j).σ)
      (S1 : ∀ k, List ((O.V j).Γ k)),
      (flip bind (O.V j).step)^[N] (some ⟨some l, u, S0⟩) = some ⟨none, u', S1⟩ →
      ∀ (c : Sub pr) (fl : Option Bool) (W : ∀ j, (O.V j).σ) (s : Regs R) (κ : List (Sub pr))
        (t : List Bool) (S : ∀ j k, List ((O.V j).Γ k)),
        Run (hm pr O) N (cfg s κ t (update S j S0) (.inr ⟨j, l⟩) (c, fl, update W j u))
          (cfg s κ t (update S j S1) (.inl (.cout j (outOf pr.res c.val)))
            (c, fl, update W j u')) := by
  intro N
  induction N with
  | zero =>
    intro l u S0 u' S1 h
    exact absurd (congrArg TM2.Cfg.l (Option.some.inj h)) (by simp)
  | succ N ih =>
    intro l u S0 u' S1 h c fl W s κ t S
    rw [Function.iterate_succ_apply] at h
    have hstep : flip bind (O.V j).step (some ⟨some l, u, S0⟩) =
        some (TM2.stepAux ((O.V j).m l) u S0 : (O.V j).Cfg) := rfl
    rw [hstep] at h
    have hD : TM2.step (hm pr O) (cfg s κ t (update S j S0) (.inr ⟨j, l⟩) (c, fl, update W j u)) =
        some ⟨some (labOf c j (TM2.stepAux ((O.V j).m l) u S0).l),
          (c, fl, update W j (TM2.stepAux ((O.V j).m l) u S0).var),
          mkS pr O s κ t (update S j (TM2.stepAux ((O.V j).m l) u S0).stk)⟩ := by
      rw [step_eq]
      simp only [hm]
      rw [stepAux_liftS]
      simp only [update_self, update_idem]
    generalize (TM2.stepAux ((O.V j).m l) u S0 : (O.V j).Cfg) = c₁ at h hD
    obtain ⟨l₁, v₁, S₁⟩ := c₁
    cases l₁ with
    | none =>
      cases N with
      | zero =>
        simp only [Function.iterate_zero, id] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact Run.head hD (Run.zero _)
      | succ N =>
        have key : ∀ (c : (O.V j).Cfg), c.l = none → ∀ n,
            (flip bind (O.V j).step)^[n + 1] (some c) = none := by
          intro c hc n
          rw [Function.iterate_succ_apply]
          have : flip bind (O.V j).step (some c) = none := by
            obtain ⟨l, v, S⟩ := c
            subst hc
            rfl
          rw [this]
          exact iter_none _ n
        exact absurd ((key _ rfl N).symm.trans h) (by simp)
    | some l₁ => exact Run.head hD (ih l₁ v₁ S₁ u' S1 h c fl W s κ t S)

private theorem cout_run (j : J) (o : R) (c : Sub pr) (κ : List (Sub pr)) :
    ∀ (u : List Bool) (s : Regs R) (fl : Option Bool),
      Run (hm pr O) (u.length + 1)
        (cfg s κ [] (E1 O j _ (u.map (O.oI j))) (.inl (.cout j o)) (c, fl, I O))
        (cfg (update s o (u.reverse ++ s o)) κ [] (E O) (.inl .ret) (c, none, I O)) := by
  intro u
  induction u with
  | nil =>
    intro s fl
    refine Run.single ?_
    simp [hm, gotoL, TM2.stepAux, mkS_V, upd_V, E1_nil]
  | cons b u ih =>
    intro s fl
    have h := ih (update s o (b :: s o)) (some b)
    refine Run.head ?_ (run_cast h rfl ?_)
    · simp [hm, gotoL, TM2.stepAux, mkS_V, mkS_R, upd_V, upd_R, E1_app, E1_upd, O.hoV]
    · simp [update_idem, List.reverse_cons, List.append_assoc]

/-! ### Runs with bounded stacks -/

variable [Fintype R] [Fintype J]

variable (pr O) in
/-- The interpreter of the program `pr` with the oracle machines `O`. -/
private def host : FinTM2 where
  K := HK R O
  k₀ := .inl pr.inp
  k₁ := .inl pr.inp
  Γ := HΓ pr O
  Λ := HΛ R O
  main := .inl .exec
  σ := Hσ pr O
  initialState := (toSub pr pr.main, none, I O)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := hm pr O

variable (pr O) in
private abbrev pB : ℕ := TM2Composition.pushBound (host pr O)

variable (O) in
private def Tm (B : ℕ) : ℕ := ∑ j, (O.T j).eval B

variable (pr O) in
private def Hb (B : ℕ) : ℕ := B + pB pr O * (3 * B + 8 + Tm O B)

variable (pr O) in
private def RB (H : ℕ) (c d : HCfg pr O) : Prop :=
  ∃ n, Run (hm pr O) n c d ∧ ∀ j ≤ n, ∀ c', (flip bind (TM2.step (hm pr O)))^[j] (some c) =
    some c' → ∀ k, (c'.stk k).length ≤ H

omit [Fintype R] [Fintype J] in
private theorem RB.trans {H : ℕ} {c d e : HCfg pr O} (h₁ : RB pr O H c d) (h₂ : RB pr O H d e) :
    RB pr O H c e := by
  obtain ⟨n, h₁, b₁⟩ := h₁
  obtain ⟨m, h₂, b₂⟩ := h₂
  refine ⟨n + m, h₁.trans h₂, fun j hj c' hc' => ?_⟩
  by_cases hjn : j ≤ n
  · exact b₁ j hjn c' hc'
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + n := ⟨j - n, by omega⟩
    rw [Function.iterate_add_apply] at hc'
    erw [h₁] at hc'
    exact b₂ i (by omega) c' hc'

private theorem RB.of_run {n B₀ H : ℕ} {c d : HCfg pr O} (h : Run (hm pr O) n c d)
    (hc : ∀ k, (c.stk k).length ≤ B₀) (hB : B₀ + pB pr O * n ≤ H) : RB pr O H c d := by
  refine ⟨n, h, fun j hj c' hc' k => ?_⟩
  have h1 : (c'.stk k).length ≤ (c.stk k).length + pB pr O * j :=
    TM2Composition.length_iter (host pr O) k j c c' hc'
  have h2 := hc k
  have h3 := Nat.mul_le_mul_left (pB pr O) hj
  omega

omit [Fintype R] [Fintype J] in
private theorem stk_le {B n : ℕ} {s : Regs R} {κ : List (Sub pr)} (hB : Fits B n s)
    (hκ : κ.length = n) : ∀ k, (mkS pr O s κ [] (E O) k).length ≤ B := by
  intro k
  rcases k with r | b | ⟨j, k⟩
  · rw [mkS_R]; exact hB.2 r
  · cases b
    · simp only [mkS]; have := hB.1; omega
    · simp [mkS]
  · simp [mkS]

private theorem phase {B n m : ℕ} {l : HΛ R O} {v : Hσ pr O} {d : HCfg pr O}
    (h : Run (hm pr O) m (cfg s κ [] (E O) l v) d) (hB : Fits B n s) (hκ : κ.length = n)
    (hm' : m ≤ 3 * B + 8 + Tm O B) : RB pr O (Hb pr O B) (cfg s κ [] (E O) l v) d := by
  refine RB.of_run h (stk_le hB hκ) ?_
  have := Nat.mul_le_mul_left (pB pr O) hm'
  unfold Hb
  omega

/-! ### The interpreter runs every bounded execution -/

omit [Fintype R] [Fintype J] in
private theorem run2 {c d e : HCfg pr O} (h₁ : TM2.step (hm pr O) c = some d)
    (h₂ : TM2.step (hm pr O) d = some e) : Run (hm pr O) 2 c e :=
  Run.head h₁ (Run.head h₂ (Run.zero _))

private theorem exec_rb {B n : ℕ} {c : Cmd R J P} {s s' : Regs R}
    (h : Exec pr.body O.Ret B n c s s') :
    ∀ (hc : c ∈ allSubs pr) (κ : List (Sub pr)), κ.length = n → ∀ fl : Option Bool,
      ∃ c' fl', RB pr O (Hb pr O B) (cfg s κ [] (E O) (.inl .exec) (⟨c, hc⟩, fl, I O))
        (cfg s' κ [] (E O) (.inl .ret) (c', fl', I O)) := by
  induction h with
  | @skip n s hB =>
    intro hc κ hκ fl
    exact ⟨⟨_, hc⟩, fl, phase (Run.single rfl) hB hκ (by omega)⟩
  | @push n s r b hB =>
    intro hc κ hκ fl
    have hB0 : Fits B n s := (Exec.push (body := pr.body) (Ret := O.Ret) hB).fits_start
    refine ⟨⟨_, hc⟩, fl, phase (run2 rfl ?_) hB0 hκ (by omega)⟩
    simp [hm, gotoL, dispatch, TM2.stepAux, mkS_R, upd_R]
  | @pop n s r hB =>
    intro hc κ hκ fl
    refine ⟨⟨_, hc⟩, fl, phase (run2 rfl ?_) hB hκ (by omega)⟩
    simp [hm, gotoL, dispatch, TM2.stepAux, mkS_R, upd_R]
  | @seq n s₁ s₂ s₃ c d h₁ h₂ ih₁ ih₂ =>
    intro hc κ hκ fl
    have hc₁ : c ∈ allSubs pr := sub_mem pr hc (by simp [Cmd.subs, Cmd.mem_subs_self])
    have hd : d ∈ allSubs pr := sub_mem pr hc (by simp [Cmd.subs, Cmd.mem_subs_self])
    obtain ⟨c₁, fl₁, r₁⟩ := ih₁ hc₁ (⟨d, hd⟩ :: κ) (by simp [hκ]) fl
    obtain ⟨c₂, fl₂, r₂⟩ := ih₂ hd κ hκ (some true)
    have b₁ := h₁.fits_start
    have b₂ := h₁.fits_end
    have p₁ : RB pr O (Hb pr O B) (cfg s₁ κ [] (E O) (.inl .exec) (⟨_, hc⟩, fl, I O))
        (cfg s₁ (⟨d, hd⟩ :: κ) [] (E O) (.inl .exec) (⟨c, hc₁⟩, fl, I O)) := by
      refine phase (run2 rfl ?_) (b₁.mono (by omega)) hκ (by omega)
      simp [hm, gotoL, dispatch, TM2.stepAux, mkS_C, sndOf, fstOf, toSub_val pr hd,
        toSub_val pr hc₁, upd_C]
    have p₃ : RB pr O (Hb pr O B) (cfg s₂ (⟨d, hd⟩ :: κ) [] (E O) (.inl .ret) (c₁, fl₁, I O))
        (cfg s₂ κ [] (E O) (.inl .exec) (⟨d, hd⟩, some true, I O)) := by
      refine phase (Run.single ?_) b₂ (by simp [hκ]) (by omega)
      simp [hm, gotoL, TM2.stepAux, mkS_C, upd_C]
    exact ⟨c₂, fl₂, p₁.trans (r₁.trans (p₃.trans r₂))⟩
  | @ifh n s s' r cn cf ct h ih =>
    intro hc κ hκ fl
    have hb : pick cn cf ct (s r).head? ∈ allSubs pr := by
      rcases (s r).head? with _ | _ | _ <;>
        exact sub_mem pr hc (by simp [Cmd.subs, pick, Cmd.mem_subs_self])
    obtain ⟨c', fl', r'⟩ := ih hb κ hκ fl
    have b₁ := h.fits_start
    refine ⟨c', fl', RB.trans (phase (run2 rfl ?_) b₁ hκ (by omega)) r'⟩
    simp [hm, gotoL, dispatch, TM2.stepAux, mkS_R, ifhOf, toSub_val pr hb]
  | @whlT n s₁ s₂ s₃ r onF onT c hcond h₁ h₂ ih₁ ih₂ =>
    intro hc κ hκ fl
    have hcb : c ∈ allSubs pr := sub_mem pr hc (by simp [Cmd.subs, Cmd.mem_subs_self])
    obtain ⟨c₁, fl₁, r₁⟩ := ih₁ hcb (⟨_, hc⟩ :: κ) (by simp [hκ]) (some true)
    obtain ⟨c₂, fl₂, r₂⟩ := ih₂ hc κ hκ (some true)
    have b₁ := h₁.fits_start
    have b₂ := h₁.fits_end
    have p₁ : RB pr O (Hb pr O B) (cfg s₁ κ [] (E O) (.inl .exec) (⟨_, hc⟩, fl, I O))
        (cfg s₁ (⟨_, hc⟩ :: κ) [] (E O) (.inl .exec) (⟨c, hcb⟩, some true, I O)) := by
      refine phase (run2 rfl ?_) (b₁.mono (by omega)) hκ (by omega)
      simp [hm, gotoL, dispatch, TM2.stepAux, mkS_R, mkS_C, whlCond, hcond, whlBody,
        toSub_val pr hcb, upd_C]
    have p₃ : RB pr O (Hb pr O B) (cfg s₂ (⟨_, hc⟩ :: κ) [] (E O) (.inl .ret) (c₁, fl₁, I O))
        (cfg s₂ κ [] (E O) (.inl .exec) (⟨_, hc⟩, some true, I O)) := by
      refine phase (Run.single ?_) b₂ (by simp [hκ]) (by omega)
      simp [hm, gotoL, TM2.stepAux, mkS_C, upd_C]
    exact ⟨c₂, fl₂, p₁.trans (r₁.trans (p₃.trans r₂))⟩
  | @whlF n s r onF onT c hcond hB =>
    intro hc κ hκ fl
    refine ⟨⟨_, hc⟩, some false, phase (run2 rfl ?_) hB hκ (by omega)⟩
    simp [hm, gotoL, dispatch, TM2.stepAux, mkS_R, whlCond, hcond]
  | @proc n s s' p h ih =>
    intro hc κ hκ fl
    obtain ⟨c', fl', r'⟩ := ih (body_mem pr p) κ hκ fl
    refine ⟨c', fl', RB.trans (phase (run2 rfl ?_) h.fits_start hκ (by omega)) r'⟩
    simp [hm, gotoL, dispatch, TM2.stepAux, procBody, toSub_val pr (body_mem pr p)]
  | @call n s j i o out hret hB =>
    intro hc κ hκ fl
    obtain ⟨N, hN, hrun⟩ := hret
    have hB0 : Fits B n s := (Exec.call (body := pr.body) (Ret := O.Ret) (i := i) ⟨N, hN, hrun⟩
      hB).fits_start
    have hw : (s i).length ≤ B := hB0.2 i
    have hout : out.length ≤ B := by
      have := hB.2 o
      simp only [update_self, List.length_append, List.length_reverse] at this
      omega
    rw [initList_eq_upd, haltList_eq_upd] at hrun
    have hT : (O.T j).eval (s i).length ≤ Tm O B := by
      refine (TM2Composition.eval_mono _ hw).trans ?_
      exact Finset.single_le_sum (f := fun j => (O.T j).eval B) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    let cc : Sub pr := ⟨_, hc⟩
    have r0 : Run (hm pr O) 1 (cfg s κ [] (E O) (.inl .exec) (cc, fl, I O))
        (cfg s κ [] (E O) (.inl (.cin1 j i)) (cc, fl, I O)) := Run.single rfl
    have r1 := cin1_run (O := O) j i cc κ (s i) [] s fl rfl
    have r2 := cin2_run (O := O) j i cc κ ((s i).reverse ++ []) (update s i []) [] none
    have r3 := run_lift (pr := pr) j N (O.V j).main (O.V j).initialState
      (update (fun _ => []) (O.V j).k₀ ((s i).map (O.ι j))) (O.V j).initialState
      (update (fun _ => []) (O.V j).k₁ (out.map (O.oI j))) hrun cc none (I O) s κ [] (E O)
    have r4 := cout_run (O := O) j o cc κ out s none
    have hI : update (I O) j (O.V j).initialState = I O := update_eq_self _ _
    have e1 : cfg (update s i []) κ ((s i).reverse ++ []) (E O) (.inl (.cin2 j i))
        (cc, none, I O) = cfg (update s i []) κ ((s i).reverse ++ []) (E1 O j (O.V j).k₀ [])
          (.inl (.cin2 j i)) (cc, none, I O) := by rw [E1_nil]
    have e2 : cfg (update (update s i []) i (((s i).reverse ++ []).reverse ++ update s i [] i)) κ []
        (E1 O j _ (((s i).reverse ++ []).reverse.map (O.ι j) ++ [])) (.inr ⟨j, (O.V j).main⟩)
          (cc, none, I O) =
        cfg s κ [] (update (E O) j (update (fun _ => []) (O.V j).k₀ ((s i).map (O.ι j))))
          (.inr ⟨j, (O.V j).main⟩) (cc, none, update (I O) j (O.V j).initialState) := by
      simp [update_idem, E1]
    have e3 : cfg s κ [] (update (E O) j (update (fun _ => []) (O.V j).k₁ (out.map (O.oI j))))
        (.inl (.cout j (outOf pr.res cc.val))) (cc, none, update (I O) j (O.V j).initialState) =
        cfg s κ [] (E1 O j _ (out.map (O.oI j))) (.inl (.cout j o)) (cc, none, I O) := by
      simp [E1, outOf, cc]
    have rr := r0.trans ((run_cast r1 rfl e1).trans ((run_cast r2 rfl e2).trans
      ((run_cast r3 rfl e3).trans r4)))
    refine ⟨cc, none, phase rr hB0 hκ ?_⟩
    have := (s i).length_reverse
    simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero]
    omega

/-! ### The decider -/

private theorem poly_bound (Q : Polynomial ℕ) (n : ℕ) :
    Q.eval n ≤ Q.eval 1 * n ^ Q.natDegree + Q.eval 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := TM2Composition.eval_mono Q (Nat.zero_le 1)
    omega
  · have h : Q.eval n ≤ Q.eval 1 * n ^ Q.natDegree := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      simp only [one_pow, mul_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by simp at hi; omega))
    omega

private theorem start_eq (x : List Bool) :
    (MetaMathlibExt.TM2MultiTape.start (host pr O) id x : HCfg pr O) =
      cfg (update (fun _ => []) pr.inp x.reverse) [] [] (E O) (.inl .exec)
        (⟨pr.main, main_mem pr⟩, none, I O) := by
  change (⟨some (.inl .exec), (toSub pr pr.main, none, I O),
    update (fun _ => []) (.inl pr.inp) (x.map id).reverse⟩ : HCfg pr O) = _
  rw [toSub_val pr (main_mem pr), List.map_id]
  congr 1
  funext k
  rcases k with r | b | ⟨j, k⟩
  · by_cases h : r = pr.inp
    · subst h; simp [mkS]
    · rw [update_of_ne (by simpa using h)]; simp [mkS, update_of_ne h]
  · rw [update_of_ne (by simp)]; cases b <;> rfl
  · rw [update_of_ne (by simp)]; rfl

omit [Fintype R] [DecidableEq J] [Fintype P] [DecidableEq P] [Fintype J] in
/-- **Register programs within a polynomial bound decide `PSPACE` languages.** Let the register
type `R` (with decidable equality), the oracle type `J` and the procedure type `P` be finite, let
`pr` be a register program with oracle machines `O`, let `Bp` be a polynomial and
$f$ : `List Bool → Bool`. If for every input $x$ the main command of `pr`, started at depth $0$
with $x$ reversed in the input register and every other register empty, runs within the bound
`Bp.eval |x|` (`Exec pr.body O.Ret (Bp.eval |x|) 0 pr.main …`) to a state whose result
register has top bit $f(x)$, then the language $\{x \mid f(x) = \mathrm{true}\}$ is in
multi-tape `PSPACE`. -/
public theorem mem_PSPACE_of_exec [Finite R] [Finite J] [Finite P] (pr : Prog R J P) (O : Oracle J)
    (Bp : Polynomial ℕ) (f : List Bool → Bool)
    (h : ∀ x, ∃ s', Exec pr.body O.Ret (Bp.eval x.length) 0 pr.main
      (update (fun _ => []) pr.inp x.reverse) s' ∧ (s' pr.res).head? = some (f x)) :
    {x | f x = true} ∈ Cslib.Turing.MultiTapeTM.Classes.PSPACE := by
  classical
  have := Fintype.ofFinite R
  have := Fintype.ofFinite J
  have := Fintype.ofFinite P
  have key : ∀ x : List Bool, ∃ N v St,
      Run (hm pr O) N (MetaMathlibExt.TM2MultiTape.start (host pr O) id x) ⟨none, v, St⟩ ∧
      (v.2.1 == some true) = f x ∧
      ∀ j ≤ N, ∀ c', (flip bind (TM2.step (hm pr O)))^[j]
        (some (MetaMathlibExt.TM2MultiTape.start (host pr O) id x)) = some c' →
        ∀ k, (c'.stk k).length ≤ Hb pr O (Bp.eval x.length) := by
    intro x
    obtain ⟨s', hE, hres⟩ := h x
    obtain ⟨c', fl', r⟩ := exec_rb hE (main_mem pr) [] rfl none
    have hB := hE.fits_end
    have r2 : RB pr O (Hb pr O (Bp.eval x.length)) (cfg s' [] [] (E O) (.inl .ret) (c', fl', I O))
        ⟨none, (c', (s' pr.res).head?, I O), mkS pr O s' [] [] (E O)⟩ := by
      refine RB.of_run (run2 (d := cfg s' [] [] (E O) (.inl .fin) (c', none, I O)) ?_ ?_)
        (stk_le hB rfl) ?_
      · simp [hm, gotoL, TM2.stepAux, mkS_C, upd_C]
      · rfl
      · have := Nat.mul_le_mul_left (pB pr O)
          (show 2 ≤ 3 * Bp.eval x.length + 8 + Tm O (Bp.eval x.length) by omega)
        unfold Hb
        omega
    rw [← start_eq (pr := pr) (O := O) x] at r
    obtain ⟨N, hrun, hb⟩ := r.trans r2
    refine ⟨N, _, _, hrun, ?_, hb⟩
    rw [hres]
    cases f x <;> rfl
  obtain ⟨hdec, hsp, htime⟩ := MetaMathlibExt.TM2MultiTape.sim_decides_of_stackBounded
    (host pr O) id (fun v => v.2.1 == some true) f (fun n => Hb pr O (Bp.eval n))
    (fun x => by
      obtain ⟨N, v, St, hrun, hv, -⟩ := key x
      exact ⟨N, v, St, hrun, hv⟩)
    (fun x j c hc k => by
      obtain ⟨N, v, St, hrun, -, hb⟩ := key x
      by_cases hj : j ≤ N
      · exact hb j hj c hc k
      · exfalso
        obtain ⟨i, rfl⟩ : ∃ i, j = (i + 1) + N := ⟨j - N - 1, by omega⟩
        have hnone : ∀ i, (flip bind (TM2.step (hm pr O)))^[i + 1]
            (some (⟨none, v, St⟩ : HCfg pr O)) = none := by
          intro i
          rw [Function.iterate_succ_apply]
          exact iter_none _ i
        rw [Function.iterate_add_apply] at hc
        erw [hrun, hnone] at hc
        exact absurd hc (by simp))
  let Hp : Polynomial ℕ := Bp + Polynomial.C (pB pr O) * (Polynomial.C 3 * Bp + 8 +
    ∑ j, (O.T j).comp Bp)
  let Q : Polynomial ℕ := Polynomial.C (MetaMathlibExt.TM2MultiTape.nT (host pr O)) *
    (Polynomial.X + Hp + Polynomial.C (TM2Composition.pushBound (host pr O)) + 2)
  have hQ : ∀ n, MetaMathlibExt.TM2MultiTape.nT (host pr O) * (n + Hb pr O (Bp.eval n) +
      TM2Composition.pushBound (host pr O) + 2) = Q.eval n := by
    intro n
    have hs : (∑ j, (O.T j).comp Bp).eval n = ∑ j, ((O.T j).comp Bp).eval n := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Q, Hp, Hb, Tm, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat, hs, Polynomial.eval_comp]
  refine Set.mem_iUnion.2 ⟨Q.natDegree, Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.2
    ⟨Q.eval 1, Q.eval 1, _, _, inferInstance,
      MetaMathlibExt.TM2MultiTape.sim (host pr O) id (fun v => v.2.1 == some true),
      hdec, hsp.mono fun n => ?_, htime⟩⟩
  rw [hQ]
  exact poly_bound Q n

end

end Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE
