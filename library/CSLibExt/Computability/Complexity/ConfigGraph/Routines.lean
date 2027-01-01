/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.ConfigGraph.Transducers

/-!
# Register-program routines on codes of window configurations

Routines over the register programs `Cmd R J P` of
`CSLibExt/Complexity/InteractiveProofs/IPSubsetPSPACE/RegProg.lean` that act on the codes of
window configurations (`CSLibExt/Computability/Complexity/ConfigGraph/Encode.lean`): writing the
first and the initial code, incrementing a code as a binary counter, and testing validity,
equality, acceptance and the one-step relation `WStep`.

All tests are instances of one generic routine, `runT` (in
`CSLibExt/Computability/Complexity/ConfigGraph/Machine.lean`; the transducers and what they compute
are in `CSLibExt/Computability/Complexity/ConfigGraph/Transducers.lean`), which runs a finite-state
transducer over up to three registers read in lockstep blocks of fixed widths, keeps its state in a
scratch register (coded by `enc`), pushes what it emits onto an output register, and finally pushes
a function of its last state onto a result register. Its effect is computed by the function `trun`
(`exec_runT`). Each routine is generic in the register type: it takes the registers it reads and
writes, and seven distinct scratch registers (`Scr`), which must be empty before and are empty
after. Every intermediate register has length at most a constant times $2S + 2$ (`rB`) or at most
its initial length, and the depth grows by a constant, so each routine runs within every bound $B$
that dominates these.

The one-step test needs the input symbol under the input head of its source configuration. It
takes a caller-supplied command `rd` and its specification as a hypothesis: run with the input head
position (least significant bit first, $2S + 1$ bits) in register `adr`, `rd` pushes the code
`optBits` of the input symbol onto register `a` and changes nothing else.

Register programs without oracle calls or procedures are deterministic (`Exec.det`), so each
specification also describes every run of a routine.
-/

@[expose] public section

namespace Cslib.Complexity.ConfigGraph

open Function _root_.Turing Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

variable {R J P : Type} [DecidableEq R]
variable {body : P → Cmd R J P} {Ret : J → List Bool → List Bool → Prop} {B : ℕ}

section Routines

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

/-! ### The routines -/

/-- **Building the ruler.** `mkRuler sr ru z` pushes `ruler |sr|` onto $ru$. -/
def mkRuler (sr ru : R) (z : Scr R) : Cmd R J P :=
  fill false sr ru z.tA ;; .push ru true ;; fill false sr ru z.tA

/-- **Writing the first code.** `firstCode k State ru u z` reads the ruler in $ru$ and pushes
`width k State S` bits `false` onto $u$. -/
noncomputable def firstCode (k : ℕ) (State : Type) [Fintype State]
    (ru u : R) (z : Scr R) : Cmd R J P :=
  runT () (δfirst k State) (fun _ => []) 1 0 0 ru z.d1 z.d2 u z ;; mv z.out u

/-- **Incrementing a code.** `nextCode u ov z` replaces $u$ by `(nextB u).1` and pushes the
overflow bit `(nextB u).2` onto $ov$. -/
noncomputable def nextCode (u ov : R) (z : Scr R) : Cmd R J P :=
  runT true δinc (fun c => [c]) 1 0 0 u z.d1 z.d2 ov z ;; clr u ;; mv z.out u

/-- **Writing the initial code.** `initCode M ru u z` reads the ruler in $ru$ and pushes the code of
the initial window configuration of $M$ onto $u$. -/
noncomputable def initCode (M : MultiTapeNTM k Bool State) (ru u : R) (z : Scr R) : Cmd R J P :=
  runT true (δinit k M.q₀) (fun _ => []) 1 0 0 ru z.d1 z.d2 u z ;; mv z.out u

/-- **The validity test.** `validTest k State u nr res z` pushes onto `res` whether $u$ is a valid
code, given the numeral of $n + 1$ in `nr`. -/
noncomputable def validTest (k : ℕ) (State : Type) [Fintype State]
    (u nr res : R) (z : Scr R) : Cmd R J P :=
  runT ((true, true, true, fun _ => 0) : ValSt k) (δval k State) (fun q => [accV q])
    (rowW k State) 0 1 u z.d1 nr res z

/-- **The equality test.** For registers with $|u| = |v|$, `eqTest u v res z` pushes onto `res`
whether $u = v$. It compares the first $|u|$ bits only: for $u = []$ it pushes `true` whatever $v$
is. -/
noncomputable def eqTest (u v res : R) (z : Scr R) : Cmd R J P :=
  runT true δeq (fun q => [q]) 1 1 0 u v z.d1 res z

/-- **The acceptance test.** `accTest k State u res z` pushes onto `res` whether the window
configuration coded by $u$ accepts. -/
noncomputable def accTest (k : ℕ) (State : Type) [Fintype State] [DecidableEq State]
    (u res : R) (z : Scr R) : Cmd R J P :=
  runT (true, false) (δacc k State) (fun q => [q.2]) (rowW k State) 0 0 u z.d1 z.d2 res z

/-- **The one-step test.** `stepTest M rd u v nr adr a res z` pushes onto `res` whether the window
configuration coded by $u$ steps to the one coded by $v$, given the numeral of $n + 1$ in `nr`.
It writes the input head position of $u$ to `adr`, runs `rd` to read the input symbol into `a`,
pops it and runs the one-step transducer from the state for that symbol, and clears `adr`. -/
noncomputable def stepTest (M : MultiTapeNTM k Bool State) (rd : Cmd R J P)
    (u v nr adr a res : R) (z : Scr R) : Cmd R J P :=
  runT () (δext k State) (fun _ => []) (rowW k State) 0 0 u z.d1 z.d2 adr z ;;
    mv z.out adr ;;
    rd ;;
    disp a 2 (fun bs => runT (stepInit (k := k) (State := State) ((decOpts bs).head?.join))
      (δstep k State) (fun q => [accS M q]) (rowW k State) (rowW k State) 1 u v nr res z) ;;
    clr adr

/-! ### Specifications -/

variable {n : ℕ} {s : Regs R} {z : Scr R}

/-- **Effect of `mkRuler`.** -/
theorem exec_mkRuler {sr ru : R} (hd : ([sr, ru] ++ z.regs).Nodup) (hz : z.Clean s)
    (hru : s ru = []) (hn : n + 8 ≤ B) (hs : Bd B s) (hB : 2 * (s sr).length + 1 ≤ B) :
    Exec body Ret B n (mkRuler sr ru z) s (update s ru (ruler (s sr).length)) := by
  have htA : s z.tA = [] := hz _ (by simp [Scr.regs])
  nodup_facts hd hd₂
  have h1 : sr ≠ ru := fun h => by simp [h] at hd
  have h2 : sr ≠ z.tA := fun h => by simp [h] at hd
  have h3 : ru ≠ z.tA := fun h => by simp [h] at hd
  have hl : (ruler (s sr).length).length ≤ B := by simp; omega
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = update s ru (List.replicate (s sr).length false ++ s ru) :=
    ⟨_, rfl⟩
  have hb₁ : Bd B s₁ := by
    rw [hs₁, hru]
    exact hs.update ru (by simp; omega)
  have hf1 := exec_fill (body := body) (Ret := Ret) (n := n + 1) false h1 h2 h3 htA (by omega) hs
    (by rw [← hs₁]; exact hb₁)
  rw [← hs₁] at hf1
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = update s₁ ru (true :: s₁ ru) := ⟨_, rfl⟩
  have e₁ : s₁ ru = List.replicate (s sr).length false := by rw [hs₁, hru]; simp
  have hb₂ : Bd B s₂ := by
    rw [hs₂, e₁]
    exact hb₁.update ru (by simp; omega)
  have hp := exec_push (body := body) (Ret := Ret) (n := n + 1) (s := s₁) ru true
    (show n + 1 ≤ B by omega)
    (by rw [← hs₂]; exact hb₂)
  rw [← hs₂] at hp
  have e₂sr : s₂ sr = s sr := by rw [hs₂, hs₁, update_of_ne h1, update_of_ne h1]
  have e₂tA : s₂ z.tA = [] := by
    rw [hs₂, hs₁, update_of_ne (Ne.symm h3), update_of_ne (Ne.symm h3)]
    exact htA
  have efin : update s₂ ru (List.replicate (s₂ sr).length false ++ s₂ ru) =
      update s ru (ruler (s sr).length) := by
    rw [e₂sr, hs₂, e₁, hs₁, update_idem, update_idem]
    simp [ruler]
  have hf2 := exec_fill (body := body) (Ret := Ret) (n := n) (s := s₂) false h1 h2 h3 e₂tA
    (by omega) hb₂ (by rw [efin]; exact hs.update ru hl)
  rw [efin] at hf2
  exact .seq hf1 (.seq hp hf2)

omit [DecidableEq State] in
/-- **Effect of `firstCode`.** From the ruler of radius $S$ in $ru$ and an empty $u$, writes
`width k State S` bits `false` to $u$. -/
theorem exec_firstCode {S : ℕ} {ru u : R} (hd : ([ru, u] ++ z.regs).Nodup) (hz : z.Clean s)
    (hru : s ru = ruler S) (hu : s u = []) (hn : n + 8 ≤ B) (hs : Bd B s)
    (hB : rB k State S ≤ B) :
    Exec body Ret B n (firstCode k State ru u z) s
      (update s u (List.replicate (width k State S) false)) := by
  have hd9 : [ru, z.d1, z.d2, u, z.st, z.tA, z.tB, z.tC, z.out].Nodup := by nodup_sub hd
  have hz5 := clean5 hz
  have hout0 : s z.out = [] := hz5 _ (by simp)
  have hrun := trun_δfirst k State (s ru) (s z.d1) (s z.d2)
  have hlr : (s ru).length = 2 * S + 1 := by rw [hru, length_ruler]
  have hW := le_rB (k := k) (State := State) S
  have hwid : rowW k State * (2 * S + 1) + 16 ≤ B := by nlinarith
  have h := exec_runT (body := body) (Ret := Ret) (n := n + 1) (m := (s ru).length) (s := s)
    (wa := 1) (wb := 0) (wc := 0) () (δfirst k State) (fun _ => []) hd9 hz5 (by norm_num) (by simp)
    (by omega) hs
    (E := rowW k State) (fun q lt => by simp [δfirst])
    (by rw [hrun]; simp only [List.length_replicate, Fintype.card_unit]; rw [hlr]; nlinarith)
    (by simp [hu])
  rw [hrun] at h
  simp only [List.reverse_replicate, List.nil_append, hu] at h
  nodup_facts hd hd₂
  have nd : z.out ≠ u := fun h => by simp [h] at hd
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = update (update s z.out
      (List.replicate (rowW k State * (s ru).length) false)) u [] := ⟨_, rfl⟩
  rw [← hs₁] at h
  have e1 : s₁ z.out = List.replicate (rowW k State * (s ru).length) false := by
    rw [hs₁, update_of_ne nd, update_self]
  have e2 : s₁ u = [] := by rw [hs₁, update_self]
  have efin : update (update s₁ z.out []) u ((s₁ z.out).reverse ++ s₁ u) =
      update s u (List.replicate (width k State S) false) := by
    rw [e1, e2, List.reverse_replicate, List.append_nil, hlr]
    funext x
    rw [hs₁]
    simp only [update_apply, width]
    split_ifs <;> simp_all
  have hb₁ : Bd B s₁ := by
    rw [hs₁]
    refine (hs.update _ ?_).update _ (by simp)
    simp only [List.length_replicate, hlr]
    omega
  have hm := exec_mv (body := body) (Ret := Ret) (n := n) (s := s₁) (a := z.out) (b := u) nd
    (by omega) hb₁ (by rw [efin]; exact hs.update u (by simp [width]; omega))
  rw [efin] at hm
  exact .seq h hm

/-- **Effect of `nextCode`.** Replaces $u$ by `(nextB (s u)).1` and pushes `(nextB (s u)).2` onto
$ov$. -/
theorem exec_nextCode {u ov : R} (hd : ([u, ov] ++ z.regs).Nodup) (hz : z.Clean s)
    (hn : n + 8 ≤ B) (hs : Bd B s) (hu : 2 * (s u).length + 16 ≤ B) (hov : (s ov).length < B) :
    Exec body Ret B n (nextCode u ov z) s
      (update (update s u (nextB (s u)).1) ov ((nextB (s u)).2 :: s ov)) := by
  have hd9 : [u, z.d1, z.d2, ov, z.st, z.tA, z.tB, z.tC, z.out].Nodup := by nodup_sub hd
  have hz5 := clean5 hz
  have hout0 : s z.out = [] := hz5 _ (by simp)
  have hrun := trun_δinc (s u) true (s z.d1) (s z.d2)
  simp only [↓reduceIte] at hrun
  nodup_facts hd hd₂
  have h := exec_runT (body := body) (Ret := Ret) (n := n + 1) (m := (s u).length) (s := s)
    (wa := 1) (wb := 0) (wc := 0) true δinc (fun c => [c]) hd9 hz5 (by norm_num) (by simp)
    (by omega) hs (E := 1)
    (fun q lt => by simp [δinc])
    (by rw [hrun]; simp only [length_nextB, Fintype.card_bool]; omega)
    (by rw [hrun]; simp; omega)
  rw [hrun] at h
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = update (update s z.out (nextB (s u)).1.reverse) ov
      ([(nextB (s u)).2] ++ s ov) := ⟨_, rfl⟩
  rw [← hs₁] at h
  have hb₁ : Bd B s₁ := by
    rw [hs₁]
    refine (hs.update _ ?_).update _ ?_
    · simp; omega
    · simp; omega
  have hc := exec_clr (body := body) (Ret := Ret) (n := n + 1) (s := s₁) u (by omega) hb₁
  have nd : z.out ≠ u := fun h => by simp [h] at hd
  have e1 : (update s₁ u []) z.out = (nextB (s u)).1.reverse := by
    rw [update_of_ne nd, hs₁]
    simp [hd₂]
  have e2 : (update s₁ u []) u = [] := update_self _ _ _
  have efin : update (update (update s₁ u []) z.out []) u
      (((update s₁ u []) z.out).reverse ++ (update s₁ u []) u) =
      update (update s u (nextB (s u)).1) ov ((nextB (s u)).2 :: s ov) := by
    rw [e1, e2, List.reverse_reverse, List.append_nil]
    funext x
    rw [hs₁]
    simp only [update_apply]
    split_ifs <;> simp_all
  have hm := exec_mv (body := body) (Ret := Ret) (n := n) (s := update s₁ u []) (a := z.out)
    (b := u) nd (by omega) (hb₁.update _ (by simp)) (by
      rw [efin]
      refine (hs.update _ ?_).update _ ?_
      · simp; omega
      · simp; omega)
  rw [efin] at hm
  exact .seq h (.seq hc hm)

omit [DecidableEq State] in
/-- **Effect of `initCode`.** From the ruler of radius $S$ in $ru$ and an empty $u$, writes the code
of the initial window configuration `winInit M x.length S` to $u$. -/
theorem exec_initCode (M : MultiTapeNTM k Bool State) (x : List Bool) {S : ℕ} {ru u : R}
    (hd : ([ru, u] ++ z.regs).Nodup) (hz : z.Clean s) (hru : s ru = ruler S) (hu : s u = [])
    (hn : n + 8 ≤ B) (hs : Bd B s) (hB : rB k State S ≤ B) :
    Exec body Ret B n (initCode M ru u z) s (update s u (code (winInit M x.length S))) := by
  have hd9 : [ru, z.d1, z.d2, u, z.st, z.tA, z.tB, z.tC, z.out].Nodup := by nodup_sub hd
  have hz5 := clean5 hz
  have hlr : (s ru).length = 2 * S + 1 := by rw [hru, length_ruler]
  have hrun := trun_δinit (k := k) M.q₀ S (s z.d1) (s z.d2) (2 * S + 1) le_rfl
  rw [← code_winit M x S, ← hru] at hrun
  have hW := le_rB (k := k) (State := State) S
  have hwid : rowW k State * (2 * S + 1) + 16 ≤ B := by nlinarith
  have hlc : (code (winInit M x.length S)).length = rowW k State * (2 * S + 1) := length_code _
  have h := exec_runT (body := body) (Ret := Ret) (n := n + 1) (m := 2 * S + 1) (s := s)
    (wa := 1) (wb := 0) (wc := 0) true (δinit k M.q₀) (fun _ => []) hd9 hz5 (by norm_num)
    (by simp [hlr]) (by omega) hs (E := rowW k State) (fun q lt => by simp [δinit, rowW])
    (by rw [hrun]; simp only [hlc, Fintype.card_bool]; nlinarith)
    (by simp [hu])
  rw [hrun] at h
  simp only [List.nil_append, hu] at h
  nodup_facts hd hd₂
  have nd : z.out ≠ u := fun h => by simp [h] at hd
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ =
      update (update s z.out (code (winInit M x.length S)).reverse) u [] := ⟨_, rfl⟩
  rw [← hs₁] at h
  have e1 : s₁ z.out = (code (winInit M x.length S)).reverse := by
    rw [hs₁, update_of_ne nd, update_self]
  have e2 : s₁ u = [] := by rw [hs₁, update_self]
  have efin : update (update s₁ z.out []) u ((s₁ z.out).reverse ++ s₁ u) =
      update s u (code (winInit M x.length S)) := by
    rw [e1, e2, List.reverse_reverse, List.append_nil]
    funext x
    rw [hs₁]
    simp only [update_apply]
    split_ifs <;> simp_all
  have hb₁ : Bd B s₁ := by
    rw [hs₁]
    refine (hs.update _ ?_).update _ (by simp)
    simp only [List.length_reverse, hlc]
    omega
  have hm := exec_mv (body := body) (Ret := Ret) (n := n) (s := s₁) (a := z.out) (b := u) nd
    (by omega) hb₁ (by rw [efin]; exact hs.update u (by rw [hlc]; omega))
  rw [efin] at hm
  exact .seq h hm

omit [DecidableEq State] in
/-- **Effect of `validTest`.** If `PosFits m S`, $|u|$ = `width k State S` and `nr` holds a numeral
`bin w (m + 1)` of $m + 1$, pushes onto `res` whether $u$ is the code of a window configuration for
inputs of length $m$. -/
theorem exec_validTest {m S w : ℕ} {u nr res : R} (hd : ([u, nr, res] ++ z.regs).Nodup)
    (hz : z.Clean s) (hP : PosFits m S) (hu : (s u).length = width k State S)
    (hnr : s nr = bin w (m + 1)) (hw : m + 1 < 2 ^ w) (hn : n + 8 ≤ B) (hs : Bd B s)
    (hB : rB k State S ≤ B) (hres : (s res).length < B) :
    Exec body Ret B n (validTest k State u nr res z) s
      (update s res (decide (Valid k State m S (s u)) :: s res)) := by
  have hd9 : [u, z.d1, nr, res, z.st, z.tA, z.tB, z.tC, z.out].Nodup := by nodup_sub hd
  have hz5 := clean5 hz
  have hout0 : s z.out = [] := hz5 _ (by simp)
  have hW := le_rB (k := k) (State := State) S
  have hrun : (trun (δval k State) (rowW k State) 0 1 (2 * S + 1)
      ((true, true, true, fun _ => 0) : ValSt k) (s u) (s z.d1) (s nr)).2 = [] := by
    have : ∀ K (q : ValSt k) (a b c : List Bool),
        (trun (δval k State) (rowW k State) 0 1 K q a b c).2 = [] := by
      intro K
      induction K with
      | zero => intros; rfl
      | succ K ih =>
        intro q a b c
        rw [trun_succ_right, ih]
        unfold δval
        split <;> rfl
    exact this _ _ _ _ _
  have h := exec_runT (body := body) (Ret := Ret) (n := n) (m := 2 * S + 1) (s := s)
    (wa := rowW k State) (wb := 0) (wc := 1) ((true, true, true, fun _ => 0) : ValSt k)
    (δval k State) (fun q => [accV q]) hd9 hz5 (Fintype.card_pos (α := Row k State))
    (by rw [hu]; rfl) (by omega) hs (E := 0)
    (fun q lt => by unfold δval; split <;> simp)
    (by rw [hrun]; simp only [List.length_nil]; nlinarith) (by simp; omega)
  rw [hrun, hnr, valid_iff hP hw (s u) (s z.d1) hu] at h
  have hupd : update s z.out [] = s := by
    rw [← hout0]
    exact update_eq_self _ _
  refine h.cast ?_
  rw [List.reverse_nil, hupd]
  rfl

/-- **Effect of `eqTest`.** If $|u| = |v|$, pushes onto `res` whether $u = v$. -/
theorem exec_eqTest {u v res : R} (hd : ([u, v, res] ++ z.regs).Nodup) (hz : z.Clean s)
    (huv : (s u).length = (s v).length) (hn : n + 8 ≤ B) (hs : Bd B s)
    (hu : 2 * (s u).length + 16 ≤ B) (hres : (s res).length < B) :
    Exec body Ret B n (eqTest u v res z) s (update s res (decide (s u = s v) :: s res)) := by
  have hd9 : [u, v, z.d1, res, z.st, z.tA, z.tB, z.tC, z.out].Nodup := by nodup_sub hd
  have hz5 := clean5 hz
  have hout0 : s z.out = [] := hz5 _ (by simp)
  have h2 := trun_δeq_snd (s u).length true (s u) (s v) (s z.d1)
  have h1 := trun_δeq_fst (s u).length true (s u) (s v) (s z.d1)
  have hb : (trun δeq 1 1 0 (s u).length true (s u) (s v) (s z.d1)).1 = decide (s u = s v) := by
    rw [Bool.eq_iff_iff, h1, decide_eq_true_eq, ← forall_getElem?_iff huv]
    simp
  have h := exec_runT (body := body) (Ret := Ret) (n := n) (m := (s u).length) (s := s)
    (wa := 1) (wb := 1) (wc := 0) true δeq (fun q => [q]) hd9 hz5 (by norm_num) (by simp) (by omega)
    hs (E := 0)
    (fun q lt => by simp [δeq]) (by rw [h2]; simp; omega) (by simp; omega)
  rw [h2, hb] at h
  have hupd : update s z.out [] = s := by
    rw [← hout0]
    exact update_eq_self _ _
  refine h.cast ?_
  rw [List.reverse_nil, hupd]
  rfl

/-- **Effect of `accTest`.** If $u$ holds the code of $c$, pushes onto `res` whether $c$
accepts. -/
theorem exec_accTest {m S : ℕ} {c : WinCfg k State m S} {u res : R}
    (hd : ([u, res] ++ z.regs).Nodup) (hz : z.Clean s) (hu : s u = code c) (hn : n + 8 ≤ B)
    (hs : Bd B s) (hB : rB k State S ≤ B) (hres : (s res).length < B) :
    Exec body Ret B n (accTest k State u res z) s
      (update s res (decide (winAccepts c) :: s res)) := by
  have hd9 : [u, z.d1, z.d2, res, z.st, z.tA, z.tB, z.tC, z.out].Nodup := by nodup_sub hd
  have hz5 := clean5 hz
  have hout0 : s z.out = [] := hz5 _ (by simp)
  have hrun := trun_δacc c (s z.d1) (s z.d2)
  rw [← hu] at hrun
  have hW := le_rB (k := k) (State := State) S
  have hcard : Fintype.card (Bool × Bool) = 4 := by simp
  have h := exec_runT (body := body) (Ret := Ret) (n := n) (m := 2 * S + 1) (s := s)
    (wa := rowW k State) (wb := 0) (wc := 0) (true, false) (δacc k State) (fun q => [q.2]) hd9 hz5
    (Fintype.card_pos (α := Row k State)) (by
      rw [hu, length_code]; rfl) (by omega) hs (E := 0) (fun q lt => by simp [δacc])
    (by rw [hrun, hcard]; simp; nlinarith) (by simp; omega)
  rw [hrun] at h
  have hupd : update s z.out [] = s := by
    rw [← hout0]
    exact update_eq_self _ _
  refine h.cast ?_
  rw [List.reverse_nil, hupd]
  rfl

/-- **The parts of `stepTest` other than `rd`.** -/
theorem stepTest_parts (M : MultiTapeNTM k Bool State) (x : List Bool) {S w : ℕ}
    {c c' : WinCfg k State x.length S} {u v nr adr a res : R}
    (hd : ([u, v, nr, adr, a, res] ++ z.regs).Nodup) (hz : z.Clean s) (hP : PosFits x.length S)
    (hu : s u = code c) (hv : s v = code c') (hnr : s nr = bin w (x.length + 1))
    (hw : x.length + 1 < 2 ^ w) (hadr : s adr = []) (ha : s a = []) (hn : n + 8 ≤ B)
    (hs : Bd B s) (hB : rB k State S ≤ B) (hres : (s res).length < B) :
    Exec body Ret B (n + 1) (runT () (δext k State) (fun _ => []) (rowW k State) 0 0 u z.d1 z.d2
      adr z) s (update (update s z.out (bin (2 * S + 1) c.inputPos.val).reverse) adr (s adr)) ∧
    Exec body Ret B (n + 1) (mv z.out adr)
      (update (update s z.out (bin (2 * S + 1) c.inputPos.val).reverse) adr (s adr))
      (update s adr (bin (2 * S + 1) c.inputPos.val)) ∧
    Exec body Ret B n ((disp a 2 fun bs => runT (stepInit (k := k) (State := State)
      ((decOpts bs).head?.join)) (δstep k State) (fun q => [accS M q]) (rowW k State)
      (rowW k State) 1 u v nr res z) ;; clr adr)
      (update (update s adr (bin (2 * S + 1) c.inputPos.val)) a
        (optBits (inputTapeAt x c.inputPos.val)))
      (update s res (decide (WStep M x c c') :: s res)) := by
  have hd9 : [u, z.d1, z.d2, adr, z.st, z.tA, z.tB, z.tC, z.out].Nodup := by nodup_sub hd
  have hd9' : [u, v, nr, res, z.st, z.tA, z.tB, z.tC, z.out].Nodup := by nodup_sub hd
  have hd' := hd
  nodup_facts hd' hd₂
  have hz5 := clean5 hz
  have hout0 : s z.out = [] := hz5 _ (by simp)
  have hW := le_rB (k := k) (State := State) S
  have hlu : (s u).length = rowW k State * (2 * S + 1) := by rw [hu, length_code]; rfl
  have hext : ∀ K ≤ 2 * S + 1, trun (δext k State) (rowW k State) 0 0 K () (code c) (s z.d1)
      (s z.d2) = ((), (List.range K).map fun j => c.inputPos.val.testBit j) := by
    intro K
    induction K with
    | zero => intro; rfl
    | succ K ih =>
      intro hK
      rw [trun_succ_right, ih (by omega)]
      rw [letter_eq, heads_code c (show K < 2 * S + 1 by omega)]
      simp [heads, δext, rowAt_map' (length_enc _), dec_enc, List.range_succ, rowOf]
  have hbin : (List.range (2 * S + 1)).map (fun j => c.inputPos.val.testBit j) =
      bin (2 * S + 1) c.inputPos.val := by
    apply List.ext_getElem?
    intro j
    rw [getElem?_bin, List.getElem?_map]
    by_cases hj : j < 2 * S + 1
    · rw [List.getElem?_range hj]
      simp [hj]
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [hj]
  have hrun1 := hext (2 * S + 1) le_rfl
  rw [hbin, ← hu] at hrun1
  have h1 := exec_runT (body := body) (Ret := Ret) (n := n + 1) (m := 2 * S + 1) (s := s)
    (wa := rowW k State) (wb := 0) (wc := 0) () (δext k State) (fun _ => []) hd9 hz5
    (Fintype.card_pos (α := Row k State)) hlu (by omega) hs (E := 1)
    (fun q lt => by simp [δext])
    (by rw [hrun1]; simp only [length_bin, Fintype.card_unit]; nlinarith) (by simp [hadr])
  rw [hrun1] at h1
  simp only [List.nil_append] at h1
  -- moving it to `adr`
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, t₁ = update (update s z.out (bin (2 * S + 1) c.inputPos.val).reverse) adr
      (s adr) := ⟨_, rfl⟩
  rw [← ht₁] at h1
  have nd1 : z.out ≠ adr := fun h => by simp [h] at hd'
  have hb₁ : Bd B t₁ := by
    rw [ht₁]
    refine (hs.update _ ?_).update _ (hs adr)
    simp only [List.length_reverse, length_bin]
    nlinarith
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = update s adr (bin (2 * S + 1) c.inputPos.val) := ⟨_, rfl⟩
  have e₁ : update (update t₁ z.out []) adr ((t₁ z.out).reverse ++ t₁ adr) = t₀ := by
    have hto : t₁ z.out = (bin (2 * S + 1) c.inputPos.val).reverse := by
      rw [ht₁, update_of_ne nd1, update_self]
    have hta : t₁ adr = [] := by rw [ht₁, update_self, hadr]
    rw [hto, hta, List.reverse_reverse, List.append_nil, ht₀, ht₁]
    funext r
    by_cases h1 : r = adr
    · subst h1
      simp only [update_self]
    · by_cases h2 : r = z.out
      · subst h2
        simp only [update_self, update_of_ne h1, hout0]
      · simp only [update_of_ne h1, update_of_ne h2]
  have hb₀ : Bd B t₀ := by
    rw [ht₀]
    exact hs.update _ (by simp only [length_bin]; nlinarith)
  have h2 := exec_mv (body := body) (Ret := Ret) (n := n + 1) (s := t₁) (a := z.out) (b := adr)
    nd1 (by omega) hb₁ (by rw [e₁]; exact hb₀)
  rw [e₁] at h2
  -- the read and the transducer
  obtain ⟨t₂, ht₂⟩ : ∃ t₂, t₂ = update t₀ a (optBits (inputTapeAt x c.inputPos.val)) := ⟨_, rfl⟩
  have nda : a ≠ adr := fun h => by simp [h] at hd'
  have ht₀a : t₀ a = [] := by rw [ht₀, update_of_ne nda]; exact ha
  have ht₂a : t₂ a = optBits (inputTapeAt x c.inputPos.val) := by rw [ht₂, update_self]
  have hlen2 : (t₂ a).length = 2 := by rw [ht₂a]; cases inputTapeAt x c.inputPos.val <;> rfl
  have hb₂ : Bd B t₂ := by
    rw [ht₂]
    exact hb₀.update _ (by cases inputTapeAt x c.inputPos.val <;> simp [optBits] <;> omega)
  have e₂ : update t₂ a ((t₂ a).drop 2) = t₀ := by
    rw [ht₂a, show (optBits (inputTapeAt x c.inputPos.val)).drop 2 = [] by
      cases inputTapeAt x c.inputPos.val <;> rfl, ht₂, update_idem, ← ht₀a, update_eq_self]
  have hsym : ((decOpts ((t₂ a).take 2)).head?.join) = inputTapeAt x c.inputPos.val := by
    rw [ht₂a]
    cases inputTapeAt x c.inputPos.val with
    | none => rfl
    | some b => rfl
  have hz0 : ∀ r ∈ [z.st, z.tA, z.tB, z.tC, z.out], t₀ r = [] := by
    intro r hr
    have hne : r ≠ adr := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact fun h => by simp [h] at hd'
    rw [ht₀, update_of_ne hne]
    exact hz5 r hr
  have hu0 : t₀ u = code c := by rw [ht₀, update_of_ne (fun h => by simp [h] at hd'), hu]
  have hv0 : t₀ v = code c' := by rw [ht₀, update_of_ne (fun h => by simp [h] at hd'), hv]
  have hnr0 : t₀ nr = bin w (x.length + 1) := by
    rw [ht₀, update_of_ne (fun h => by simp [h] at hd'), hnr]
  have hres0 : t₀ res = s res := by rw [ht₀, update_of_ne (fun h => by simp [h] at hd')]
  have hrun2 := trun_δstep c c' (stepInit (inputTapeAt x c.inputPos.val)) hw (2 * S + 1) le_rfl
  rw [← hu0, ← hv0, ← hnr0] at hrun2
  have h4 := exec_runT (body := body) (Ret := Ret) (n := n + 1) (m := 2 * S + 1) (s := t₀)
    (wa := rowW k State) (wb := rowW k State) (wc := 1) (stepInit (inputTapeAt x c.inputPos.val))
    (δstep k State) (fun q => [accS M q]) hd9' hz0 (Fintype.card_pos (α := Row k State))
    (by rw [hu0, length_code]; rfl) (by omega) hb₀ (E := 0)
    (fun q lt => by unfold δstep; split <;> simp)
    (by rw [hrun2]; simp only [List.length_nil]; nlinarith) (by rw [hres0]; simp; omega)
  rw [hrun2] at h4
  simp only [List.reverse_nil] at h4
  rw [accS_stepK M x c c' hP] at h4
  have h4' : Exec body Ret B (n + 1) (disp a 2 fun bs => runT (stepInit (k := k) (State := State)
      ((decOpts bs).head?.join)) (δstep k State) (fun q => [accS M q]) (rowW k State)
      (rowW k State) 1 u v nr res z) t₂ (update (update t₀ z.out []) res
        ([decide (WStep M x c c')] ++ t₀ res)) :=
    exec_disp a (by omega) 2 _ t₂ _ (by omega) hb₂ (by rw [hsym, e₂]; exact h4)
  -- clearing `adr`
  have hb₄ : Bd B (update (update t₀ z.out []) res ([decide (WStep M x c c')] ++ t₀ res)) :=
    (hb₀.update _ (by simp)).update _ (by rw [hres0]; simp; omega)
  have h5 := exec_clr (body := body) (Ret := Ret) (n := n) adr (by omega) hb₄
  have efin : update (update (update t₀ z.out []) res ([decide (WStep M x c c')] ++ t₀ res))
      adr [] = update s res (decide (WStep M x c c') :: s res) := by
    have ndra : res ≠ adr := fun h => by simp [h] at hd'
    have ndro : z.out ≠ res := fun h => by simp [h] at hd'
    rw [hres0, ht₀]
    funext r
    by_cases h1 : r = adr
    · subst h1
      simp only [update_self, update_of_ne (Ne.symm ndra), hadr]
    · by_cases h2 : r = res
      · subst h2
        simp only [update_self, update_of_ne h1, List.singleton_append]
      · by_cases h3 : r = z.out
        · subst h3
          simp only [update_self, update_of_ne h1, update_of_ne h2, hout0]
        · simp only [update_of_ne h1, update_of_ne h2, update_of_ne h3]
  rw [efin] at h5
  subst ht₂ ht₀ ht₁
  exact ⟨h1, h2, .seq h4' h5⟩

/-- **Effect of `stepTest`.** Let `PosFits |x| S`, $u$ and $v$ hold the codes of $c$ and $c'$,
`nr` a numeral `bin w (|x| + 1)`, and `adr`, `a` be empty. Suppose that `rd`, run at depth $n + 1$
from $s$ with the input head position of $c$ in `adr` (`bin (2S + 1) c.inputPos`), pushes the code
`optBits` of the input symbol `inputTapeAt x c.inputPos` onto `a` and changes nothing else. Then
`stepTest` pushes onto `res` whether `WStep M x c c'`. -/
theorem exec_stepTest (M : MultiTapeNTM k Bool State) (x : List Bool) {S w : ℕ}
    {c c' : WinCfg k State x.length S} {rd : Cmd R J P} {u v nr adr a res : R}
    (hd : ([u, v, nr, adr, a, res] ++ z.regs).Nodup) (hz : z.Clean s) (hP : PosFits x.length S)
    (hu : s u = code c) (hv : s v = code c') (hnr : s nr = bin w (x.length + 1))
    (hw : x.length + 1 < 2 ^ w) (hadr : s adr = []) (ha : s a = []) (hn : n + 8 ≤ B)
    (hs : Bd B s) (hB : rB k State S ≤ B) (hres : (s res).length < B)
    (hrd : Exec body Ret B (n + 1) rd (update s adr (bin (2 * S + 1) c.inputPos.val))
      (update (update s adr (bin (2 * S + 1) c.inputPos.val)) a
        (optBits (inputTapeAt x c.inputPos.val)))) :
    Exec body Ret B n (stepTest M rd u v nr adr a res z) s
      (update s res (decide (WStep M x c c') :: s res)) := by
  obtain ⟨h1, h2, h3⟩ := stepTest_parts M x hd hz hP hu hv hnr hw hadr ha hn hs hB hres
  exact .seq h1 (.seq h2 (.seq hrd h3))

/-- **Every run of `stepTest`.** Under the hypotheses of `exec_stepTest`, if moreover every run of
`rd` from that state ends in the state `exec_stepTest` assumes, then every run of `stepTest`
from $s$ ends in `update s res (decide (WStep M x c c') :: s res)`. -/
theorem stepTest_inv (M : MultiTapeNTM k Bool State) (x : List Bool) {S w : ℕ}
    {c c' : WinCfg k State x.length S} {rd : Cmd R J P} {u v nr adr a res : R}
    (hd : ([u, v, nr, adr, a, res] ++ z.regs).Nodup) (hz : z.Clean s) (hP : PosFits x.length S)
    (hu : s u = code c) (hv : s v = code c') (hnr : s nr = bin w (x.length + 1))
    (hw : x.length + 1 < 2 ^ w) (hadr : s adr = []) (ha : s a = []) (hn : n + 8 ≤ B)
    (hs : Bd B s) (hB : rB k State S ≤ B) (hres : (s res).length < B)
    (hrd : ∀ t' : Regs R,
      Exec body Ret B (n + 1) rd (update s adr (bin (2 * S + 1) c.inputPos.val)) t' →
      t' = update (update s adr (bin (2 * S + 1) c.inputPos.val)) a
        (optBits (inputTapeAt x c.inputPos.val)))
    {s' : Regs R} (h : Exec body Ret B n (stepTest M rd u v nr adr a res z) s s') :
    s' = update s res (decide (WStep M x c c') :: s res) := by
  obtain ⟨h1, h2, h3⟩ := stepTest_parts M x hd hz hP hu hv hnr hw hadr ha hn hs hB hres
  unfold stepTest at h
  cases h with
  | seq g1 g =>
    obtain rfl := Exec.det (noCall_runT _ _ _ _ _ _ _ _ _ _ _) g1 h1
    cases g with
    | seq g2 g =>
      obtain rfl := Exec.det (noCall_mv _ _) g2 h2
      cases g with
      | seq g3 g =>
        obtain rfl := hrd _ g3
        refine Exec.det ?_ g h3
        exact ⟨noCall_disp a 2 _ fun _ => noCall_runT _ _ _ _ _ _ _ _ _ _ _, noCall_clr _⟩

/-! ### The routines are deterministic -/

omit [DecidableEq R] in
/-- **`mkRuler` makes no calls.** -/
theorem noCall_mkRuler (sr ru : R) (z : Scr R) : NoCall (mkRuler sr ru z : Cmd R J P) :=
  ⟨noCall_fill _ _ _ _, trivial, noCall_fill _ _ _ _⟩

omit [DecidableEq R] [DecidableEq State] in
/-- **`firstCode` makes no calls.** -/
theorem noCall_firstCode (ru u : R) (z : Scr R) :
    NoCall (firstCode k State ru u z : Cmd R J P) :=
  ⟨noCall_runT _ _ _ _ _ _ _ _ _ _ _, noCall_mv _ _⟩

omit [DecidableEq R] in
/-- **`nextCode` makes no calls.** -/
theorem noCall_nextCode (u ov : R) (z : Scr R) : NoCall (nextCode u ov z : Cmd R J P) :=
  ⟨noCall_runT _ _ _ _ _ _ _ _ _ _ _, noCall_clr _, noCall_mv _ _⟩

omit [DecidableEq R] [DecidableEq State] in
/-- **`initCode` makes no calls.** -/
theorem noCall_initCode (M : MultiTapeNTM k Bool State) (ru u : R) (z : Scr R) :
    NoCall (initCode M ru u z : Cmd R J P) :=
  ⟨noCall_runT _ _ _ _ _ _ _ _ _ _ _, noCall_mv _ _⟩

omit [DecidableEq R] [DecidableEq State] in
/-- **`validTest` makes no calls.** -/
theorem noCall_validTest (u nr res : R) (z : Scr R) :
    NoCall (validTest k State u nr res z : Cmd R J P) :=
  noCall_runT _ _ _ _ _ _ _ _ _ _ _

omit [DecidableEq R] in
/-- **`eqTest` makes no calls.** -/
theorem noCall_eqTest (u v res : R) (z : Scr R) : NoCall (eqTest u v res z : Cmd R J P) :=
  noCall_runT _ _ _ _ _ _ _ _ _ _ _

omit [DecidableEq R] in
/-- **`accTest` makes no calls.** -/
theorem noCall_accTest (u res : R) (z : Scr R) :
    NoCall (accTest k State u res z : Cmd R J P) :=
  noCall_runT _ _ _ _ _ _ _ _ _ _ _

end Routines

end Cslib.Complexity.ConfigGraph
