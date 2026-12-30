/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.StackProgram.Loops
public import CSLibExt.Computability.Machines.Turing.MultiTape.StackProgram.Simulation

/-!
# Running a machine on a unary word read from the input

A stack program that runs a given machine on the word `1^n`, where `n` is the number of letters of
a grid of the input word (`Grid`).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Turing.MultiTapeTM.StackProgram

open _root_.Turing

variable {K σ Q : Type} [DecidableEq K] {k : ℕ} {x : List Bool} {B : ℕ}

/-- Access to a flag of a register in `σ` that is independent of the part of the register that holds
a simulated machine (`ℓ`): a function that reads the flag and one that replaces it, such that a
replaced flag reads as the new one, a second replacement overrides the first one, and replacing the
flag and replacing the machine do not affect each other. -/
structure FlagLens (σ : Type) {k : ℕ} {Q : Type} (ℓ : SimLens σ k Q) where
  /-- The flag of a register. -/
  get : σ → Bool
  /-- A register with the flag replaced. -/
  put : σ → Bool → σ
  /-- A flag that has been replaced reads as the new one. -/
  get_put : ∀ r b, get (put r b) = b
  /-- A second replacement overrides the first one. -/
  put_put : ∀ r b b', put (put r b) b' = put r b'
  /-- Replacing the machine does not change the flag. -/
  get_sim : ∀ r m, get (ℓ.put r m) = get r
  /-- The flag and the machine can be replaced in either order. -/
  put_sim : ∀ r m b, put (ℓ.put r m) b = ℓ.put (put r b) m

/- The virtual symbol of `1^n`. -/
private def unarySym (_ : σ) (i : Option Bool) (_ : K → Option Bool) : Option Bool :=
  if i = some true then some true else none

/- A move of the virtual input head on `1^n`. -/
private def unaryMove {ℓ : SimLens σ k Q} (φ : FlagLens σ ℓ) (step : ℕ) : Prog K σ :=
  .ite (fun r _ _ => decide ((ℓ.get r).2.2 = 1))
    (.ite (fun r _ _ => φ.get r) (moveP 1 ;; regP fun r _ _ => φ.put r false)
      (.ite (fun _ i _ => decide (i = some true)) (rangeP (fun _ => moveP 1) step) skip))
    (.ite (fun r _ _ => decide ((ℓ.get r).2.2 = -1))
      (.ite (fun r _ _ => φ.get r) skip
        (rangeP (fun _ => moveP (-1)) step ;; regP fun r i _ => φ.put r i.isNone)) skip)

/-- **Running a machine on `1^n`.** The program over finitely many stacks that runs the machine `tm`
on the word `1^n`, made of `n` letters `true`, when the input word has a grid of `n` letters with
step `step`: the input head is on letter `i` of the grid when that of `tm` is on letter `i` of
`1^n`. The output of `tm` is pushed on the stack `cap`, the stacks `w a` hold its work tapes, and
`φ` gives access to a flag of the register that tells whether its input head is at position `0`. -/
@[no_expose] noncomputable def unarySimP [Fintype K] (tm : MultiTapeTM k Bool Q) {ℓ : SimLens σ k Q}
    (φ : FlagLens σ ℓ) (w : SimKey k → K) (cap : K) (step : ℕ) : Prog K σ :=
  simP tm ℓ w cap unarySym (unaryMove φ step) (rewindP ;; regP fun r _ _ => φ.put r false)

section Laws

variable {ℓ : SimLens σ k Q} {φ : FlagLens σ ℓ} {w : SimKey k → K} {cap : K} {n step : ℕ}

/- The position of the input head for each position of the virtual input head. -/
private def Grid.vpos (hx : Grid x n step) (p : ℕ) : Fin (x.length + 2) :=
  if p = 0 then 0 else hx.pos (p - 1)

/- The store for each position of the virtual input head. -/
private def unaryBase (φ : FlagLens σ ℓ) (hx : Grid x n step) (S : Store K σ x) (p : ℕ) :
    Store K σ x :=
  (S.setReg (φ.put S.reg (decide (p = 0)))).setPos (hx.vpos p)

private lemma val_vpos (hx : Grid x n step) {p : ℕ} (hp : p ≤ n + 1) :
    (hx.vpos p).val = if p = 0 then 0 else step * (p - 1) + 1 := by
  unfold Grid.vpos
  split_ifs with h
  · rfl
  · have := hx.mul_le (by omega : p - 1 ≤ n)
    simp only [Grid.pos]
    omega

private lemma inputAt_vpos (hx : Grid x n step) {p : ℕ} (hp : p ≤ n + 1) (h0 : p ≠ 0) :
    inputAt x (hx.vpos p) = some true ↔ p ≤ n := by
  unfold Grid.vpos
  rw [ite_eq_right h0, hx.inputAt_pos (by omega)]
  constructor
  · intro h
    by_contra hpn
    obtain rfl : p = n + 1 := by omega
    exact hx.stop h
  · intro h
    exact hx.letter _ (by omega)

private lemma unary_sym (hx : Grid x n step) (S : Store K σ x) (p : ℕ) (hp : p ≤ n + 1)
    (m : SimReg k Q) (W : SimKey k → List Bool) (o : List Bool) :
    (simStore ℓ w cap (unaryBase φ hx S p) m W o).eval unarySym =
      if p = 0 then none else if p ≤ n then some true else none := by
  change (if inputAt x (hx.vpos p) = some true then some true else none) = _
  by_cases h0 : p = 0
  · subst h0
    simp [Grid.vpos, inputAt]
  · rw [ite_eq_right h0]
    exact ite_congr (propext (inputAt_vpos hx hp h0)) (fun _ => rfl) fun _ => rfl

private lemma unary_flag (hx : Grid x n step) (S : Store K σ x) (p : ℕ) (m : SimReg k Q)
    (W : SimKey k → List Bool) (o : List Bool) :
    φ.get (simStore ℓ w cap (unaryBase φ hx S p) m W o).reg = decide (p = 0) := by
  change φ.get (ℓ.put (φ.put S.reg _) m) = _
  rw [φ.get_sim, φ.get_put]

/- Moving the input head and setting the flag gives the store of another virtual position. -/
private lemma unary_store (hx : Grid x n step) (S : Store K σ x) (p p' : ℕ) (m : SimReg k Q)
    (W : SimKey k → List Bool) (o : List Bool) {q : Fin (x.length + 2)} (hq : q = hx.vpos p') :
    simStore ℓ w cap (unaryBase φ hx S p') m W o =
      ((simStore ℓ w cap (unaryBase φ hx S p) m W o).setPos q).setReg
        (φ.put (simStore ℓ w cap (unaryBase φ hx S p) m W o).reg (decide (p' = 0))) := by
  subst hq
  refine Store.ext ?_ rfl rfl rfl
  change ℓ.put (φ.put S.reg _) m = φ.put (ℓ.put (φ.put S.reg _) m) _
  rw [φ.put_sim, φ.put_put]

private lemma exec_unaryMove (hstep : 1 ≤ step) (hx : Grid x n step) (S : Store K σ x) {p : ℕ}
    (hp : p ≤ n + 1) (m : SimReg k Q) (W : SimKey k → List Bool) (o : List Bool)
    (hF : (simStore ℓ w cap (unaryBase φ hx S p) m W o).Fits B) :
    Exec x B (unaryMove φ step) (simStore ℓ w cap (unaryBase φ hx S p) m W o)
      (simStore ℓ w cap (unaryBase φ hx S
        (match m.2.2 with
          | .zero => p
          | .pos => if p = n + 1 then p else p + 1
          | .neg => p - 1)) m W o) := by
  have hget : (ℓ.get (simStore ℓ w cap (unaryBase φ hx S p) m W o).reg).2.2 = m.2.2 := by
    rw [simStore_get]
  have hflag := unary_flag (w := w) (cap := cap) (φ := φ) hx S p m W o
  have hpos : (simStore ℓ w cap (unaryBase φ hx S p) m W o).pos = hx.vpos p := rfl
  cases hd : m.2.2 with
  | zero =>
    refine .iteF hF ?_ (.iteF hF ?_ (exec_skip hF))
    · simp only [Store.eval, hget, hd]; rfl
    · simp only [Store.eval, hget, hd]; rfl
  | pos =>
    refine .iteT hF (by simp only [Store.eval, hget, hd]; rfl) ?_
    by_cases h0 : p = 0
    · subst h0
      refine .iteT hF (by simp only [Store.eval, hflag]; rfl) ?_
      have h1 := exec_moveP (d := 1) hF
      refine .seq h1 ((exec_regP h1.fits.2).congr rfl ?_)
      dsimp only
      rw [ite_eq_right (by omega)]
      refine unary_store hx S 0 1 m W o ?_
      refine Fin.ext ?_
      rw [hpos, val_move_pos, val_vpos hx (by omega), val_vpos hx (by omega)]
      simp
    · refine .iteF hF (by simp only [Store.eval, hflag]; simp [h0]) ?_
      by_cases hpn : p = n + 1
      · refine .iteF hF ?_ ((exec_skip hF).congr rfl ?_)
        · have := (inputAt_vpos hx hp h0).not.mpr (by omega)
          simpa [Store.eval, hpos] using this
        · dsimp only
          rw [ite_eq_left hpn]
      · refine .iteT hF ?_ ?_
        · have := (inputAt_vpos hx hp h0).mpr (by omega)
          simpa [Store.eval, hpos] using this
        · refine (exec_moves step hF).congr rfl ?_
          dsimp only
          rw [ite_eq_right hpn]
          refine (unary_store hx S p (p + 1) m W o (q := (fun p => moveInputPos p 1)^[step]
            (hx.vpos p)) ?_).trans ?_
          · refine Fin.ext ?_
            have h1 := hx.mul_le (by omega : p ≤ n)
            have h2 : step * p = step * (p - 1) + step := by
              rw [← Nat.mul_succ]; congr 1; omega
            have h3 : step * (p + 1 - 1) = step * p := rfl
            rw [iterate_move_pos _ _ (by rw [val_vpos hx hp, ite_eq_right h0]; omega),
              val_vpos hx hp, val_vpos hx (by omega), ite_eq_right h0, ite_eq_right (by omega), h3]
            omega
          · refine Store.ext ?_ rfl rfl rfl
            change φ.put (ℓ.put (φ.put S.reg _) m) _ = ℓ.put (φ.put S.reg _) m
            rw [φ.put_sim, φ.put_put, decide_eq_false h0, decide_eq_false (by omega : ¬ p + 1 = 0)]
  | neg =>
    refine .iteF hF (by simp only [Store.eval, hget, hd]; rfl)
      (.iteT hF (by simp only [Store.eval, hget, hd]; rfl) ?_)
    by_cases h0 : p = 0
    · subst h0
      exact .iteT hF (by simp only [Store.eval, hflag]; rfl) (exec_skip hF)
    · refine .iteF hF (by simp only [Store.eval, hflag]; simp [h0]) ?_
      have h1 := exec_moves (d := -1) step hF
      have h2 : (fun p => moveInputPos p (-1))^[step] (hx.vpos p) = hx.vpos (p - 1) := by
        refine Fin.ext ?_
        rw [iterate_move_neg, val_vpos hx hp, val_vpos hx (by omega), ite_eq_right h0]
        by_cases hp1 : p = 1
        · subst hp1; simp; omega
        · have h3 : step * (p - 1) = step * (p - 1 - 1) + step := by
            rw [← Nat.mul_succ]; congr 1; omega
          rw [ite_eq_right (by omega)]
          omega
      rw [hpos, h2] at h1
      refine .seq h1 ((exec_regP h1.fits.2).congr rfl ?_)
      refine (unary_store hx S p (p - 1) m W o rfl).trans ?_
      refine Store.ext ?_ rfl rfl rfl
      have h3 : (inputAt x (hx.vpos (p - 1))).isNone = decide (p - 1 = 0) := by
        by_cases hp1 : p - 1 = 0
        · rw [hp1]; simp [Grid.vpos, inputAt]
        · rw [(inputAt_vpos hx (by omega) hp1).mpr (by omega)]
          simp [hp1]
      change φ.put _ (decide (p - 1 = 0)) = φ.put _ (inputAt x (hx.vpos (p - 1))).isNone
      rw [h3]
      rfl

/-- **Execution of a machine on `1^n`.** Let there be finitely many stacks, let the input word have
a grid of `n` letters with step `step ≥ 1`, and let the machine `tm` compute `out` on the word
`1^n`, made of `n` letters `true`, in space `s`, where `2 * s + 1 ≤ B` and `out` has length at most
`B`. Let `S` be a store whose stacks have length at most `B`, the input head being at position `1`,
the register holding no machine, that is, no state and no pending moves, and the flag `false`, and
the stack `cap` and the stacks `w a` being empty, where `w` is injective and `cap` none of the
stacks `w a`. The program `unarySimP tm φ w cap step` leaves the reversal of `out` on `cap` and
changes nothing else, every stack staying of length at most `B`. -/
theorem exec_unarySimP [Fintype K] {tm : MultiTapeTM k Bool Q} (hw : Function.Injective w)
    (hcap : ∀ a, w a ≠ cap) (hstep : 1 ≤ step) (hx : Grid x n step) {S : Store K σ x}
    (hS : S.Fits B) (hpos : S.pos = 1) (hSw : ∀ a, S.stk (w a) = []) (hSc : S.stk cap = [])
    (hreg : ℓ.put (φ.put S.reg false) (none, fun _ => 0, 0) = S.reg) {s : ℕ}
    (hs : tm.RunsInSpace (List.replicate n true) s) (hB : 2 * s + 1 ≤ B) {out : List Bool}
    (hT : tm.Computes (List.replicate n true) out) (ho : out.length ≤ B) :
    Exec x B (unarySimP tm φ w cap step) S (S.set cap out.reverse) := by
  have hlen : (List.replicate n true).length = n := List.length_replicate
  have hin : ∀ p : Fin ((List.replicate n true).length + 2),
      inputAt (List.replicate n true) p =
        if p.val = 0 then none else if p.val ≤ n then some true else none := by
    intro p
    unfold inputAt
    refine ite_congr rfl (fun _ => rfl) fun h => ?_
    rw [List.getElem?_replicate]
    exact ite_congr (by simp; omega) (fun _ => rfl) fun _ => rfl
  have hplt : ∀ p : Fin ((List.replicate n true).length + 2), p.val ≤ n + 1 := by
    intro p
    have := p.isLt
    omega
  have hone : (1 : Fin ((List.replicate n true).length + 2)).val = 1 := rfl
  have key := exec_simP (tm := tm) (ℓ := ℓ) (w := w) (cap := cap) (B := B) (x := x)
    (v := List.replicate n true) (vs := unarySym) (vm := unaryMove φ step)
    (vr := rewindP ;; regP fun r _ _ => φ.put r false) (b := fun p => unaryBase φ hx S p.val)
    hw hcap (fun _ => hS) (fun p m W o => by rw [unary_sym hx S _ (hplt p), hin p])
    (fun p m W o hF => by
      have h := exec_unaryMove hstep hx S (hplt p) m W o hF
      refine h.congr rfl ?_
      congr 2
      cases hd : m.2.2 with
      | zero => exact congrArg Fin.val (moveInputPos_zero p)
      | pos =>
        refine (val_move_pos p).trans ?_
        dsimp only
        split_ifs <;> omega
      | neg => exact val_move_neg p)
    (fun p m W o hF => by
      have h1 := exec_rewindP hF
      refine .seq h1 ((exec_regP h1.fits.2).congr rfl ?_)
      refine unary_store hx S p 1 m W o ?_
      rw [Grid.vpos, ite_eq_right one_ne_zero, Nat.sub_self, hx.pos_zero])
    hs hB hT (o := []) (by simpa using ho) (none, fun _ => 0, 0)
  refine key.congr ?_ ?_
  · refine Store.ext hreg.symm (funext fun j => ?_) ?_ rfl
    · by_cases hj : ∃ a, w a = j
      · obtain ⟨a, rfl⟩ := hj
        rw [simStore_w hw, hSw]
      · by_cases hjc : j = cap
        · subst hjc
          rw [simStore_cap hcap, hSc]
        · rw [simStore_other (fun a ha => hj ⟨a, ha⟩) hjc]
          rfl
    · change S.pos = hx.vpos 1
      rw [hpos, Grid.vpos, ite_eq_right one_ne_zero, Nat.sub_self, hx.pos_zero]
  · refine Store.ext hreg.symm (funext fun j => ?_) ?_ rfl
    · by_cases hj : ∃ a, w a = j
      · obtain ⟨a, rfl⟩ := hj
        rw [simStore_w hw, Store.set_stk, ite_eq_right (hcap a), hSw]
      · by_cases hjc : j = cap
        · subst hjc
          rw [simStore_cap hcap, Store.set_stk, ite_eq_left rfl, List.append_nil]
        · rw [simStore_other (fun a ha => hj ⟨a, ha⟩) hjc, Store.set_stk, ite_eq_right hjc]
          rfl
    · change S.pos = hx.vpos 1
      rw [hpos, Grid.vpos, ite_eq_right one_ne_zero, Nat.sub_self, hx.pos_zero]

end Laws

end Cslib.Turing.MultiTapeTM.StackProgram
