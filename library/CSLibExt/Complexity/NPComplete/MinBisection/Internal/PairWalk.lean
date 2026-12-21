/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinBisection.Internal.PairRow
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Walk
import Mathlib.Tactic.FinCases

/-! # Reverse triangular walk emitting Group 1 edges of the MINIMUM BISECTION reduction -/

@[expose] public section

namespace Cslib.Complexity.MinBisection.Internal.PairWalk

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueWalk (revPairsPrefix revPairs_eq)
open Cslib.Complexity.MinBisection.Internal.Correct (pairEdges graphEdges bitEncode_list_append)

/- Applying `pairEdges` across a zipped pair-bit stream. -/
private def pairFlat (n : ℕ) (ps : List (ℕ × ℕ)) (xs : List Bool) : List (ℕ × ℕ) :=
  (ps.zip xs).flatMap fun pb => pairEdges n pb.1 pb.2

private theorem pairFlat_append (n : ℕ) {ps qs : List (ℕ × ℕ)} {xs ys : List Bool}
    (h : ps.length = xs.length) :
    pairFlat n (ps ++ qs) (xs ++ ys) = pairFlat n ps xs ++ pairFlat n qs ys := by
  simp [pairFlat, List.zip_append h, List.flatMap_append]

private theorem bitEncode_pairEdges (n : ℕ) (i j : ℕ) (b : Bool) (out : List Bool) :
    (if b then delimit (bitEncode (i, j)) ++ out
      else delimit (bitEncode (j, n + i)) ++ delimit (bitEncode (i, n + j)) ++ out) =
    bitEncode (pairEdges n (i, j) b) ++ out := by
  cases b with
  | true =>
    change delimit (bitEncode (i, j)) ++ out = (delimit (bitEncode (i, j)) ++ []) ++ out
    simp
  | false =>
    change delimit (bitEncode (j, n + i)) ++ delimit (bitEncode (i, n + j)) ++ out =
      (delimit (bitEncode (j, n + i)) ++ (delimit (bitEncode (i, n + j)) ++ [])) ++ out
    simp [List.append_assoc]

private theorem row_eq (n i j : ℕ) (xs out : List Bool) :
    PairRow.row n i j xs out =
      bitEncode (pairFlat n ((List.range' j xs.length).map (i, ·)).reverse xs.reverse) ++ out := by
  induction xs generalizing j out with
  | nil => rfl
  | cons b xs ih =>
    rw [PairRow.row, bitEncode_pairEdges, ih, ← List.append_assoc, ← bitEncode_list_append]
    congr 2
    rw [List.length_cons, List.range'_succ, List.map_cons, List.reverse_cons, List.reverse_cons]
    have hlen : (((List.range' (j + 1) xs.length).map (i, ·)).reverse).length =
        xs.reverse.length := by simp
    rw [pairFlat_append n hlen]
    simp [pairFlat]

/- Pure stream output of the reverse triangular walk over the first `i` rows. -/
def emitPrefix (n : ℕ) : ℕ → List Bool → List Bool → List Bool
  | 0, _, out => out
  | i + 1, bits, out =>
    let d := n - (i + 1)
    emitPrefix n i (bits.drop d) (PairRow.row n i (i + 1) (bits.take d) out)

private theorem prefix_eq (n i : ℕ) (bits out : List Bool)
    (h : bits.length = (revPairsPrefix n i).length) :
    emitPrefix n i bits out =
      bitEncode (pairFlat n (revPairsPrefix n i).reverse bits.reverse) ++ out := by
  induction i generalizing bits out with
  | zero => rfl
  | succ i ih =>
    let d := n - (i + 1)
    have hlen : bits.length = d + (revPairsPrefix n i).length := by
      simpa [revPairsPrefix, d] using h
    have htake : (bits.take d).length = d := by
      simp [Nat.min_eq_left (by omega : d ≤ bits.length)]
    have hdrop : (bits.drop d).length = (revPairsPrefix n i).length := by
      simp [hlen]
    change emitPrefix n i (bits.drop d) (PairRow.row n i (i + 1) (bits.take d) out) = _
    rw [ih _ _ hdrop, row_eq, htake, ← List.append_assoc, ← bitEncode_list_append]
    congr 2
    have hrevlen : (revPairsPrefix n i).reverse.length = (bits.drop d).reverse.length := by
      simp [hdrop]
    rw [revPairsPrefix, List.reverse_append, ← pairFlat_append n hrevlen]
    congr 1
    rw [← List.reverse_append, List.take_append_drop]

/- The full walk prepends `bitEncode (graphEdges n bits)` onto `out`. -/
public theorem emitPrefix_eq (n : ℕ) (bits out : List Bool) (h : bits.length = (pairs n).length) :
    emitPrefix n n bits.reverse out = bitEncode (graphEdges n bits) ++ out := by
  rw [prefix_eq n n bits.reverse out (by simpa [revPairs_eq] using h), revPairs_eq,
    List.reverse_reverse, List.reverse_reverse]
  rfl

/- Row machine plus row-length counter `d` and scratch `temp`. -/
inductive K | r (k : PairRow.K) | d | temp
  deriving DecidableEq

def kEquiv : K ≃ PairRow.K ⊕ Bool where
  toFun | .r k => .inl k | .d => .inr false | .temp => .inr true
  invFun | .inl k => .r k | .inr false => .d | .inr true => .temp
  left_inv k := by cases k <;> rfl
  right_inv x := by rcases x with _ | (_ | _) <;> rfl

instance instFintypeK : Fintype K := Fintype.ofEquiv _ kEquiv.symm

@[reducible] def Γ : K → Type
  | .r k => PairRow.Γ k
  | .d | .temp => Sym

inductive Lab | head | cpJ | restoreJ | incJ | cpD | restoreD | row (l : PairRow.Lab)
  | reset | incD | done
  deriving DecidableEq

def labEquiv : Lab ≃ PairRow.Lab ⊕ Fin 9 where
  toFun
    | .row l => .inl l | .head => .inr 0 | .cpJ => .inr 1 | .restoreJ => .inr 2
    | .incJ => .inr 3 | .cpD => .inr 4 | .restoreD => .inr 5 | .reset => .inr 6
    | .incD => .inr 7 | .done => .inr 8
  invFun
    | .inl l => .row l | .inr 0 => .head | .inr 1 => .cpJ | .inr 2 => .restoreJ
    | .inr 3 => .incJ | .inr 4 => .cpD | .inr 5 => .restoreD | .inr 6 => .reset
    | .inr 7 => .incD | .inr 8 => .done
  left_inv l := by cases l <;> rfl
  right_inv x := by rcases x with _ | i <;> [rfl; fin_cases i <;> rfl]

instance instFintypeLab : Fintype Lab := Fintype.ofEquiv _ labEquiv.symm

def emb : SEmb PairRow.Γ Γ where
  e := K.r
  inj _ _ h := K.r.inj h
  ι _ := Equiv.refl _

def redirect : PairRow.Lab → Lab
  | .done => .reset
  | l => .row l

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .head => decr (.r .i) .done .cpJ
  | .cpJ => xfer (.r .i) [⟨.r .j, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .cpJ .restoreJ
  | .restoreJ => xfer .temp [⟨.r .i, EmitSS.U⟩] .restoreJ .incJ
  | .incJ => incr (.r .j) EmitSS.U .cpD
  | .cpD => xfer .d [⟨.r .left, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .cpD .restoreD
  | .restoreD => xfer .temp [⟨.d, EmitSS.U⟩] .restoreD (.row .head)
  | .row l => mapS emb redirect (PairRow.prog l)
  | .reset => xfer (.r .j) [] .reset .incD
  | .incD => incr .d EmitSS.U .head
  | .done => .halt

private theorem embeds : Embeds emb redirect PairRow.prog prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/- Exact stack layout at row boundaries. -/
def st (bits : List Bool) (n i j left d : ℕ) (out : List Bool) : (k : K) → List (Γ k)
  | .r k => PairRow.st bits n i j left out k
  | .d => cnt EmitSS.U d
  | .temp => []

private theorem st_update_i (bits out : List Bool) (n i i' j l d : ℕ) :
    update (st bits n i j l d out) (.r .i) (cnt EmitSS.U i') = st bits n i' j l d out := by
  funext k
  cases k with
  | r k => cases k <;> simp [st, PairRow.st]
  | d | temp => rfl

private theorem st_update_j (bits out : List Bool) (n i j j' l d : ℕ) :
    update (st bits n i j l d out) (.r .j) (cnt EmitSS.U j') = st bits n i j' l d out := by
  funext k
  cases k with
  | r k => cases k <;> simp [st, PairRow.st]
  | d | temp => rfl

private theorem st_update_l (bits out : List Bool) (n i j l l' d : ℕ) :
    update (st bits n i j l d out) (.r .left) (cnt EmitSS.U l') = st bits n i j l' d out := by
  funext k
  cases k with
  | r k => cases k <;> simp [st, PairRow.st]
  | d | temp => rfl

private theorem st_update_d (bits out : List Bool) (n i j l d d' : ℕ) :
    update (st bits n i j l d out) .d (cnt EmitSS.U d') = st bits n i j l d' out := by
  funext k
  cases k <;> simp [st]

private theorem row_full (n i j d : ℕ) (bs rest out : List Bool) (h : bs.length = d)
    (v : Bool) :
    ∃ w, RunLe prog (d * (1432 * (n + i + j + d) + 1247) + 1)
      ⟨some (.row .head), v, st (bs ++ rest) n i j d d out⟩
      ⟨some .reset, w, st rest n i (j + d) 0 d (PairRow.row n i j bs out)⟩ := by
  subst d
  obtain ⟨w, hrun⟩ := PairRow.run n i j bs rest out v
  obtain ⟨T, h₁, h₂, h₃⟩ := runLe_embed redirect embeds hrun
    (S' := st (bs ++ rest) n i j bs.length bs.length out) (by
      intro k; exact (List.map_id _).symm)
  have he : T = st rest n i (j + bs.length) 0 bs.length (PairRow.row n i j bs out) := by
    funext k
    cases k with
    | r k => exact (h₂ k).trans (List.map_id _)
    | d | temp => exact h₃ _ (by intro k; simp [emb])
  exact ⟨w, he ▸ h₁⟩

private theorem run_one (n i d : ℕ) (bs rest out : List Bool) (h : bs.length = d) (v : Bool) :
    ∃ w, RunLe prog (d * (1432 * (n + i + (i + 1) + d) + 1247) + (3 * i + 3 * d + 10))
      ⟨some .head, v, st (bs ++ rest) n (i + 1) 0 0 d out⟩
      ⟨some .head, w, st rest n i 0 0 (d + 1) (PairRow.row n i (i + 1) bs out)⟩ := by
  let x := bs ++ rest
  have r₁ : Run prog 1 ⟨some .head, v, st x n (i + 1) 0 0 d out⟩
      ⟨some .cpJ, true, st x n i 0 0 d out⟩ := by
    rw [← st_update_i x out n (i + 1) i 0 0 d]
    exact decr_run_cnt (M := prog) (self := .head) rfl v rfl
  have r₂ := copy_run (M := prog) (l₁ := .cpJ) (l₂ := .restoreJ) (next := .incJ)
    rfl rfl (by decide) (by decide) (by decide) i 0 true (st x n i 0 0 d out) rfl rfl rfl
  rw [show i + 0 = i from rfl, st_update_j] at r₂
  have r₃ := incr_run (M := prog) (self := .incJ) rfl false (st x n i i 0 d out)
  change Run prog 1 ⟨some .incJ, false, st x n i i 0 d out⟩
    ⟨some .cpD, false, update (st x n i i 0 d out) (.r .j) (cnt EmitSS.U (i + 1))⟩ at r₃
  rw [st_update_j] at r₃
  have r₄ := copy_run (M := prog) (l₁ := .cpD) (l₂ := .restoreD) (next := .row .head)
    rfl rfl (by decide) (by decide) (by decide) d 0 false (st x n i (i + 1) 0 d out) rfl rfl rfl
  rw [show d + 0 = d from rfl, st_update_l] at r₄
  obtain ⟨w, r₅⟩ := row_full n i (i + 1) d bs rest out h (Flag.tag false)
  let out' := PairRow.row n i (i + 1) bs out
  have r₆ := xfer_run (M := prog) (self := .reset) rfl (by simp) (by simp) EmitSS.U (i + 1 + d)
    w (st rest n i (i + 1 + d) 0 d out') rfl
  change Run prog (i + 1 + d + 1) _ ⟨some .incD, Flag.tag false,
    update (st rest n i (i + 1 + d) 0 d out') (.r .j) (cnt EmitSS.U 0)⟩ at r₆
  rw [st_update_j] at r₆
  have r₇ := incr_run (M := prog) (self := .incD) rfl false (st rest n i 0 0 d out')
  change Run prog 1 _ ⟨some .head, false,
    update (st rest n i 0 0 d out') .d (cnt EmitSS.U (d + 1))⟩ at r₇
  rw [st_update_d] at r₇
  refine ⟨false, ((((r₁.trans r₂).trans r₃).trans r₄).le le_rfl |>.trans r₅
    |>.trans ((r₆.trans r₇).le le_rfl)).mono (by omega)⟩

/- Full triangular walk in cubic time in `n`. -/
public theorem run (n i : ℕ) (hi : i ≤ n) (bits out : List Bool) (v : Bool)
    (h : bits.length = (revPairsPrefix n i).length) :
    ∃ w, RunLe prog (i * (n * (4296 * n + 1247) + (6 * n + 10)) + 1)
      ⟨some .head, v, st bits n i 0 0 (n - i) out⟩
      ⟨some .done, w, st [] n 0 0 0 n (emitPrefix n i bits out)⟩ := by
  induction i generalizing bits out v with
  | zero =>
    have hb : bits = [] := List.eq_nil_of_length_eq_zero h
    subst bits
    refine ⟨Flag.tag false, ?_⟩
    simpa only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, emitPrefix] using
      (decr_run_zero (M := prog) (self := .head) rfl v (S := st [] n 0 0 0 n out) rfl).le le_rfl
  | succ i ih =>
    let d := n - (i + 1)
    have hlen : bits.length = d + (revPairsPrefix n i).length := by
      simpa [revPairsPrefix, d] using h
    have htake : (bits.take d).length = d := by
      simp [Nat.min_eq_left (by omega : d ≤ bits.length)]
    have hdrop : (bits.drop d).length = (revPairsPrefix n i).length := by simp [hlen]
    obtain ⟨w, h₁⟩ := run_one n i d (bits.take d) (bits.drop d) out htake v
    rw [List.take_append_drop, show d + 1 = n - i by dsimp [d]; omega] at h₁
    obtain ⟨w', h₂⟩ :=
      ih (by omega) (bits.drop d) (PairRow.row n i (i + 1) (bits.take d) out) w hdrop
    have hd : d ≤ n := Nat.sub_le _ _
    have hf : 1432 * (n + i + (i + 1) + d) + 1247 ≤ 4296 * n + 1247 := by dsimp [d]; omega
    have hprod := Nat.mul_le_mul hd hf
    have hlocal := Nat.add_le_add hprod (show 3 * i + 3 * d + 10 ≤ 6 * n + 10 by omega)
    refine ⟨w', (h₁.trans h₂).mono ?_⟩
    rw [Nat.succ_mul i]
    let B := n * (4296 * n + 1247) + (6 * n + 10)
    exact (Nat.add_le_add_right hlocal (i * B + 1)).trans_eq (by
      change B + (i * B + 1) = i * B + B + 1
      ac_rfl)

end Cslib.Complexity.MinBisection.Internal.PairWalk
