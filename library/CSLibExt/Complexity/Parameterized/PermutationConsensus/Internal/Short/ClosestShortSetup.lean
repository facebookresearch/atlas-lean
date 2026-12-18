/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestPositionMask
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestNeighborhoodMaskTM
public import Mathlib.Tactic.DeriveFintype

/-! # Closest Short Setup -/

@[expose] public section

namespace Cslib.Complexity.ClosestShortSetup

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding ClosestValidityTools

set_option autoImplicit false

/- The source rows and the produced raw mask live in the position workspace. The widened
mask is emitted to the neighborhood workspace. The three extra stacks are unary counters. -/
inductive K | pos (k : ClosestPositionMask.K) | near (k : ClosestNeighborhoodMask.K)
  | allowance | spent | compareFuel
  deriving DecidableEq, Fintype

/- Two embedded components, a tripler, a compare loop, and exact cleanup on either exit. -/
inductive Lab | pos (l : ClosestPositionMask.Lab) | near (l : ClosestNeighborhoodMask.Lab)
  | triple | restore | compare | compareDone (ok : Bool) | clearMask (ok : Bool)
  | clearRadius (ok : Bool) | done (ok : Bool)
  deriving DecidableEq, Fintype

def posEmb : SEmb (fun _ : ClosestPositionMask.K => Bool) (fun _ : K => Bool) where
  e := K.pos
  inj _ _ h := K.pos.inj h
  ι _ := Equiv.refl Bool

def nearKey : ClosestNeighborhoodMask.K → K
  | .source => .pos .output
  | k => .near k

def nearEmb : SEmb (fun _ : ClosestNeighborhoodMask.K => Bool) (fun _ : K => Bool) where
  e := nearKey
  inj a b h := by cases a <;> cases b <;> simp_all [nearKey]
  ι _ := Equiv.refl Bool

def posLabel : ClosestPositionMask.Lab → Lab
  | .good => .triple
  | .bad => .done false
  | l => .pos l

def nearLabel : ClosestNeighborhoodMask.Lab → Lab
  | .done => .clearMask true
  | l => .near l

/- The initial unary allowance is copied into two tripled counters. The comparison spends
only `compareFuel`; the widening radius is never consumed here. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .pos l => mapS posEmb posLabel (ClosestPositionMask.prog l)
  | .near l => mapS nearEmb nearLabel (ClosestNeighborhoodMask.prog l)
  | .triple => .peek .allowance (fun _ q => q.isSome) <| .branch id
      (.pop .allowance (fun _ _ => false) <| .push .spent (fun _ => true) <|
        .push (.near .radius) (fun _ => true) <| .push (.near .radius) (fun _ => true) <|
        .push (.near .radius) (fun _ => true) <| .push .compareFuel (fun _ => true) <|
        .push .compareFuel (fun _ => true) <| .push .compareFuel (fun _ => true) <|
        .goto fun _ => .triple)
      (.goto fun _ => .restore)
  | .restore => moveB .spent .allowance some id .restore .compare
  | .compare => .peek (.pos .count) (fun _ q => q.isSome) <| .branch id
      (.peek .compareFuel (fun _ q => q.isSome) <| .branch id
        (.pop (.pos .count) (fun _ _ => false) <| .pop .compareFuel (fun _ _ => false) <|
          .goto fun _ => .compare)
        (.goto fun _ => .compareDone false))
      (.goto fun _ => .compareDone true)
  | .compareDone true => cleanS [.compareFuel] (.compareDone true) (.near .copyMask)
  | .compareDone false => cleanS [.pos .count] (.compareDone false) (.clearMask false)
  | .clearMask ok => cleanS [.pos .output] (.clearMask ok) (.clearRadius ok)
  | .clearRadius ok => cleanS [.near .radius] (.clearRadius ok) (.done ok)
  | .done _ => .halt

/- The first embedded row scan is the entry point. -/
abbrev start : Lab := .pos ClosestPositionMask.start

private lemma embeds_pos : Embeds posEmb posLabel ClosestPositionMask.prog prog := by
  intro l
  cases l with
  | good | bad => exact Or.inr rfl
  | _ => exact Or.inl rfl

private lemma embeds_near : Embeds nearEmb nearLabel ClosestNeighborhoodMask.prog prog := by
  intro l
  cases l with
  | done => exact Or.inr rfl
  | _ => exact Or.inl rfl

/- Phase-boundary stacks: the owned temporaries of each embedded program are empty. -/
def st (x y mask out : List Bool) (allow spent rad fuel count : ℕ) : K → List Bool
  | .pos k => ClosestPositionMask.initial x y mask count k
  | .near k => ClosestNeighborhoodMask.initial [] rad out k
  | .allowance => List.replicate allow true
  | .spent => List.replicate spent true
  | .compareFuel => List.replicate fuel true

/- On entry and exit only the rows, allowance and output suffix are populated. -/
abbrev initial (x y : List Bool) (b : ℕ) (out : List Bool) : K → List Bool :=
  st x y [] out b 0 0 0 0

variable (x y m o : List Bool) (b u t f c : ℕ)

private lemma triple_step (v : Bool) :
    Run prog 1 ⟨some .triple, v, st x y m o (b + 1) u t f c⟩
      ⟨some .triple, false, st x y m o b (u + 1) (t + 3) (f + 3) c⟩ := by
  apply Run.single
  apply congrArg (fun S => (⟨some Lab.triple, false, S⟩ : TM2.Cfg _ Lab Bool))
  funext k
  cases k with
  | near j => cases j <;> rfl
  | _ => rfl

/- Tripling makes two copies of the increment `3*b`, spending `b` counter symbols into
`spent`. No row, mask, or output bits are examined or changed. -/
lemma triple_run (v : Bool) :
    Run prog (b + 1) ⟨some .triple, v, st x y m o b u t f c⟩
      ⟨some .restore, false, st x y m o 0 (u + b) (t + 3 * b) (f + 3 * b) c⟩ := by
  induction b generalizing u t f v with
  | zero => exact Run.single rfl
  | succ b ih =>
    have h := (triple_step x y m o b u t f c v).trans (ih (u + 1) (t + 3) (f + 3) false)
    have hu : u + 1 + b = u + (b + 1) := by omega
    have ht : t + 3 + 3 * b = t + 3 * (b + 1) := by omega
    have hf : f + 3 + 3 * b = f + 3 * (b + 1) := by omega
    have hn : 1 + (b + 1) = b + 1 + 1 := by omega
    simpa only [hu, ht, hf, hn] using h

/- Return the spent unary allowance to its original stack. -/
lemma restore_run (v : Bool) :
    ∃ v', RunLe prog (u + 1) ⟨some .restore, v, st x y m o 0 u t f c⟩
      ⟨some .compare, v', st x y m o u 0 t f c⟩ := by
  obtain ⟨v', hr⟩ := move_run (M := prog) (a := K.spent) (b := K.allowance)
    (self := .restore) (next := .compare) rfl (by decide) (st x y m o 0 u t f c) v
  have he : update (update (st x y m o 0 u t f c) .spent []) .allowance
      ((List.replicate u true).reverse ++ []) = st x y m o u 0 t f c := by
    funext k
    cases k <;> simp [st]
  change RunLe prog ((List.replicate u true).length + 1) _
    ⟨some .compare, v', update (update (st x y m o 0 u t f c) .spent []) .allowance
      ((List.replicate u true).reverse ++ [])⟩ at hr
  rw [he, List.length_replicate] at hr
  exact ⟨v', hr⟩

private lemma compare_step (v : Bool) :
    Run prog 1 ⟨some .compare, v, st x y m o b u t (f + 1) (c + 1)⟩
      ⟨some .compare, false, st x y m o b u t f c⟩ := by
  apply Run.single
  apply congrArg (fun S => (⟨some Lab.compare, false, S⟩ : TM2.Cfg _ Lab Bool))
  funext k
  cases k with
  | pos j =>
    cases j with
    | source s | scan s | bits s => cases s <;> rfl
    | _ => rfl
  | _ => rfl

/- Compare the unary disagreement count to the fuel, with no arithmetic on row labels. -/
lemma compare_run (v : Bool) :
    Run prog (min c f + 1) ⟨some .compare, v, st x y m o b u t f c⟩
      ⟨some (.compareDone (decide (c ≤ f))), false, st x y m o b u t (f - c) (c - f)⟩ := by
  induction c generalizing f v with
  | zero =>
    have h : Run prog 1 ⟨some .compare, v, st x y m o b u t f 0⟩
        ⟨some (.compareDone true), false, st x y m o b u t f 0⟩ := Run.single rfl
    simpa using h
  | succ c ih =>
    cases f with
    | zero =>
      have h : Run prog 1 ⟨some .compare, v, st x y m o b u t 0 (c + 1)⟩
          ⟨some (.compareDone false), false, st x y m o b u t 0 (c + 1)⟩ := Run.single rfl
      simpa using h
    | succ f =>
      have h := (compare_step x y m o b u t f c v).trans (ih f false)
      have ht : 1 + (min c f + 1) = min (c + 1) (f + 1) + 1 := by omega
      simpa only [ht, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub] using h

private lemma clear_count_run (v : Bool) :
    RunLe prog (c + 1) ⟨some (.compareDone false), v, st x y m o b 0 t 0 c⟩
      ⟨some (.clearMask false), false, st x y m o b 0 t 0 0⟩ := by
  have h := clear_run (M := prog) (a := K.pos .count) (self := .compareDone false)
    (next := .clearMask false) rfl (st x y m o b 0 t 0 c) v
  have he : update (st x y m o b 0 t 0 c) (.pos .count) [] = st x y m o b 0 t 0 0 := by
    funext k
    cases k with
    | pos j =>
      cases j with
      | source s | scan s | bits s => cases s <;> rfl
      | _ => rfl
    | _ => rfl
  change RunLe prog ((List.replicate c true).length + 1) _
    ⟨some (.clearMask false), false, update (st x y m o b 0 t 0 c) (.pos .count) []⟩ at h
  rwa [he, List.length_replicate] at h

private lemma clear_fuel_run (v : Bool) :
    RunLe prog (f + 1) ⟨some (.compareDone true), v, st x y m o b 0 t f 0⟩
      ⟨some (.near .copyMask), false, st x y m o b 0 t 0 0⟩ := by
  have h := clear_run (M := prog) (a := K.compareFuel) (self := .compareDone true)
    (next := .near .copyMask) rfl (st x y m o b 0 t f 0) v
  have he : update (st x y m o b 0 t f 0) .compareFuel [] = st x y m o b 0 t 0 0 := by
    funext k
    cases k <;> rfl
  change RunLe prog ((List.replicate f true).length + 1) _
    ⟨some (.near .copyMask), false, update (st x y m o b 0 t f 0) .compareFuel []⟩ at h
  rwa [he, List.length_replicate] at h

private lemma clear_outputs_run (ok v : Bool) :
    RunLe prog (m.length + t + 2) ⟨some (.clearMask ok), v, st x y m o b 0 t 0 0⟩
      ⟨some (.done ok), false, initial x y b o⟩ := by
  have h₁ := clear_run (M := prog) (a := K.pos .output) (self := .clearMask ok)
    (next := .clearRadius ok) rfl (st x y m o b 0 t 0 0) v
  have he₁ : update (st x y m o b 0 t 0 0) (.pos .output) [] = st x y [] o b 0 t 0 0 := by
    funext k
    cases k with
    | pos j =>
      cases j with
      | source s | scan s | bits s => cases s <;> rfl
      | _ => rfl
    | _ => rfl
  change RunLe prog (m.length + 1) _
    ⟨some (.clearRadius ok), false, update (st x y m o b 0 t 0 0) (.pos .output) []⟩ at h₁
  rw [he₁] at h₁
  have h₂ := clear_run (M := prog) (a := K.near .radius) (self := .clearRadius ok)
    (next := .done ok) rfl (st x y [] o b 0 t 0 0) false
  have he₂ : update (st x y [] o b 0 t 0 0) (.near .radius) [] = initial x y b o := by
    funext k
    cases k with
    | near j => cases j <;> rfl
    | _ => rfl
  change RunLe prog ((List.replicate t true).length + 1) _
    ⟨some (.done ok), false, update (st x y [] o b 0 t 0 0) (.near .radius) []⟩ at h₂
  rw [he₂, List.length_replicate] at h₂
  exact (h₁.trans h₂).mono (by omega)

private lemma mask_run (r s : List ℕ) (b : ℕ) (o : List Bool) (v : Bool) (h : r.length = s.length) :
    ∃ v', RunLe prog (7 * ((bitEncode r).length + (bitEncode s).length) + 6)
      ⟨some start, v, initial (bitEncode r) (bitEncode s) b o⟩
      ⟨some .triple, v', st (bitEncode r) (bitEncode s) (ClosestPositionMask.mask r s) o b 0 0 0
        (ClosestPositionMask.disagreements r s)⟩ := by
  obtain ⟨v', T, hr, hf, ha⟩ := ClosestPositionMask.run_embedded posEmb posLabel embeds_pos
    r s [] 0 v h (initial (bitEncode r) (bitEncode s) b o) (by intro k; simp [posEmb, st])
  have he : T = st (bitEncode r) (bitEncode s) (ClosestPositionMask.mask r s) o b 0 0 0
      (ClosestPositionMask.disagreements r s) := by
    funext k
    cases k with
    | pos j => simpa [posEmb, st] using ha j
    | near j => exact hf _ (fun j h => K.noConfusion h)
    | allowance | spent | compareFuel => exact hf _ (fun j h => K.noConfusion h)
  exact ⟨v', he ▸ hr⟩

private lemma near_run (v : Bool) :
    ∃ v', RunLe prog (t * (3 * m.length + 3) + 4 * m.length + 2 * t + 7)
      ⟨some (.near .copyMask), v, st x y m o b 0 t 0 0⟩
      ⟨some (.clearMask true), v', st x y m (ClosestNeighborhoodMask.dilate t m ++ o) b 0 t 0 0⟩
        := by
  obtain ⟨v', hr⟩ := ClosestNeighborhoodMask.run_dilate m t o v
  refine ⟨v', embed_to embeds_near hr
    (by intro k; cases k <;> simp [nearEmb, nearKey, st, ClosestNeighborhoodMask.st,
      ClosestPositionMask.st])
    (by intro k; cases k <;> simp [nearEmb, nearKey, st, ClosestNeighborhoodMask.st,
      ClosestPositionMask.st]) ?_⟩
  intro k hk
  cases k with
  | near j => cases j <;> first | rfl | exact (hk ClosestNeighborhoodMask.K.output rfl).elim
  | _ => rfl

/- Time in the encoded input length `L`, degree `n`, and physically present unary bound `b`. -/
def time (L n b : ℕ) : ℕ := 7 * L + 8 * n + 16 * b + 20 + (3 * b) * (3 * n + 3)

/- Determine the cutoff and, only if it passes, compute the exact widened raw disagreement
mask. The original rows and unary allowance survive, with no private scratch at either exit. -/
theorem run (r s : List ℕ) (b : ℕ) (o : List Bool) (v : Bool) (he : r.length = s.length) :
    let x := bitEncode r
    let y := bitEncode s
    let m := ClosestPositionMask.mask r s
    let c := ClosestPositionMask.disagreements r s
    ∃ v', RunLe prog (time (x.length + y.length) r.length b)
      ⟨some start, v, initial x y b o⟩
      ⟨some (.done (decide (c ≤ 3 * b))), v', initial x y b
        (if c ≤ 3 * b then ClosestNeighborhoodMask.dilate (3 * b) m ++ o else o)⟩ := by
  let x := bitEncode r
  let y := bitEncode s
  let m := ClosestPositionMask.mask r s
  let c := ClosestPositionMask.disagreements r s
  change ∃ v', RunLe prog (time (x.length + y.length) r.length b) _
    ⟨some (.done (decide (c ≤ 3 * b))), v', initial x y b
      (if c ≤ 3 * b then ClosestNeighborhoodMask.dilate (3 * b) m ++ o else o)⟩
  have hlen : m.length = r.length := ClosestPositionMask.mask_length he
  have hc : c ≤ r.length := hlen ▸ List.count_le_length
  obtain ⟨v₁, hm⟩ := mask_run r s b o v he
  have ht := triple_run x y m o b 0 0 0 c v₁
  simp only [Nat.zero_add] at ht
  obtain ⟨v₂, hh⟩ := restore_run x y m o b (3 * b) (3 * b) c false
  have hcmp := compare_run x y m o b 0 (3 * b) (3 * b) c v₂
  have hp := (((hm.trans (ht.le le_rfl)).trans hh).trans (hcmp.le le_rfl))
  by_cases hb : c ≤ 3 * b
  · have hzero : c - 3 * b = 0 := Nat.sub_eq_zero_of_le hb
    simp only [hb, decide_true, ite_true]
    simp only [hb, decide_true, hzero] at hp
    have hclean := clear_fuel_run x y m o b (3 * b) (3 * b - c) false
    obtain ⟨w, hn⟩ := near_run x y m o b (3 * b) false
    have hfinal := clear_outputs_run x y m (ClosestNeighborhoodMask.dilate (3 * b) m ++
      o) b (3 * b) true w
    refine ⟨false, (((hp.trans hclean).trans hn).trans hfinal).mono ?_⟩
    rw [time, hlen]
    dsimp only [x, y]
    have hmin : min c (3 * b) ≤ c := Nat.min_le_left ..
    omega
  · have hzero : 3 * b - c = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp only [hb, decide_false, ite_false]
    simp only [hb, decide_false, hzero] at hp
    have hclean := clear_count_run x y m o b (3 * b) (c - 3 * b) false
    have hfinal := clear_outputs_run x y m o b (3 * b) false false
    refine ⟨false, ((hp.trans hclean).trans hfinal).mono ?_⟩
    rw [time, hlen]
    dsimp only [x, y]
    have hmin : min c (3 * b) ≤ c := Nat.min_le_left ..
    omega

end Cslib.Complexity.ClosestShortSetup
